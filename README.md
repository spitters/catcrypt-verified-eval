# Verified native evaluation for Lean

Lean proves a closed decidable proposition `P x` either by kernel reduction (`decide`,
`decide +kernel`, `rfl`), which trusts only the kernel but is slow on data of realistic size
and stuck on well-founded recursion, or by `native_decide`, which evaluates the decision
procedure with code from Lean's compiler and asserts the result by an auxiliary axiom. The
trusted base of `native_decide` contains the code generator and every definition the
evaluation reaches.

This package replaces `native_decide` by evaluation through code that is the same for every
decision procedure: a compiler proved correct for a fragment of Lean translates the procedure
to x86-64 bytes, a decoder with a proved round trip reads the bytes back, and the proposition
follows from one run of an x86 machine model on the decoded code. The compiler, encoder,
decoder and machine model are those of the CatCrypt verified compiler
([catcrypt-compiler](https://github.com/spitters/catcrypt-compiler)).

## Main results

For a decision procedure `d : DecisionProc α P` and an admissible `x`, an accepting run of the
machine model on the bytes of `d` proves `P x` ([`verifiedDecide_sound`](VerifiedEval/VerifiedDecide.lean)).
The run is `machineAccepts`, which decodes the bytes, runs the decoded block on the address
memory machine `runBlockA` and tests one register; it takes no program, so a procedure enters
only through its bytes and its initial state.

Each compiler is correct for every program in its scope: after the compiled code, the result
register is nonzero exactly when the fragment program answers `true`, from any machine state
related to the source state ([`compileProg_correct`](VerifiedEval/FragmentCompile.lean),
[`compileProgL_correct`](VerifiedEval/FragmentCompileLoop.lean)). The bytes carry the same statement: every
emitted instruction is in the decoder's covered set, the encoded bytes decode to the compiled
block, and the decoded block run on a related physical state answers as the program does
([`compileProgL_covered`](VerifiedEval/FragmentCoverageLoop.lean), [`compileProgL_roundtrip`](VerifiedEval/FragmentCoverageLoop.lean),
[`compileProgL_bytes_correct`](VerifiedEval/FragmentCoverageLoop.lean)).

For a Lean function `f` in the reifier's surface and its reified program `p`, the command
`fragment_theorem thm : f ~> p` states and proves that `p` computes `f` on the encodings of
its arguments ([`fragment_theorem`](VerifiedEval/FragmentSpecTac.lean)). The proof is translation validation
along both terms, one lemma per construct ([`StmtTo.run`](VerifiedEval/FragmentSpec.lean)), so a program that
is not the reification of `f` gets no theorem.

## The fragment and the reifier

A decision procedure is a program of a fragment of Lean ([`FProg`](VerifiedEval/Fragment.lean)) with
fixed-width unsigned words, spans and tagged values. A span is a fixed-capacity buffer of
fixed-width cells and models `Array UIntN`, `ByteArray` and ASCII strings; a tagged value
models `Option UIntN`. Every loop is bounded, by a literal trip count or by the length of a
span. The semantics `FProg.run` is total by structural recursion, and the checker `FProg.wf`
rejects an ill-scoped or ill-typed program with a named gap.

The reifier [`reifyFragment%`](VerifiedEval/FragmentReflect.lean) elaborates a Lean
function over `UInt8`…`UInt64`, bounded `Nat`, `Bool`, `Array UIntN`, `ByteArray` and
`Option UIntN`, with the bounded folds `List.range n |>.foldl` and `Nat.fold`, into a fragment
program; a head outside this surface is an elaboration error naming the constant. A hand-written
program and the reifier's output with the same normal form compute the same answer
([`Spec.run_ofNorm`](VerifiedEval/FragmentNorm.lean)), so a hand-written program receives the generated
theorem of its reified twin. The transfer front relates a statement over `List`, ASCII
`String`, `Option` and bounded `Nat` to a statement over a little-endian byte arena; its
instance for substring occurrence is [`substring_iff_spanSearch`](VerifiedEval/ArenaTransfer.lean).

## The compilers

`compileProg` translates the loop-free fragment to straight-line x86 code, and `compileProgL`
extends it to the two loop forms by guarded unrolling: a loop over a span unrolls to the span's
capacity, each copy guarded by a length comparison. The code has no branches; a comparison is a
`cmp` followed by a conditional move, and a conditional runs every arm under a guard register.
The code length is `FStmt.codeSize` ([`compileStmtL_length`](VerifiedEval/FragmentCompileLoop.lean)). Every span
cell occupies a 64-bit word, and the register allocation has sixteen registers.

## The three tactics

Each tactic asserts one evaluated term by an auxiliary axiom, as `native_decide` does, and the
Lean kernel checks the rest of the proof.

- `verified_decide d` asserts `machineAccepts … = true`, evaluated by Lean's compiled code
  ([`machineAccepts`](VerifiedEval/VerifiedDecide.lean)). The trusted evaluation is the compiler, the encoder,
  the decoder and the machine model executed by Lean's code generator, the same code for every
  check; the fidelity of the machine model to a processor is not trusted.
- `verified_decide_hw d` asserts `machineAcceptsHW … = true`, which equals `machineAccepts`
  ([`machineAcceptsHW_eq`](VerifiedEval/VerifiedDecideHW.lean)) and is implemented by running the bytes on the
  host processor through the runner `VerifiedEval/runner/vrun.c`. The trusted evaluation is the
  serialiser, the runner and the processor, and the machine model is trusted to describe the
  processor.
- `verified_decide_lit` asserts `machineAcceptsNatD … = true` on raw natural-number literals
  ([`verifiedDecideLit_sound`](VerifiedEval/VerifiedDecideLit.lean)), with the code in 16-byte chunks. The
  asserted term contains only literals, `List.cons`, `List.nil` and `Prod.mk`, so a proof
  checker reads it without unfolding a definition. The
  [lean4lean](https://github.com/spitters/lean4lean) checker with its
  [machine-evaluation rule](https://github.com/spitters/lean4lean#machine-evaluation) runs the
  bytes of such an axiom and rejects it unless the runner answers `true`.

The auxiliary axiom is named `<theorem>._native.<tactic>.ax_<k>`. For the three tactics, the
proofs cover the fragment program, the compiler, the encoder and the decoder, and the
procedure's `spec` field connects the statement `P` to the program; `native_decide` trusts
the decision procedure as compiled by Lean's code generator, with every `implemented_by` and
`extern` replacement in its call graph.

## Examples

Substring search: [`substrDecide`](VerifiedEval/VerifiedDecideDemo.lean) registers a fragment program for
`IsSubstr` (a haystack of at most 16 characters and a needle of at most 4) and proves
`IsSubstr ("hello world", "lo w")` by each of the three tactics
([`substr_hello`](VerifiedEval/VerifiedDecideDemo.lean), [`substr_hello_hw`](VerifiedEval/VerifiedDecideHWDemo.lean),
[`substr_hello_lit`](VerifiedEval/VerifiedDecideLitDemo.lean)). Without evaluating anything,
[`isSubstr_of_machineAccepts`](VerifiedEval/Demos/VerifiedEvalDemo.lean) instantiates the soundness theorem at
the procedure's bytes, which [`substrDecide_bytes_eq`](VerifiedEval/Demos/VerifiedEvalDemo.lean) identifies as
the output of the compiler and the encoder.

Finite magmas: [`rotTable_law`](VerifiedEval/Demos/MagmaLawDemo.lean) proves by `verified_decide` that the
magma of order 8 given by `x ◇ y = rot x ⊕ rot² y` on 3-bit words satisfies
`(y ◇ x) ◇ y = x`, and `rotTable_not_comm` and `rotTable_not_assoc` show that it is neither
commutative nor associative; so the law implies neither property.

Generated correctness theorems: in the [specification demo](VerifiedEval/Demos/SpecAutoDemo.lean) both procedures are
written as Lean functions, reified, and registered with the theorem `fragment_theorem` produces
([`substrProgR_correct`](VerifiedEval/Demos/SpecAutoDemo.lean), [`lawProgR_correct`](VerifiedEval/Demos/SpecAutoDemo.lean));
what remains by hand is the link from the source function to the proposition.

A new procedure is a `DecisionProc`: the program, as an `FProg` or from `reifyFragment%`; a
layout; a register plan that passes `planCheck`; the scope facts `FProg.fitsL` and
`FProg.litsFitL`; an admissibility test with its capacity and length consequences; and the
specification theorem. `substrDecide` fills every field.
