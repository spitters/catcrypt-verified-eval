# Building

Lake fetches the required CatCrypt packages at the revisions pinned in `lakefile.lean`.

```
lake exe cache get
cc -O2 -o VerifiedEval/runner/vrun VerifiedEval/runner/vrun.c
lake build
```

`lake build` builds the umbrella module `VerifiedEval` and every module under `VerifiedEval/`,
the demos included. Every module is compiled with `-E hasSorry`, so a declaration whose proof
reaches `sorryAx` is a build error.

## The runner

`VerifiedEval/runner/vrun.c` executes a block of x86-64 machine code on the host processor from
a given register file and memory image and prints whether a chosen register is nonzero
afterwards; the header of the file states its input format and calling convention. It needs an
x86-64 Linux host; its arena starts at address `2 ^ 20`, above the default `mmap_min_addr`.
The script `VerifiedEval/runner/test.sh` builds the runner and checks it on hand-written byte
sequences.

The modules `VerifiedDecideHWDemo` and `VerifiedDecideLitDemo` run the runner when they are
elaborated, so the runner is built before them. The runner path is the value of the environment
variable `CATCRYPT_VRUN` when it is set, and otherwise `vrunDefaultPath`: the absolute path of
`runner/vrun` beside `VerifiedDecideHW.lean`, recorded when that module was elaborated. A
checkout that moves after the build names its runner by `CATCRYPT_VRUN`.
