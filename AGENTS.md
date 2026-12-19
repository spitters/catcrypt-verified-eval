# Notes for working in the CatCrypt workspace

In the CatCrypt development workspace this package is a local dependency of the top-level
package, and builds run from that package's root (`lake build VerifiedEval`). Lake keys the
freshness of a module on the whole `LEAN_PATH` of the build, so a second build root rebuilds the
same modules each time the root changes.
