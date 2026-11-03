# CV reducibility check: Poly/ML, MLton, CakeML, OCaml

The user's question: how does the performance of the SML program in
standalone-sml/ compare in Poly/ML, CakeML and OCaml.

- standalone-sml/ (and the zip, its contents) is as received: CV equations
  exported from a HOL4 run (Gonthier-style ctree reducibility check), with
  only three configurations (cf001-cf003), plus the CV runtime (`cv` =
  `Num of IntInf.int | Pair of cv * cv`).  Do not change it.
- `cake` is the CakeML compiler (aarch64), copied here by the user; it and
  `basis_ffi.c` are not in git.

# The benchmark (bench/)

- gen.py turns fourcolor-cv.sml into SML (unchanged), CakeML
  (`IntInf.int` -> `int`) and OCaml (`let rec`/`and`, `let val ... end` ->
  `let ... in`, literals `Z.of_int n`, which is `%identity`).
- Each driver runs the three checks n times (n from the command line) and
  exits 0 iff all 3n are true.  main.sml (Poly/ML with polyc, MLton with
  `val _ = main ()` appended), main.cml (CakeML), main.ml (OCaml).
- cv-runtime.cml: the runtime for CakeML (no `IntInf.max`).
  cv_runtime.ml: OCaml with Zarith, structural equality written out.
  cv_runtime_fast.ml: the same with inline fast paths for small numbers
  (Zarith's `equal` and `compare` are C calls; small numbers are OCaml
  immediates and zero is always the immediate 0).
- `make` builds all in bench/build/, `make time` (or `./time.sh n
  [variant...]`) gives user time, minimum of 3 runs, and maximum resident
  set size.  Default n = 20000.

# Results

aarch64, n = 20000 (60000 checks), user time, minimum of 3 runs:

    Poly/ML 5.9.2 (polyc)          26.98 s   36 MB
    MLton 20241230                 32.73 s    2.6 MB
    OCaml 4.14.0 + Zarith 1.14     61.98 s    5.6 MB
    OCaml, small-number fast path  (pending)
    CakeML                         (pending)

- OCaml with plain Zarith: callgrind shows `cv_truth` 23%, `ml_z_equal`
  12%, `cv_lt` 11%, `ml_z_compare` 7%: the C calls for equality and
  comparison.  No flambda in this switch.
- MLton has no native AArch64 code generator: it compiles via C (gcc).
