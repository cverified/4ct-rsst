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
- CakeML's concrete syntax (this `cake`, Oct 2025): constructors are
  curried (`datatype cv = Num int | Pair cv cv`, `Pair a b`), booleans are
  `True`/`False`, no clausal function definitions (use `case`), target
  must be given (`--target=arm8`, the default is x64).  gen.py rewrites
  `Pair (x, y)` to `Pair (x) (y)`.  cv_lt in cv-runtime.cml uses nested
  cases (a case on a tuple was 7% slower).  cakeopt: `--inline_size=200`.
  GC choice and heap size (CML_HEAP_SIZE, MB) hardly matter; the default
  heap is 1 GB, which the Cheney collector touches (hence the RSS).
- Never run valgrind on the CakeML binaries: a callgrind run grew to 5 GB
  and crashed the session (the machine is shared, 8 GB).  cake emits the
  code without labels, so PC sampling cannot be mapped to functions.
- scc.py: the 163 functions of the one `fun ... and` group are not
  mutually recursive at all (163 components of size 1); splitting them
  made no difference for CakeML.
- Candle's compute (candle/prover/compute in the CakeML sources): an
  interpreter `exec` over `ce` terms, values `cv = Num num | Pair cv cv`,
  defined in HOL4 (compute_execScript.sml) and turned into CakeML by the
  translator (candle/prover/candle_kernelProgScript.sml: `translate` for
  monop_*/binop_*/to_ce/env_lookup, `m_translate` for get_code and exec in
  the state-exception monad).  interp.cml is that code written out by
  hand, following the translator's rules: num as int, `sub_check` as
  `let k = x - y in if k < 0 then 0 else k`, failure as an exception,
  binops as closures in the `ce` terms, funs a vector, `ck` a depth bound.
  The one difference: the translator writes `n = 0` on num as a typed
  `Test Equal IntT`, surface `=` is polymorphic equality (no typed int
  equality in the concrete syntax); replacing it by `n <= 0` made no
  measurable difference.  interp.sml and interp.ml are the same
  interpreter in SML and OCaml.  gen_ce.py turns fourcolor-cv.sml into
  the `ce` terms that Candle's to_ce/compile_to_ce would give (de Bruijn
  variables, last argument at index 0).
- The cv_translator/ directory of the CakeML sources is the other
  direction (the CakeML compiler as cv equations for HOL4's cv_compute),
  profiler/ is for HOL theories: neither helps here.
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
