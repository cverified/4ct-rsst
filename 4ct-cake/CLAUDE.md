# CV reducibility check: Poly/ML, MLton, CakeML, OCaml

The user's question: how does the performance of the SML program in
standalone-sml/ compare in Poly/ML, CakeML and OCaml.

- standalone-sml/ (and the zip, its contents) is as received: CV equations
  exported from a HOL4 run (Gonthier-style ctree reducibility check), with
  only three configurations (cf001-cf003), plus the CV runtime (`cv` =
  `Num of IntInf.int | Pair of cv * cv`).  Do not change it.  It is not in
  the repo (it is not ours and has no licence), and without it the benchmark
  cannot be built.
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

aarch64, user time, minimum of 3 runs, on a heavily loaded shared machine
(the user may redo them with the rest paused: `make time`; user time was
reproducible within 2% between two runs).  Compiled code: n = 20000
rounds of the three checks; interpreters: n = 2000.

    compiled                        total    per round    max RSS
    Poly/ML 5.9.2 (polyc)          27.56 s    1.38 ms     47 MB
    MLton 20241230                 33.11 s    1.66 ms    2.5 MB
    OCaml 4.14.0 + Zarith 1.14     62.31 s    3.12 ms    5.7 MB
    OCaml, small-number fast path  38.43 s    1.92 ms    5.5 MB
    CakeML (Oct 2025), defaults   110.22 s    5.51 ms    1.0 GB
    CakeML, --inline_size=200      87.29 s    4.36 ms    1.0 GB

    Candle's compute interpreter
    Poly/ML                        36.89 s   18.4 ms      27 MB
    MLton                          43.00 s   21.5 ms     6.5 MB
    OCaml + Zarith                 33.06 s   16.5 ms     6.3 MB
    OCaml, small-number fast path  31.34 s   15.7 ms     6.4 MB
    CakeML                         39.89 s   19.9 ms     1.0 GB

- Compiled, CakeML is 4x (3.2x with --inline_size=200) slower than
  Poly/ML; interpreted (Candle's exec), all are within 25% of each other
  and CakeML is as fast as Poly/ML.  Interpreting costs 13x in Poly/ML but
  only 3.6x in CakeML: CakeML's weakness is in the compiled direct code
  (many small calls on cv values), not in closures, lists and pattern
  matching.  The cause is not found (no profiler for cake's output).
- The CakeML RSS of 1 GB is the default heap; with CML_HEAP_SIZE=16 the
  run takes 18 MB and is as fast.
- OCaml with plain Zarith: callgrind shows `cv_truth` 23%, `ml_z_equal`
  12%, `cv_lt` 11%, `ml_z_compare` 7%: the C calls for equality and
  comparison (Zarith has no inline fast path on aarch64).  No flambda in
  this switch.  The interpreter hardly does arithmetic, so there it
  matters little.
- MLton has no native AArch64 code generator: it compiles via C (gcc).
- Only 3 small configurations are exported (1.4 ms per round in Poly/ML),
  not the 633 of the real check, so these are ratios, not the cost of the
  whole proof.
