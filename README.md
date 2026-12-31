# The four colour theorem after RSST, with the computations in ARM code

A formalization in HOL Light of the proof of the four colour theorem by
Robertson, Sanders, Seymour and Thomas (RSST).  The two computations of that
proof (reducibility and discharging) are run as AArch64 machine code, by an
extra inference rule `ARM_COMPUTE`.  The programs are proved correct in HOL
Light, down to the instructions.

## The theorems

`FOUR_COLOUR_THEOREM` (`hol/rsst_main.ml`), for finite graphs with a cyclic
order of the neighbours of each vertex that satisfies Euler's formula:

    ARM_COMPUTATION |- !G. PLANE G ==> COLOURABLE G

`FOUR_COLOR_MAP` and `FOUR_COLOR_PLANAR_GRAPH` (`hol/rsst_map.ml`), for maps
of regions in the plane, and for finite graphs drawn in the plane with arcs:

    ARM_COMPUTATION |- !M. plane_map M ==> map_colorable 4 M

    ARM_COMPUTATION
      |- !V E. planar_graph V E
               ==> ?c. (!v. v IN V ==> c v < 4) /\
                       (!u v. {u,v} IN E ==> ~(c u = c v))

HOL Light already has a proof of the last two without any hypothesis, in its
directory `4CT/`: a port of Georges Gonthier's proof, with all computations
done by ordinary inferences.  The proof here follows RSST instead, and is an
experiment with running the computations as machine code.

## What has to be trusted

- HOL Light, with its three axioms.
- The rule, `hol/arm_rule.ml`.  It is not part of the kernel: it runs machine
  code outside HOL Light, and every theorem that depends on it has the
  hypothesis `ARM_COMPUTATION`.  That constant is defined as false, so the
  rule cannot make HOL Light inconsistent, but for HOL Light itself such a
  theorem says nothing: read the hypothesis as "if the rule is right".  The
  rule is not proved sound.
- With the rule: the processor, the operating system, and the assembler and
  linker that make the executable.

The compiler from C to machine code (`tools/cc.py`) need not be trusted: the
proofs are about its output.  The inner loop of the reducibility program is
written by hand in assembly (`machine/aarch64/check.s`), and verified in the
same way.

## The runs

The reducibility program checks the 633 configurations in about 40 seconds,
and the discharging program its case distinction in about 11 seconds, on the
AArch64 machine where this was made: less than a minute together.  Checking
the proofs takes much longer, see below.

## The interface of the rule

    ARM_COMPUTE : thm -> term -> term -> thm

`ARM_COMPUTE th outs lo` takes a theorem that the program is safe (it never
gets stuck, wherever code and data are placed), a list of registers, and an
address.  It runs the program and returns a theorem that a run from the given
initial state halts with the reported values in these registers, and in memory
from `lo` on (first a count, then that many words).

- `hol/Help/` has reference pages in the format of HOL Light.  Once
  `arm_machine.ml` is loaded (in `hol/`), `help "ARM_COMPUTE";;` shows them.
- The comment at the start of `hol/arm_rule.ml` describes the rule, the
  semantics and when the rule fails.
- `make doc` writes `doc/armspec.pdf`: the rule and everything that is checked
  before it can be used, the definition of the semantics included.
- `hol/example.ml` is a complete example with a program of 7 instructions.

## Loading the proof

This needs an AArch64 Linux machine with gcc, GNU binutils, make, Python 3 and
HOL Light (used here: version 3.0.0 with OCaml 4.14.0).

    make build/m/verified build/m/cartwheel
    cd hol

and then in HOL Light, started in `hol/`:

    loadt "rsst_map.ml";;

This takes about 40 minutes.  Loading `rsst_main.ml` instead gives only the
combinatorial theorem, in about 24 minutes.

## What is where

- `hol/`: the rule, the decompiler, the verification of the two programs, the
  proof; also `NATIVE_CONV`, evaluation by compiling equations to machine code.
- `port/`: versions of the reducibility program in a small subset of C.
- `tools/`: the compiler `cc.py` and the scripts that make the input data.
- `machine/`: the start code for the stand-alone programs.
- `rsst/`: the original programs and data of RSST.
- `doc/`: `make doc` writes here what the rule assumes, as a PDF.

Experiments, not needed for the proof:

- `zeta/`: a program in the same subset of C for the zeros of the zeta
  function.
- `intro/`: an introduction to the subset of ARM assembly, with a chart.
- `tame/`: the tame graph enumeration of Flyspeck as a benchmark.
- `4ct-cake/`: how fast Poly/ML, MLton, CakeML and OCaml run a reducibility
  check exported from HOL4.  The exported program itself is not included, as
  it is not ours, so this cannot be built from the repo alone.
- `compare/`: a comparison with Josef Urban's `hl-native-reflection`.

`CLAUDE.md` has the working notes: decisions, measurements and pitfalls.

## Credits

- The proof, the programs and the data in `rsst/` are by N. Robertson, D.P.
  Sanders, P.D. Seymour and R. Thomas; see
  [arXiv:1401.6481](https://arxiv.org/abs/1401.6481) and
  [arXiv:1401.6485](https://arxiv.org/abs/1401.6485).  The paper is: The
  Four-Colour Theorem, J. Combin. Theory Ser. B 70 (1997) 2-44.  Their files
  have their own notice: use for scholarly research.
- `hol/plane_graph.ml` and `hol/plane_map.ml` are taken from the
  [HOL Light](https://github.com/jrh13/hol-light) distribution (`4CT/` and
  `Autoformalization/planar_graph.ml`), by way of its copy in
  [Candle](https://github.com/CakeML/candle), under the licence of HOL Light
  (`hol/LICENSE-HOL-Light`).  The statements of the topological versions are
  from there too.
- The rest was written by Claude (Anthropic), directed by Freek Wiedijk.

## Licence

Our own work is under the licence in `LICENSE` (BSD, two clauses).  The files
in `rsst/` and the two files from HOL Light keep their own terms, see above.
