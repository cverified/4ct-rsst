I want to port the reducibility C program for the 4CT proof
by RSST to a small subset of C.  Or rather: two subsets of C,
a 32 bit and a 64 bit variant.  The only datatype in this
subset is "unsigned" and the only memory is local variables
of functions and one large static array.  That static array
may have an initializer (this is how the input data, i.e.,
the configurations, get into the program).  I have more
plans after, but for now I would like to know the runtimes
of the original program and the 32- and 64-bit ports.
The ports should be spartan: no comments or input/output,
the program just should do the check.

Of the two RSST programs (reducibility and unavoidability)
only the reducibility one, reduce.c, is of interest for now:
it is the heavy one.

For understanding how the program works there are two
papers by RSST: a shorter published one (ERA-AMS 1996, 9
pages) and a longer one with more details (JCTB 1997, 43
pages).  Besides these there is the documentation of the
program itself (reduce.tex, arXiv:1401.6481) and a survey
by Thomas (Notices AMS 1998, 26 pages).  All of this,
the original programs and their data are in rsst/.

# Next: machine code

The user wants a machine-code version, to be verified later in
the style of Dafny/Why3.  The instruction subset should be
(a) smallish, (b) a subset of the instruction set used in
CakeML (its `asm` language, compiler/encoders in the CakeML
sources at ~/claude/hol-light/cakeml/cakeml-src), and (c) map
nicely to x86, so that modulo syntax the same program runs on
AArch64 and x86-64 (performance on x86 does not matter; the
point is a flexibly exploitable program).  There is no
separate runtime stack: the stack is in the big array too.
The user will install apt packages on request.

Terminology: `asm` is CakeML's machine-independent assembly
language (compiler/encoders/asm/asmScript.sml); labLang
(compiler/backend/labLangScript.sml) is `asm` plus labels,
the last IR of CakeML.  `asm_ok` with `arm8_config` /
`x64_config` says what each target accepts.

Decisions (user's answers):
- The user's requirement: an ARM subset that maps cleanly to
  x86.  The instruction subset below (a restricted labLang)
  is my proposal, which the user found "sounds good for a
  start"; its details (two-register form, register 1 for
  shift counts, ...) are my choices, not the user's:
    Const r w
    Add/Sub/And/Or/Xor r r (Reg s | Imm i), two-register
      form (x64 two_reg_arith); move = Or r1 r2 r2
    Lsl/Lsr r r (Imm n | Reg 1) (x64: count in RCX = reg 1)
    Load/Store (64-bit words), Addr r off with off in
      arm8's single-instruction range
    Jump lab
    JumpCmp c r (Reg s | Imm i) lab, c in Equal, NotEqual,
      Lower, NotLower, Test, NotTest
    Loc r lab, JumpReg r   (calls and returns)
  Immediates only where both targets accept them (add/sub/
  cmp 0..4095, logical: contiguous bit masks).  Register
  numbers: a parameter; for x86 only 0-15 without 4, 5.
- Compiled from the C subset by our own compiler (first;
  if the performance is disappointing, explore
  alternatives).  Verification might then be done at the C
  level.
- Locals in registers where possible, rest in frames in the
  big array.  Calls: `Loc link ret; Jump f; ret:`, return
  `JumpReg link`.  The approach should extend to programs
  with more intricate recursion than `augment`.
- Trusted wrapper per architecture: `_start` (base and
  frame registers, jump to main), `halt` (exit system call
  with the result).
- Initialized part of the array in .data, the rest in .bss
  directly after it (linker script), small executable.
- Only 64-bit words and registers (simulating 32-bit words
  on a 64-bit machine makes no sense to the user).  Instead
  compare memory layouts: large memory with one value per
  word (no overhead to get data out of a word) against small
  memory with packed values (shifts and masks).
- Programs: straight port first, then sweep, each in both
  layouts.
- No HOL output for now.
- Only AArch64 for now, but keep x86-64 possible (do not
  forget it).

# Communication

Open questions for the user go in REMARKS.md, each followed
by "Answer:"; the user answers there.  REMARKS.md contains
_only_ open questions: no summaries or notes (those go in
this file).  Once a question is answered, move the decision
into this file and remove the question; when no questions
are left, remove REMARKS.md.

# Decisions (answers of the user)

- Recursion is allowed in the subset, local arrays are not.
- The straight port is one source for both variants, written
  with `unsigned`; the 64-bit variant is compiled with
  `-Dunsigned='unsigned long'`.  When optimizing later, the
  two variants may diverge.
- First a straight port, then see whether it can be made
  faster (e.g., by packing `live`).
- unavoidable.conf is in git (it won't change).  The PDFs in
  rsst/papers/ were, but were taken out of the whole history
  (2026-12-31) because of copyright; they are only on disk.

# Sources (in rsst/)

- rsst/reduce/reduce.c, rsst/reduce/unavoidable.conf: from
  https://people.math.gatech.edu/~thomas/OLDFTP/four/ (needs
  a browser User-Agent for curl, otherwise 403); identical to
  the ancillary files of arXiv:1401.6481.
- rsst/reduce/reduce.tex: source of arXiv:1401.6481, the
  documentation of reduce.c.
- rsst/papers/rsst-era-1996.pdf: ERA-AMS 2 (1996) 17-25.
- rsst/papers/rsst-jctb-1997.pdf: JCTB 70 (1997) 2-44; the
  program checks its statement (3.2).
- rsst/papers/rsst-reducibility-arxiv.pdf: arXiv:1401.6481.
- rsst/papers/thomas-notices-1998.pdf: Notices AMS 45 (1998)
  848-859.
- rsst/discharge/: the discharging program (arXiv:1401.6485,
  source and ancillary files: discharge.c/.pas/.tex, rules,
  present7 ... present11).  It runs in 1.5 s total against
  54 s for reduce.c, so it was not of interest for the ports;
  its rules file is the data of (4.4) in hol/rsst.ml.

# Facts about reduce.c

- 633 configurations, ring size at most 14 (137 have ring
  size 14), 249 D-reducible and 384 C-reducible.
- Needs `-std=gnu89` (K&R C) to compile with gcc 14.
- `power[i]` is 3^(i-1), so `live` has at most
  (3^13+1)/2 = 797162 entries, using 4 bits each; `real` is
  a bit array of at most 1485003 bits.
- Signed values occur (twisted colouring codes in
  `stillreal`, negative `matchweight` entries), but all
  magnitudes are below 2^23 (the largest are `matchweight`
  entries 2(3^13+3^12) = 4251528), so 32 bits suffice.
- Nearly all time goes to `testmatch`/`augment`/
  `checkreality`/`stillreal`.

# The ports

- port/src/ has the hand-written code (no data): common.c
  (input checks, edge numbering, tri-colourings, contract
  check), one file per layout of `live` with record/inlive
  (live.c one entry per word, livepacked.c nibbles, live32.c
  32-bit slots) and one file per variant for the rest:
  straight.c (the straight port, 32 and 64 bit),
  straightpacked.c and sweeppacked.c (64 bit only, packed
  layouts), and the experiments list.c, sweep.c, work.c and
  fast.c (see Results).  tools/mkport.py writes the static
  array with the configurations as initializer followed by
  code files; port/reduce<variant>.c = live* + common +
  <variant>.  Array sizes (words): straight 1000000, list
  10000000, sweep 10000000, work 39400000, fast 64400000.
- The initializer holds what ReadConf reads, without names
  and coordinates: per configuration `n r a b`, `k` and the
  2k contract vertices, then per vertex `i d` and the d
  neighbours; a 0 terminates the list.
- All checks of the original are kept (conditions (1)-(7) of
  ReadConf, contract checks, the claimed counts, the `real`
  overflow), and the number of configurations must be 633.
- `main` returns 0 iff everything checks, otherwise the exit
  code of the original for that error (1 for a wrong number
  of configurations).
- `x < 0` is written as `x > 2147483647`, `-x` as `0 - x`.
  No `u` suffixes on literals: `0u` would stay 32 bits in the
  64-bit variant.
- Layout of the static array `a` (as numbers in the code):

      0       configuration data (initializer, < 100000)
      100000  graph[i][j]        100000 + 16*i + j
      100500  power[i]           (3^(i-1))
      100520  simatchnumber[r]
      100540  data pointer; 100541 bit, 100542 realterm,
              100543 nchar, 100544 ring
      101000  matchweight[p][q][k]  101000 + 64*p + 4*q + k
      102100  weight[d]  (index of a matchweight row)
      102200  interval of augment depth d  102200 + 16*d + k
      102400  choice[i]
      102500  sum[64], 102600 twisted[64], 102700 untwisted[64]
      103000  angle[i][k]        103000 + 8*i + k
      103600  diffangle, 104200 sameangle (same shape)
      104800  edgeno[u][v]       104800 + 32*u + v
      105700  contract[0..62]
      105800  c[], 105900 forbidden[]
      106000  done[], 106050 max[], 106100 neighbour[]
      106150  weight[1..4] of record/inlive
      110000  real (bit array, words)
      200000  live (797162 entries), end 997162 < 1000000

- `make` builds the original and the straight ports in
  build/ and generates all port/*.c.  `make check` compares
  traced versions of straight32/64, list32 and sweep32 with
  a traced original and runs mutation tests
  (tools/check.sh).  `make time` times the original,
  straight32/64, list32 and sweep32 (user time, minimum of 3
  runs, one after another: the machine is shared, which
  affects wall-clock time but hardly user time).  `make
  list`, `make sweep`, `make work` and `make fast` compile,
  run once and remove that variant.
- A static array with an initializer is put in .data whole,
  so the executable is as large as the array (40 MB for
  list/sweep, 158 MB for work, 258 MB for fast).  Do not
  keep such binaries around (the user asked for this): the
  make targets and check.sh remove them after use.
- The traces (made by sed from the generated sources and
  from the original) print per configuration the number of
  extendable colourings, the size of `live` after each round
  and a hash of the final `live`; sweep (and fast) do not
  iterate in rounds and are compared on the final values.

# Results

User time (aarch64, gcc 14.2, -O2), minimum of 3 runs except
where noted, with maximum resident set size:

    original          54.18 s    2.2 MB
    straight 32-bit   57.26 s    4.6 MB
    straight 64-bit   57.32 s    8.3 MB
    list 32-bit       38.48 s   25 MB
    sweep 32-bit      26.30 s   25 MB
    work 32-bit       35.2 s    87 MB   (one run)
    fast 32-bit       55.3 s   141 MB   (one run)

With -O3 (one run each): original 49.3 s, straight32 51.5 s,
list32 35.0 s, sweep32 25.2 s; -mcpu=native adds nothing.

All variants return 0.  straight32/64 and list32 agree with
the original on all 10898 trace lines, sweep32 on the final
values (1899 lines), and all four on 12 mutated inputs.

- gprof of the original: stillreal 41%, checkreality 41%,
  augment 9%, updatelive 6%.  stillreal is called 1.38e9
  times over all rounds (9632 rounds; about 4.5 full passes
  over the matchings); 78% of the calls succeed, and 14.0e9
  of the 15.5e9 generated codes belong to matchings that
  survive the round: the waste is re-checking and
  re-marking survivors.
- list.c: the original rounds, but round 1 stores every
  surviving signed matching as a record (header depth +
  16*on, starting code, choices) in a list, and later rounds
  filter that list instead of re-enumerating with augment
  and recomputing codes and choices in checkreality.
  Identical rounds and trace.  Packing `live` in nibbles
  (40.1 s), Gray-code generation with a second marking pass
  (66 s) and nested loops instead of the `sum` array (44.6 s)
  were all slower.
- sweep.c: the list, but instead of marks per round a count
  per colouring and mark type of the surviving matchings
  giving that mark; the counts (max 134, 10 bits each) and a
  live bit share one word per colouring.  Sweeps over the
  list only check the matchings; a dying matching's codes
  are recomputed and their counts decremented, and a
  colouring whose count drops to zero dies at once (so
  deaths propagate within a sweep).  Stop when a sweep kills
  nothing.  Same greatest fixed point; 5658 sweeps against
  9632 rounds, 962e6 checks against 1.38e9.  Unpacked counts
  (4 words per colouring): 29.9 s.  Sweep 1 checks 159e6
  matchings and kills 53e6, later sweeps check 25-35% fewer
  each; the final sweeps (which kill nothing) are only 2% of
  the checks.  Alternating the sweep direction (records with
  a trailer word) was slower: 29.3 s.
- work.c: sweep's packed counts, plus a reverse index
  colouring -> matchings and a worklist (no sweeps).  Slower
  because of the random access into the index.
- fast.c: one enumeration storing all codes of the
  matchings, a reverse index and a worklist (option 1).
  gprof: the enumeration takes 10.7 s, but propagate 36 s
  and `marked` 4.9 s: about 1.9e9 (matching, colouring)
  pairs, touched several times with random access into
  100+ MB.

# Workflow

- Put nothing of this project in ~/claude itself (the user's request).
  backup/ (not in git) has the history from before the papers were taken out,
  the papers, and 4ct-cake with its original .git.
- 4ct-cake/ is a separate experiment (a benchmark, with its own CLAUDE.md).
  It is in the repo since 2026-12-31, except standalone-sml/ and the zip:
  those are from someone else, without a licence.
- The repo is public since 2026-12-31: https://github.com/cverified/4ct-rsst.
  The user wants every commit to be pushed right away.  From the sandbox this
  goes with a deploy key for only this repo, in ~/.config/4ct-rsst-deploy/
  (never commit that).

- Commit before and after each interaction with the user.

# Machine code

- tools/cc.py compiles a C-subset program to the instruction
  subset (abstract listing and AArch64 assembly); every
  instruction is checked against the subset.  Registers:
  arguments 0, 2, 3, 4, shift count 1, temporaries 5-8, base
  of `a` 9, frame pointer 10, link 30; the rest for locals
  (callee-first allocation, caller saves only live
  registers).  Frames are in `a`, after the C array (65536
  words), with an overflow check in each prologue.  On
  overflow the generated code sets the flag a[size] (the
  word between the C array and the stack, never written
  otherwise) to 1 and halts with 98; "halted normally" is
  halt with flag 0.  The C level then needs no reasoning
  about stack use (the user chose this over stack bounds in
  the C proofs).
- `*`, `/` and `%` are ordinary operators of the C subset
  (the subset only restricts the datatype and the memory).
  The first cc.py only compiled `*` and `/` by constants and
  no `%` (my restriction, not the user's: the machine subset
  had no multiply or divide, and the ports never needed
  more).  Since zeta/ cc.py compiles them generally, with mul
  and udiv added to the machine subset (the user allowed
  extending it; on x86 they need rax/rdx, like the shift
  count in rcx); `%` is udiv, mul, sub; `*` by a constant with
  at most 2 bits set and `/`, `%` by powers of 2 stay
  shifts/and.  The builtin mulhi(x, y) (the user asked for
  the upper half of a product) is umulh; the gcc driver
  defines it with unsigned __int128.  The builtin carry(x, y,
  z) = (x + y + z) >> 64 (0, 1 or 2; the user asked for a C
  extension giving the carry; three arguments so that a full
  carry word fits, as in a multiply-accumulate) is adds/adc;
  cc.py fuses `s = x + y + z;` with a directly following
  statement containing carry(x, y, z) (x, y, z variables or
  numbers, s not one of them) into adds s, x, y; adc k, v,
  xzr; adds s, s, z; adc k, k, xzr (with k = v + carry, v
  added for free).  Internal instructions adds, adc (operand
  a register or ZERO = xzr) and carry r (adc r, xzr, xzr); on
  x86 add, adc, mov r, 0 + adc r, 0.
  CakeML's asm (checked): multiplication only as LongMul
  (both halves; arm8: umulh + mul, x64: mul with rdx:rax), Div
  is signed (HOL4's word `/`; arm8 sdiv; not on x64), LongDiv
  (unsigned 128/64) only on x64.  So mul alone and udiv are
  in L3 (the rule's semantics) but not in CakeML's asm; the
  pair umulh + mul is LongMul.  (I first claimed udiv was
  CakeML's Div: wrong.)
  Three-register forms (default since the user agreed; the
  old output with --two-reg): an AArch64 peephole merging
  `mov t, s; op t, t, x` into `op t, s, x`, with the right
  operand evaluated first when the left one is a register
  variable.  op t, s, x (always x != t) still maps cleanly
  to x86: mov t, s; op t, x.  The HOL decoder accepted these
  forms already.  Instructions: straight 3013 -> 2680,
  straightpacked 3096 -> 2749 (also one multiplication by
  0x0101010101010101 that is now a mul), sweep 3109 -> 2764,
  sweeppacked 3280 -> 2916.  User time, two against three
  registers, run alternately (load ~1.4): sweeppacked 46.0
  -> 44.4 s, sweep 42.8 -> 42.2 s, straightpacked 75.5 ->
  72.3 s, straight 74.7 -> 72.1 s; all return 0.
- machine/aarch64/wrapper.s (`_start`, `halt`,
  `__trace` for check.sh) and link.ld (.data then .bss,
  contiguous).  `make` builds build/m/straight,
  straightpacked, sweep and sweeppacked.
- User time, one run each, loaded machine (large = one value
  per word, packed = nibbles for straight, 32-bit slots and
  packed records for sweep):

                      gcc -O2 64-bit   cc.py
    straight large    57-64 s  8.3 MB  72-79 s  7.3 MB
    straight packed   57.5 s   2.4 MB  76.0 s   1.4 MB
    sweep large       31.2 s    48 MB  44.3 s    47 MB
    sweep packed      35.3 s    27 MB  47.5 s    29 MB

  With the later cc.py (register-offset addressing, carry,
  the small improvements; one run each, a HOL Light on the
  other core): straight 67.6 s, straightpacked 65.7 s, sweep
  36.8 s, sweeppacked 41.3 s.
  All return 0.  The machine-code packed sweep (47.5 s) is
  faster than the original reduce.c (54.2 s): the user calls
  this a success.  The machine-code variants and the 64-bit
  packed/sweep C variants have not yet been through `make
  check` (the last run was killed for lack of memory).

Register count (cc.py --x86-registers: only the numbers 0-3,
6-15 that x86-64 has too; arguments 0 2 3 6, shift count 1,
temporaries 7-10, base 11, frame 12, link 13, locals only 14
and 15 because the roles are fixed): sweeppacked 4037 against
3280 instructions, user time 53.1 s against 46.4 s (one run
each, load 1.4-2.7, both return 0): about 15% slower, mostly
from spilling locals to frames; a better allocator (temporaries
and argument registers shared with locals) would recover part.
Decision of the user: keep all 31 registers in the subset for
now (x86 code by recompiling with --x86-registers).

## Compiler or subset?

Experiment (machine/aarch64/experiment/, spliced into the
output of tools/cc.py for reducestraight.c with
tools/splice.py in place of f_stillreal): stillreal (70% of
the instructions) written by hand, once in the subset
(pointers instead of indices: 17 instructions in the inner
loop against 26 from cc.py and 19 from gcc) and once in full
AArch64 (scaled-register addressing, post-increment, cbz,
neg: 10 instructions).  Both return 0.  User time, one run
each (load 3.5):

    cc.py                    79.2 s
    stillreal subset, hand   68.3 s
    stillreal full, hand     64.7 s
    gcc -O2 (all of it)      63.5 s

So most of the gap is the compiler (no strength reduction,
redundant moves), and the subset costs about 5%: the loop is
limited by loads and mispredicted sign branches, not by the
instruction count.

# Introduction to the subset

intro/ (on the side, asked for by the user; the text must not
mention the project context: no 4CT, HOL, CakeML, Candle,
cc.py; it must match the current subset): intro.tex (a
beginner's introduction to AArch64 assembly with only the
subset, with the programmer's chart as appendix), chart.tex
(the chart: two sides of seven panels of 8.9 x 20.3 cm, page 2
the back, print double-sided flipping on the short edge;
folded like an accordion), both including chart-body.tex
(\panel separates the panels, \newside starts the back,
\chartonly is only in the chart, \chartlabel gives panel
numbers for the contents and the index).  chartgen.py
generates chart-enc.tex (encodings), chart-fmt.tex (bit layout
diagrams of the 16 formats) and chart-ascii.tex, after
checking every bit pattern against GNU as (30 random
instructions per form, 300 bitmask immediates) and that each
instruction fits exactly one format.  Eight sample programs
01-answer.s ... 08-signed.s (constants, loop, array, a
subroutine (gcd with udiv/mul), recursion with a stack in
memory, bitmask popcount, signed comparison) and notsubset.s,
wrapper.s (_start: x0 = the label mem, jump to main; halt:
print x0 in decimal), insubset.py (the tests of ARM_DECODE in
the same order).  `make` builds the programs and both PDFs
(no LaTeX warnings), `make test` runs the samples against
their expected output, `make check` also runs blockcheck.py
(every code block of the chart assembles and is in the
subset; the routines pow, sdiv, isqrt, mpadd run against
Python; a routine is a block whose first line is its label)
and panelcheck.py (no panel overflows: LaTeX does not warn).
The arithmetic panel has a grid of all forms of addition and
subtraction (the user asked for it); the routines panel has
mpadd (n-word addition with adcs, the carry kept in x0 across
the loop test, which overwrites C: the subset has no cbnz;
the user wanted adcs shown for gmp-style code).  To make room
(the user: drop something less ARM-related or an example) the
example "if x1 < x2 and x3 != 0" (misplaced in the
subroutines panel) went, and the routines start in that
panel.
`make decodecheck` (top directory, a few minutes) compares
insubset.py with ARM_DECODE in HOL Light (the cc.py
programs, the samples, test.ml, neighbours of mul, udiv and
adc, bit-flipped and random words).

# Consistency (to avoid regressions)

The instruction subset is defined by ARM_DECODE in
hol/arm_rule.ml.  When it changes, change in the same step:
cc.py (check(), the printers), hol/test.ml (the forms and the
rejected list), intro/insubset.py, intro/chartgen.py (ROWS,
FORMATS), intro/intro.tex (the subset table, what is missing,
pitfalls, samples) and intro/chart-body.tex (tables, idioms,
routines, not in the subset, index); then run `make doc`, the
HOL tests (test, example, reduce; rule loaded early with
tools/holarm.sh and late), `make decodecheck`, `make -C intro
check` and `make -C zeta test`.  When cc.py changes: compare
its output for the four reducibility programs with the
previous one, and run `make -C zeta test`.
Facts not to regress on (corrections by the user):
- The C subset restricts only the datatype (unsigned) and the
  memory (locals, one static array): all C operators on
  unsigned are in it, including general *, / and %.  cc.py
  restrictions are cc.py's, not the subset's.
- The user's x86 requirement is only that the ARM subset maps
  cleanly to x86; the details (two-register form, register 1
  for shift counts, ...) were my choices.  The output is now
  three-register by default (mov + op on x86).
- The subset contains mul, umulh and udiv (mul and udiv added
  for zeta/ with the user's agreement, umulh at the user's
  request; the user finds signed division less necessary),
  and adc/adcs (the user asked for C with a carry builtin and
  instructions giving the carry; sbc/sbcs are not in it).
- The C subset has the builtins mulhi(x, y) and carry(x, y, z)
  (compiler extensions the user asked for; gcc/clang get them
  from driver64.c via unsigned __int128).

# The zeta program

zeta/ (the user's request: a restricted C program for the
first m bits of the imaginary part of the n-th zeta zero,
fast with cc.py too, benchmark n = 10, m = 100): zeta.c (n, m
in the initializer; result a[2] = bits before the point,
a[10 + i] the bits, also a[8] = m + 1 and a[9] = e (a
count-prefixed block for ARM_COMPUTE), main 0 or an error code), driver.c (gcc
build, n and m from the command line), wrapper.s (dumps the
result words), zbits.py, test.py (both builds against mpmath,
41 cases), bench.py (all variants, see below).  Method:
fixed point with 32-bit limbs (one per word, two's
complement, F fraction limbs);
zeta(1/2+it) by Euler-Maclaurin (N >= (t + P + 18)/pi so the
terms shrink by 4), theta by Stirling (shifted until |w| >=
0.11 P + 4), Bernoulli numbers as d_n = (2 pi)^n B_n/n! by a
recurrence (stable in that scaling, computed lazily); ln k
by atanh series, atan via a table of atan(k/32), cos/sin by
Taylor after halving 8 times; zeros counted by sign changes
of Z from t = 14 on a grid of 1/8 of the average gap at
64-bit precision (assumes no two zeros closer than that),
Illinois refinement at F = ceil((m - e + 64)/32), the bits
given only if the interval of uncertainty (2^-(P-40)) fixes
them (else 64 more bits).  Errors measured against mpmath:
about 2^-(P-15) .. 2^-(P-20).  Correct (mpmath) for n =
1..400 (m = 20), 158 other cases up to n = 1000, m = 1000.
Result for n = 10, m = 100: e = 6, bits
11000111000110000110011110001010100000001011110110
10000111110001011011100101011000011001011101001001
(t = 49.77383247767230218191678467856...).
User time (per run, batches; load ~1.4): n = 10, m = 100:
cc.py 3.3 ms, gcc -O2 2.3 ms; n = 100, m = 1000: 0.25 s
against 0.22 s; n = 1000, m = 1000: 1.15 s against 0.74 s
(started at 6 ms against 4 ms; improvements: three registers,
running indices in mpmul's inner loop, grid 1/8 instead of
1/16, start at 14, lazy Bernoulli table; product scanning
was slower with both compilers).  89% of the time is in
mpmul, mostly in the 64-bit scan.
Size: zeta.c 1007 lines (879 without comments and blank
lines, 38 functions); cc.py output 4476 lines, 3756
instructions (since then: 1024 lines, 37 functions, 3185
instructions).  zeta/hand/: mpmul written by hand, the subset
version through cc.py --asm (see "Restricted C and hand-written
asm"), the full AArch64 one spliced into the cc.py output
(hand/splice.py, which checks that the hand code uses only
registers the compiled mpmul clobbers; a version using x28 broke
when cc.py's allocation changed):
within the subset (byte pointers, sign handling inline; inner
loop 12 instructions against 15) and in full AArch64
(post-increment, madd; 9).  User time per run (one series,
load ~1.0-1.8; longmul = cc.py with an umulh before every
mul, the cost of multiplying only with LongMul; an earlier
series, before the later cc.py and C changes):

               cc.py  longmul  hand sub  hand full  gcc-O2  gcc-O3
  10, 100    3.3 ms   3.4 ms    2.7 ms     2.8 ms  2.3 ms  2.3 ms
  100, 1000  0.239 s  0.249 s   0.223 s    0.255 s 0.220 s 0.216 s
  1000, 1000 1.143 s  1.158 s   0.899 s    0.917 s 0.748 s 0.763 s

So hand-written subset code gets close to gcc (-O3 = -O2);
full AArch64 adds nothing; always computing the upper half
costs 1-4%.  zeta.c does not use umulh (32-bit limbs).
In decimal the 100 bits give t = 49.7738324776723021819167846785
(28 decimals; the next digits are 63724...).
zeta64.c (driver64.c): the same program with 64-bit limbs
(L = F + 1, products with mul and mulhi, carries with the
builtin carry(x, y, z), x - y as x + ~y + 1, division by
k < 2^32 in two 32-bit steps per limb); the user asked for a
C version with compiler extensions for the carry and the
upper word of a product, and instructions for them (adc/adcs,
umulh).  First version (commit 8010927) without carry: the
branch-free formulas ((x & y) | ((x | y) & ~s)) >> 63.
mpmul (both programs) negates inline instead of calling
mpneg: a leaf without frame (most calls are in the scan at
L = 2, where the cost per call dominates): cc.py 64-bit
0.654 -> 0.598 s at n = 1000, m = 1000.  Correct on 41 cases
(both builds of both programs) and 158 (gcc, first version).
zeta64.c: 1047 lines, cc.py output 3382 instructions; mpmul's
inner loop from cc.py: ldr, mul, umulh, ldr, adds, adc, adds,
adc, str, 2 add, cmp, b.lo (13; hand subset 12 with one index
for both arrays, full AArch64 11 with post-increment; gcc and
clang 12-13: they recompute the sum next to the carry).
User time per run (bench.py: minimum over 3 batches; load
~0.7; hand = cc.py with mpmul by hand, sub = subset; ms for
10, 100, seconds otherwise):

  32-bit limbs  cc.py  hand sub  hand full  gcc-O2  gcc-O3  clang-O2/O3
  10, 100       2.7     2.5       2.6       2.4     2.2     2.3   2.3
  100, 1000     0.216   0.212     0.239     0.214   0.209   0.247 0.249
  1000, 1000    0.891   0.810     0.832     0.748   0.719   0.759 0.763

  64-bit limbs  cc.py  hand sub  hand full  gcc-O2  gcc-O3  clang-O2/O3
  10, 100       2.2     1.9       1.9       1.5     1.6     1.8   1.8
  100, 1000     0.115   0.112     0.111     0.109   0.107   0.105 0.103
  1000, 1000    0.562   0.466     0.457     0.411   0.408   0.399 0.397

  64-bit, no carry builtin (formulas): cc.py 2.8 ms, 0.150 s,
  0.712 s; gcc-O2 2.2 ms, 0.125 s, 0.499 s; clang-O2 2.1 ms,
  0.125 s, 0.467 s.

So the carry builtin gains 15-25% for cc.py and 5-30% for
gcc/clang; 64-bit limbs are 1.6-1.9 times as fast as 32-bit
ones for m = 1000 and 20-35% faster for the benchmark (before
the builtin the benchmark hardly gained: the scan at 64-bit
precision, 2 against 4 limbs, was dominated by the carry
formulas and the per-call costs).  The hand-written subset
mpmul gets within 15% of gcc for large m; full AArch64 adds
almost nothing; the rest of the gap is in the other functions
(cc.py has no loop-invariant code motion or strength
reduction).
cc.py improvements found on the way (all programs 1-3%
shorter): x = x op e in place, a[..] = 0 stores xzr, x >> k as
a condition is tst with a bitmask, no code after an
unconditional jump up to the next label, no jump to the next
label.

# Restricted C and hand-written asm; gcc/clang export

The user's request (2026-11-06): combine restricted C with
hand-written asm, and export a program as gcc/clang source that runs
the same (with the asm if possible).  Inline asm was discussed and not
done (gcc-style operand constraints would have to cooperate with
cc.py's register allocator; extern functions give the same).
- cc.py --asm hand.s: the functions in hand.s (label f_NAME, NAME a
  function of the program, at most 4 parameters, not main) replace the
  compiled ones; the C definition stays (the specification, and the
  version of the export without asm).  Checked (read_hand): every
  instruction in the subset (as + intro/insubset.py), only registers
  with a fixed role or allocated by cc.py (x0-x8, x11-x15, x17,
  x19-x25, x27-x29, x30), x9 and x30 only read, x10 (cc.py's stack)
  not used, no directives, labels only local numbers defined in the
  same function, branches inside it or to halt.  Callers save what it
  clobbers: the fixed roles and the registers it uses.  Output for the
  other functions unchanged (labels renumbered); the reducibility
  programs and zeta compile to the same code as before.
- cc.py --gcc out.c: a self-contained C program (unsigned as unsigned
  long, main as cc_main, prototypes for all functions so the order of
  definitions does not matter, mulhi/carry by unsigned __int128 if used,
  halt as exit); exits with the result; -DCC_DUMP=k prints the result
  and the block a[k + 1 .. k + a[k]] first.  Functions written by hand:
  on AArch64 (unless -DCC_NO_ASM) as top-level asm behind a trampoline
  (AAPCS to cc.py's convention: arguments x0..x3 to x0, x2, x3, x4, the
  address of a in x9, callee-saved registers it uses saved, bl/br x30),
  otherwise the C definition.  Differences: the C stack instead of
  cc.py's (no halt 98), no __trace.  No warnings with gcc and clang
  -Wall -Wextra for zeta, zeta64 (with and without the hand mpmul) and
  reducesweeppacked; NATIVE_CONV programs: -Wall clean (native.ml now
  drops assignments to unused locals and declares only used variables),
  -Wextra warns once (a parameter a function ignores).
- Tests: zeta64 with the hand mpmul via --asm agrees with gcc (5 cases;
  bench.py's subset variant now uses --asm: 0.463 s at n = 1000, m =
  1000, as with the splice); all violations rejected (full AArch64,
  x10, writing x9/x30, other labels, jumps out, undefined local labels,
  directives, x18, main); the export of zeta64 with the hand mpmul
  gives the same bits with gcc and clang, with and without asm (with
  asm 0.56 s against 0.40 s for gcc's own mpmul at n = 1000, m = 1000:
  the trampoline costs per call, and mpmul is called very often with
  short numbers); reducesweeppacked's export returns 0 (31.8 s with gcc
  -O2); ARM_COMPUTE on zeta64 with the hand mpmul (cc.py --hol --asm)
  gives the right bits (all words decode).

# Long-term plan (user)

A Candle kernel rule "compute on machine code": given a
program in the instruction subset and a theorem (a Hoare
triple about array and registers, fault-avoiding, so it
also says that only the allowed memory is touched) the
kernel runs the code natively, without a sandboxing
runtime, and returns a theorem about the result.  A kernel
function checks that the definitions of the semantics are
present (like `compute_init` in candle/prover/compute) and
enables the rule; soundness is proved like Candle's
compute.  Used with the reducibility program for the 4CT.
Running the code: CakeML can already install code at
runtime (Eval in the source semantics, `Install` through the
backend down to labLang/target, a code buffer, cache flush
via `ccache_pc` in targetSem; the verified REPL uses it).
labLang's Install takes the next labLang program from the
compile oracle, checks the bytes in the code buffer are its
encoding, appends it and jumps to it.  Our programs are
labLang, so what is missing is a source-level primitive
"install and run this labLang program on this array" (the
alternative is an FFI call into a reserved code region with
trusted glue).
The proof is to be done at the level of the C subset
(Dafny/Why3 style), compiled down by the infrastructure to
what the low-level rule needs, and the theorem the rule
produces lifted back to a statement at the C level (and
from there to reducibility).
The triples of the low-level rule are partial: if the
precondition holds, the program does not go wrong (no
access outside the allowed memory or registers, no jump
outside the program) but may not terminate; if it
terminates, the postcondition holds.  Termination comes
from the run itself.
Prototype in HOL Light with a separate process (OCaml 4.14,
measured, static 130 KB binary): Unix.create_process +
waitpid 0.06-0.08 ms (posix_spawn: independent of the
parent's heap size, same with 96 MB), Sys.command (via sh)
0.35-0.44 ms, writing the binary first adds 0.03-0.06 ms,
running as + ld each time 3.3 ms in total.
Decisions of the user (in order):
- The rule takes a safety theorem (formal sandboxing, no
  run-time checks); a fault-checking variant is not wanted.
- Two files: hol/arm_rule.ml is the rule and the activation
  check, loaded early, right after parser.ml (in Candle it
  would be part of the kernel); hol/arm_machine.ml defines
  and proves what the activation wants to see, loaded late.
  ARM_COMPUTATION <=> F as hypothesis of every result, no
  kernel change.
- The rule is about ARM machine code directly (the x86
  portability of the subset is "for morals"), as close as
  possible to CakeML's semantics, for a conservativity proof
  in Candle.  Model: HOL4's L3 arm8 (/usr/local/git/HOL,
  examples/l3-machine-code/arm8/model; it builds in 16 s from
  a copy in the scratchpad with only common/Import, and hol
  < dump.sml prints its definitions; HOL4 can evaluate it as
  an oracle).  Words: HOL Light's `:64 word` there.
- Two layers (the user's proposal after the first attempt
  got complicated): a simple semantics for the rule (nums,
  only our instruction words) and later a faithful HOL Light
  transliteration of the L3 fragment, related by a proved
  theorem.  Simple layer first.
- Relational style: there exists an initial state with the
  given properties that reaches a halted state with the
  reported properties; reported registers are a parameter.
- Halted: pc just after the code ("jump to the end").
- Code separate from data: instruction k at c + 4k, any other
  pc is a fault; data memory 64-bit words, aligned accesses.
- Relocatable: the safety theorem holds for every placement
  allowed by ARM_PLACE, the rule chooses c and b itself
  (code at an arbitrary location is the goal; adrp is not in
  the subset, it was included without reason, and it would
  tie behaviour to the page of the pc).
- 107 activation theorems are fine (making it ~80 would not
  be worth the uglification).
- The decoder is slimmed to the forms cc.py emits (now 101
  theorems, 60 constants): no movn, shifted add/sub
  immediates, shifted or inverted register operands (bic,
  orn, eon), asrv/rorv, sbfm/bfm, bl/blr/ret, conditions
  other than eq/ne/hs/lo, and no stack pointer (the
  encodings where register 31 is sp are rejected; state
  without sp, N and V).  cc.py's add/sub/cmp immediates are
  0..4095 (the shifted form was allowed but never used).
- Extended with mul, umulh and udiv (Multiply, MultiplyHigh,
  Division: L3's MultiplyAddSub with Ra = xzr, unsigned
  MultiplyHigh and unsigned Division, x / 0 = 0): 104
  theorems, 63 constants.  Then ldr/str [xn, xm, lsl #3]
  (LoadStoreReg, for cc.py's indexed addressing) and adc/adcs
  (AddCarry: L3's AddSubCarry with sub = F; CakeML's arm8
  target uses adcs and adc for its AddCarry), at the user's
  request for an instruction giving the carry.

hol/arm_rule.ml (trusted, early; only fusion.ml and the
syntax functions up to parser.ml, parses only when
activating or running; a module Arm_rule with a signature):
arm_types (bool fun num prod list option ainstr astate),
arm_constants (90 constants with types: 35 for logic, numbers,
pairs, options and lists, 38 ARM_ functions, 17 constructors of
ainstr; "65 machine constants" earlier was a miscount), and the
106 statements (14 + 29 + 61 + 2; ARM_RUN has one clause per
constructor, ARM_DECODE is one equation):
arm_spec_logic (bool.ml's eight definitions, COND, LET,
LET_END, FST, SND), arm_spec_num (29, phrased with _0,
including <=, EXP, DIV/MOD as conditional recursions),
arm_spec_defs (61 equations of the simple semantics) and
arm_spec_steps (the two introduction rules of ARM_STEPS).
The semantics: state ARM_STATE pc reg z c mem (all nums
and the flags Z and C, mem a = word at aligned address a);
ARM_DECODE gives the instruction (type ainstr, the fields of
L3's arm8, 64-bit only) of a word of the subset: movz/movk,
add/sub/adds/subs (12-bit immediate or register; cmp, cmn),
adc/adcs, and/orr/eor/ands with bitmask immediates
(ARM_BITMASKS = DecodeBitMasks) or registers (mov, tst),
lslv/lsrv, mul, umulh, udiv, ubfm (lsl/lsr immediate, ubfx,
...), adr, b.eq/ne/hs/lo, b, br, ldr/str (unsigned offset),
ldur/stur and ldr/str [xn, xm, lsl #3]; register 31 is xzr,
the encodings where it would be sp are rejected.  ARM_RUN
executes (NONE for an unaligned access or one outside
[b, b + 8 * size)), ARM_FETCH/ARM_EXEC/ARM_STEP, ARM_INITIAL
code c regs data b size s (pc = c, ARM_REGS s regs,
ARM_WORDS s b data, rest of the region 0), ARM_HALTED,
ARM_PLACE code size c b (c MOD 4 = 0, b MOD 8 = 0, both
regions inside [65536, 2^40], not overlapping).  The rule:

    A |- !c b. ARM_PLACE code size c b ==>
               !s s'. ARM_INITIAL code c regs data b size s /\
                      ARM_STEPS code c b size s s'
                      ==> ARM_HALTED code c s' \/
                          ?s''. ARM_STEP code c b size s' s''
    ----------------------------------------- ARM_COMPUTE outs lo
    A, ARM_COMPUTATION |- ?s s'. ARM_INITIAL code c0 regs' data
      b0 size s /\ ARM_STEPS ... s s' /\ ARM_HALTED code c0 s' /\
      ARM_REGS s' [i,v; ...] /\ ARM_MEM s' lo' = LENGTH ws /\
      ARM_WORDS s' (lo' + 8) ws        (ws = [w1; ...; wn])

regs and lo may mention c and b (numerals, +, *); regs', lo'
their instances.  The output in memory starts with a count: the
word n at lo, then n words (the epilogue checks that they fit in
the data region, else exit 4, and the rule fails with "the count
at lo exceeds the data region"; no theorem).  At first the count
was the head of the list ([n; w1; ...]); the user asked for it to
be the LENGTH of the list instead.  The first version took the
length len as an argument; for NATIVE_CONV a count-prefixed
variant ARM_COMPUTE_PREFIXED was added, and then (the user:
"there are no existing users") it replaced the fixed-length
rule under the name ARM_COMPUTE.  The callers were adapted:
test.ml stores the count 15 at b, example.ml has the data
[2; 5] (output [5; 7]), reduce.ml requests the flag (output []
on a normal halt), zeta.c/zeta64.c also write a[8] = m + 1,
a[9] = e (cc_compute_words file 8 gives [e; bits]).
Native run: data at b0 = 4 MB, code at c0
(64K-aligned, above the data), prologue at c0 - 4096 sets the
registers and branches to c0, epilogue at c0 + 4 * LENGTH
code saves the registers (tpidr_el0 as scratch for x0) and
writes them and the requested words
to stdout; linker script with separate segments; as + ld +
run via Sys.command.  ARM_COMPUTATION is F unfolded, built
with the primitives; results via ASSUME, EQ_MP, MK_COMB,
BETA, TRANS, INST.  arm_rule.ml loads unix.cma.
Forms used (cc.py output, 2026-11-05): the reducibility
programs use no adc, adds, udiv, umulh and one mul
(straightpacked); zeta adds udiv and mul, zeta64 also adds,
adc and umulh (2).  All programs use lslv/lsrv (1-17 each; a
first count merged them with the immediate lsl/lsr and wrongly
said they were unused).  No program uses ldur/stur, adcs,
cmn/adds immediate, ands with a destination, orr immediate into
a register or ubfm other than lsl/lsr; these are only
conditions inside ARM_DECODE (no constructor of their own).
zeta64 without mulhi (the upper word from four 32 x 32
products, mul only; lo still one mul): user time 10-26% more
with cc.py (0.558 -> 0.616 s at n = 1000, m = 1000), 22-34%
with gcc/clang -O2 (0.410 -> 0.502, 0.392 -> 0.503 s); still
faster than 32-bit limbs (0.891 s with cc.py).
hol/arm_machine.ml: define_type for ainstr and astate,
`define` on arm_spec_defs, ARM_STEPS inductively, the other
statements from bool.ml's definitions or by tactics (MESON
only as the last resort: it loops on the _0 forms), then
arm_activate; loads arm_rule.ml itself in a normal HOL Light.
ARM_RUN is defined by new_recursive_definition over ainstr
(define took 535 s on it); loading and activation now take
seconds.  test, example and reduce all pass with the rule
loaded early (tools/holarm.sh) and late (repl session).
hol/arm_tools.ml (untrusted): ARM_EVAL_CONV (computeLib, lazy
conditionals; numeral arithmetic by NUM_*_CONV) and
arm_assemble (GNU as + objcopy to instruction words).
hol/test.ml: a program with every instruction form (135
steps), the rule with the relocatable safety theorem assumed
against step-by-step evaluation in the logic at the placement
the rule chose: all 31 registers and 16 memory words agree;
53 instructions outside the subset (the dropped forms,
register 31 as sp, 32-bit, other instructions) decode to
NONE (test_rejected).  reduce.ml's cc_undecoded: every code
word of the four cc.py programs and of zeta decodes;
cc_compute_words runs zeta/zeta.c and zeta64.c (build/zeta.hol,
zeta64.hol from cc.py --hol) through ARM_COMPUTE: the theorems
have the right 100 bits (native run 3.8 ms).
hol/example.ml: a 7-instruction program; the rule's theorem
(EXAMPLE_RESULT_ALL) and the safety theorem (EXAMPLE_SAFE)
proved by hand for every placement: symbolic evaluation with
computeLib, normalizing address arithmetic ((x + m) + n,
(x + n) - x), deciding the remaining conditions by ARITH from
the facts of ARM_PLACE, and the safety by going back from the
halted state (ARM_STEP is a function, ARM_STEPS_CASES); the
rule gives exactly the instance at its placement
(EXAMPLE_AGREES).
hol/reduce.ml: cc_compute on the output of cc.py --hol (make
builds build/m/NAME.hol: memory size, flag index, the code
words assembled by as with halt at the end, data), safety
theorem assumed, x9 = b, x10 = b + 8 * size, flag at
b + 8 * flag.  sweeppacked: x0 = 0, flag 0 (again after the
slimming, identical code, native 99.6 s under load 3.4 with
another HOL Light at 100%), native 45.4 s
(as fast as the standalone binary, about 45 s; the prototype
with instruction indices and a jump table for returns was
10% slower), writing files 0.05 s, as + ld 0.02 s, 46.8 s in
all with loading.
Whenever the activation set (signature or statements in
arm_rule.ml) changes, run `make doc` (the user asked for this).
`make doc` writes doc/armspec.pdf (tools/armspec.py: the
signature and the theorems in HOL Light input syntax,
generated from the lists in arm_rule.ml, so it shows exactly
what is checked; the .tex and .pdf are not in git).
tools/holarm.sh starts a HOL Light with arm_rule.ml inserted
after parser.ml (modified copies of hol.ml and hol_lib.ml in
build/hol/, the installation is untouched), reading phrases
from stdin in hol/.
HOL Light sessions: ~/claude/hol-light/bin repl-* scripts
(repl-new-template 4ct in hol/); the sessions cannot see
/tmp files.  `o` is a keyword in HOL Light's OCaml, and
num_of_int is shadowed (use Num.num_of_int).  Tuples need
parentheses around equations and conjunctions; type
annotations are needed for free variables in hypotheses.
Vetting of the machine code waits until the machine is
quieter.

hol/Help/ (the user's request): pages in HOL Light's .hlp format for the rule
and its tools; arm_machine.ml adds the directory to help_path.  The examples
are real output: when the rule changes, adapt these pages too.  No itemize in
them: doc-to-help.sed mangles it (and use {{| for a literal {|).

# Evaluation by native code (NATIVE_CONV)

The user's request (2026-11-06): Isabelle-like evaluation (equations
compiled to a program, the result pulled back to a theorem), in HOL
Light first, with ARM_COMPUTE as the only oracle and proper kernel
proofs for the glue at each call; the theorems that are to be proved
once (per program or in general) are postponed: they are hypotheses.
The rule extension for output of unknown length was agreed by the user
(I had proposed a register with the length; implemented as a count
word at the start of the output block instead: easier from C, same
idea; first as ARM_COMPUTE_PREFIXED next to the fixed-length rule, now
the only ARM_COMPUTE outs lo).  Benchmarks (the four of the
Candle compute paper: fact, primes_upto, rev_enum, Game of Life) are
postponed until this is ready.
- hol/native.ml (untrusted): type cv = Cnum num | Cpair cv cv; LIMBS,
  SERA/SER (prefix serialization: 2L and L limbs for a number, 1 for a
  pair); encoders cv_of_num, cv_of_bool, cv_of_prod and cv_of_T for
  each datatype (defined on demand, constructor k: Cnum k, Cpair (Cnum
  k) a, Cpair (Cnum k) (Cpair a1 (... an))); ARM_SAFE, ARM_CORRECT,
  ARM_CODE_OK code size inp outp (safe for every placement, and a
  normal halt with x0 = 0 leaves LENGTH (SER outp) at b and SER outp
  after it;
  registers x9 = b, x10 = b + 8 size as cc.py wants); ARM_WORDS_EQ and
  NATIVE_RESULT (proved).  NATIVE_CONV eqs tm: tm closed; its maximal
  value subterms are the data (inputs; programs are cached per term
  shape and equations); result
    ARM_COMPUTATION, |- !x1..xn. ARM_CODE_OK code size inp (enc t0),
    |- !x y. SER (enc x) = SER (enc y) ==> x = y  |-  tm = v.
  The glue: encoding and SER conversions (linear; LIMBS of a numeral
  >= 2^64 splits off 64 bits of the binary numeral structurally: 16
  nibble lemmas, native_poly, NATIVE_LIMBS_STEP, about 1 ms per limb:
  3^20000 (496 limbs) 0.5 s, against 16 s with NUM_DIV/MOD_CONV per
  limb, which is quadratic), ARM_SAFE unfolded for the rule, one MP with
  NATIVE_RESULT (CHOOSE cost 70-90 ms per call: free-variable checks
  over the code in the hypotheses; SPECL instead of one INST 45 ms),
  the decoded value checked by the same conversions, injectivity.  Per
  call (fact 25): 4 ms glue + about 30 ms for as + ld + the run.  Code
  run at each call must not contain quotations (each is parsed when
  run, 50-100 us): they are the constants native_t_*.
- The compiler (OCaml in native.ml): equations (constant applied to
  patterns: variables, numerals, SUC p, pairs, constructors, T/F; the
  equation's constant must have its generic type) -> intermediate
  language (lambda lifting, closures by defunctionalization with a
  dispatcher r_apply, partial and over-application, let, paired
  lambdas (GABS), lazy if, /\, \/, ==>) -> C subset (self tail calls
  as loops, more than 4 arguments through a[G_ARGS + i], type-directed
  (de)serialization) -> tools/cc.py --hol -> code words.  Built-in:
  numerals and + - * DIV MOD EXP < <= > >= SUC PRE EVEN ODD MIN MAX,
  = on any type without functions, ~, FST, SND, COND, LET; default
  equations for HD TL LENGTH APPEND MAP REVERSE FILTER EL ALL EX MEM
  ITLIST REPLICATE LAST I o.  Not supported: open terms, nested
  datatypes, match expressions.
- hol/native_runtime.c (C subset): values 4n+1 (n < 2^62) or 4p (a block:
  header 2L+1 for a bignum, 2^33 k + 2n for constructor k with n fields, 2^33
  k + 2^32 + 2n for a closure: equality halts with 3 on closures, as = at a
  type variable can meet functions at run time and structural equality of
  closures would be unsound); bignum + - * DIV MOD EXP (divisor < 2^32 by
  32-bit steps, otherwise binary long division), compare, structural
  equality; errors halt at once (1 no equation matches, 2 out of memory, 3
  bad closure, 5 bad input; 98 stack overflow from cc.py).  Tested with gcc
  against Python (4000 random cases), before the garbage collector.
  Garbage collection (added for the tame benchmark, 2026-11-06): copying
  (Cheney) between two semispaces; the roots are the frames of the
  generated functions (a frame stack in the array): a value live across a
  call is kept in a slot a[fp + k], the other values (parameters,
  variables, temporaries) are C variables, saved in slots around the call
  of r_gc at the safe points where they are live (liveness from the first
  and last line mentioning a variable: the generated code jumps back only
  to the loop head); a function without values in slots across calls
  pushes its frame only for a collection.  So cc.py's registers and frames
  never hold a value across a collection.  (The first version kept every
  value in a slot: Tri 24.8 s against 18.3 s.)  Collections only at safe
  points of the generated code (entry or loop head, and after every call:
  with safe points only at entries, fact 2000 ran out of memory in the
  multiplications on the way back), when the heap pointer passes G_GCLIM
  (3/4 of the semispace); the runtime functions allocate within the margin.
  Blocks have at least 2 words (forwarding: header 0, new value in the
  second word); slots above the frame top are cleared by a collection (up
  to the high-water mark G_SSMAX).  Fresh memory is no longer 0: r_allocz
  for r_mul and the long division.  Array 2^25 words (native_heap), of
  which the frame stack 2^21 (native_frames) at the end; the globals G_...
  are a[0 .. 63] (in reach of ldr/str immediates: at the end of the array
  each access took movz, movk, add, ldr), main first moves the input up by
  64 words; cc.py stack 2^21 (native_stack).  native_test.ml passes with
  native_heap 2^18, native_frames 2^15 (many collections;
  native_test_again () reruns all tests).
- Optimizations (for the tame benchmark): small numbers inline (=, +, -,
  SUC, comparisons: a runtime call only for blocks; a comparison with a
  literal is one compare), r_apply finds the closure kind by binary search
  (gcc makes a jump table of the chain of ifs, cc.py does not), inlining
  of small non-recursive one-clause functions (native_inline_size, one
  round, arguments let-bound then matched), specialization of functions on
  closure literal arguments (native_specialize: a parameter that is only
  applied or passed on unchanged in self-calls is replaced by the leaves of
  the literal, nested closure literals included; let-bound closure
  literals are substituted; an application of a closure literal with all
  its arguments is a direct call), alternating specialize, inline,
  specialize, inline, specialize.
- cc.py got the builtin halt(e).
- hol/native_test.ml: numbers, the four benchmarks (small), datatypes,
  options, pairs, laziness, lists, lambdas, closures, partial
  application, 7 arguments, mutual recursion, strings, failures;
  native_test_ok.

# The Flyspeck-Tame benchmark

The user's suggestion (2026-11-06): benchmark NATIVE_CONV on the tame
graph computation of the AFP entry Flyspeck-Tame (Bauer, Nipkow): for p =
0..3, samet (tameEnumFilter p) Arch (enumerate the tame graphs with a
p+3-gon seed modulo isomorphism, compare with the archive Tri, Quad,
Pent, Hex).  The user: Isabelle is a memory hog, only run what is needed
to see the code equations; do not use Isabelle's generated SML (our own
infrastructure is to deal with the equations); no proofs in the port
(CHEAT_TAC), it is only about performance.
- Isabelle2025-2 is in /usr/local/src/Isabelle2025-2 (not on PATH), the
  AFP in /usr/local/src/afp-2026-05-13; HOL is built, HOL-Library not.
- tame/: Tame_Export.thy (imports only ArchCompAux, no proof theories;
  the interpretation of ArchCompProps with sorry; writes the code
  equations of tameEnumFilter, samet, pre_iso_test to code_thms.txt, as
  code_thms prints them, and export_code to build/tame/code), ROOT
  (session Tame_Export = HOL, theories of HOL-Library, Flyspeck-Tame,
  Trie loaded as needed), Makefile (`make -C tame export`, about 1 min,
  poly 1.9 GB + java 1.4 GB; the build in its own process group, which
  watch.sh kills when available memory drops below 700 MB).  My first
  watchdog killed by name (pkill -f/-x) and quit other programs of the
  user: never again.  211 constants, 1186 lines.
- hol/tame.ml: the equations in HOL Light (tame_def: the new names parsed
  as variables, types by inference, new_constant, CHEAT_TAC): types
  facetype, face, graph, trie (nested), iarray; case constants
  case_list, case_option; nat as num; MAP/FILTER/APPEND/HD for map,
  filter, @, hd; rev, enum, minimal clash with HOL Light (irev, ienum,
  iminimal); tame_eqs; tame_archive "Tri" etc. reads the archive files.
- Compiler extensions for it: case constants (equations c f1..fn p =
  fi ys) compiled to lazy matches (Ecase), constants without arguments
  evaluated once (cells at the bottom of the frame stack, roots), nested
  datatypes (constructors of the type of the first clause), applied
  paired lambdas; glue: iterative LENGTH conversion and SUBS_CONV instead
  of a rewrite in native_place (the code list has 31905 words; a term net
  of LENGTH code overflowed the stack).
- The benchmark is Quad (the user: do not run all sizes, that wastes
  cycles); Tri for quick measurements.  One compiled program for all p (p
  and the archive are data).  Baseline (a timing reference only, not part
  of our infrastructure): Isabelle's generated SML (build/tame/code) in
  plain Poly/ML 5.9.2 (Isabelle's contrib, --maxheap, no Isabelle), user
  time: Tri 4.9 s, Quad 1169 s.  The SML runs the same algorithms (lists,
  nth, nat as IntInf; only IArray is a vector).
- Results (|- samet (tameEnumFilter p) Arch <=> T, 3 hypotheses; times:
  compile, input glue, rule (with the native run), output glue):
    Tri:   1.8 + 0.02 + 12.0 (run 10.9) + 0.4 s
    Quad:  1.5 + 98.7 + 2642 (run 2639) + 0.3 s (input glue since
           then: 2.5 s, cv 1.25 s and SER 1.3 s, measured separately)
  The first version (27.9 s and 6913 s native) gained step by step (Tri,
  native time including the input glue): inline small numbers and r_apply
  by binary search 24.8 s, values in C variables 18.3 s, globals at the
  start 15.6 s, inlining 15.0 s, specialization 13.1 s, with nested
  closure literals 12.6 s, lazy frames 12.4 s.  gcc -O2 on the same C:
  8.3 s (19.9 s for the first version): the rest of the gap to gcc is
  cc.py's code (no loop-invariant constants: header words with movz/movk
  in every iteration, moves, its own prologue with a stack check); the gap
  to Poly/ML is a factor 2.2 (Tri and Quad alike).
  The garbage collector does not matter here: on Quad the live data stay
  at about 0.6M words of a 15.7M-word semispace (instrumented gcc build).
  Input glue: SERA with a theorem per numeral (accumulator a variable,
  then INST) and INST for pairs (90 s -> 1.3 s on Quad), the encoder
  clauses by native_fast_rewr (structural matching, INST_TYPE cached,
  INST: 7.2 s -> 1.25 s).
  Profiling: gprof on a gcc build of the generated C (build/prof, not in git:
  driver.c with mulhi, carry, halt and prototypes; the input words dumped
  from HOL), no perf on this machine.

# Comparison with Kepler in One Kernel

compare/comparison.tex (`make -C compare`, A4, 4 pages; the user's
request, 2026-12-23): our ARM_COMPUTE/NATIVE_CONV against J. Urban's
hl-native-reflection (X86_RUN, a proved 987-byte interpreter,
proof-producing bytecode compiler, Kepler in one HOL Light process;
clone in build/ext/, read at commit c9c6fcf).

# Formalizing the RSST proof (plan) and the decompiler (pilot)

Goal of the user (2026-12): formalize the RSST proof as faithfully as
possible in HOL Light, with the computations run as ARM code by the
rule, so without meaningful assumptions besides the rule; that the rule
could be proved conservative (as in Candle) stays an idea for later;
after that maybe the topological version, as Gonthier did.  The repo is
public now.
Decided by the user (2026-12-29, my recommendation): no hypermaps (they
are Gonthier's; the user wants to follow RSST).  Plane graphs are
triangulations as finite graphs with the neighbours of each vertex in
cyclic order (as in RSST's data) and Euler's formula, in RSST's own
terms; drawings in the sphere only at the end, for the topological
version.

The decompiler (first a pilot for stillreal of the straight port):
- hol/decomp_thms.ml: theory.  State descriptions (k,l,A): instruction
  index, register values, memory as an array A of words.  ARM_SIM ... X
  W d: if the option W is SOME e the code gets from d to X e, changing
  only the registers of a list (total correctness; NONE = fault or no
  termination).  One rule per instruction form, SIM_CUT (a piece of
  code inside another), ITER/SIM_ITER (loops), ITER_RULE (invariant and
  measure).  No rules for umulh, adds/adcs/adc and adr.
- hol/decomp.ml: decompile name size prog k0 n args frame: control
  flow, liveness, constants, loops, then symbolic execution; defines one
  function per loop (name_K, K the index of its instruction) and per
  large join, and proves the ARM_SIM theorem (hypotheses ARM_PLACE and
  code = the program).  Frames on the stack and calls of functions that
  were decompiled before; no recursion.
- Pitfalls: MESON with many or arithmetic assumptions explodes (state
  small lemmas separately), NARITH_TAC passes only relations between
  numbers to ARITH_TAC, `I` and `T` are constants.

## (3.2): the verified reducibility program

RSST_3_2 (hol/rsst_32.ml) is proved: ARM_COMPUTATION |- every good
configuration is D-reducible (THICK C = []) or its contract has at most
4 edges and is a contract.  The program is run by ARM_COMPUTE; no other
hypotheses, no CHEAT_TAC or mk_thm in the files it uses.
- My design choice (not the user's): not the straight port but a new,
  smaller program, port/src/verified.c.  Edge numbering and constraint
  tables come in as data instead of being computed (they are checked in
  the logic against GOOD), no recursion, no parity filter, no bit array
  `real`; the signed matchings are made once per ring size by scanning
  the words w < 3^r (the configurations are sorted by ring size) and
  the surviving ones are kept as records (depth + 16*on, code, choices).
- The algorithm is that of sweep.c (the user wanted the two runs
  together below a minute, and the hot loop by hand): a table around
  a[1048576], indexed by signed codes, with 0 for a dead colouring and
  otherwise bit 63 and two numbers of marks from surviving matchings:
  those with on = 1 and this sign (low half), those with on = 0 (high
  half).  matchings and count run once per ring size; the table (at
  8000000) and the list of records (at 2000000) after a first reduce for
  the ring are saved and copied back for each configuration.
- The inner loop, check(e), is written by hand in the subset:
  machine/aarch64/check.s, 40 instructions (cc.py --asm); the C version
  stays in verified.c.  786 instructions in all, 35065536 words of
  memory, 49355 words of data.  User time: 39.3 s, with check from
  cc.py 41.8 s (the previous program, as reduce.c, with rounds: 69 s).
- tools/mkverified.py makes port/reduceverified.c and the certificate
  build/m/verified.edges (the numbering of the edges); `make
  build/m/verified` makes these and the build/m/verified.hol that the
  HOL files read.  Data per configuration: r, m, m rows, m', m' rows; 0
  at the end; four bytes per row (k: another colour than edge k, 64 + k:
  the same colour, 127: nothing).
- hol/program.ml decompiles the program; hol/wp.ml has WP q r (r does
  not fail and its result satisfies q) and the tactics (RUN_TAC);
  hol/codes.ml the mathematics (signed matchings, indices of
  colourings, records); hol/check.ml proves check.s and codes;
  hol/sweep.ml add, count, kill, sweep and reduce; hol/verify.ml the
  other functions, up to MAIN: if main returns 0 then CHECKED for every
  configuration in the data.
- The invariant (STATE P A L on n in sweep.ml): P is a set of signed
  codes, each with all marks that it needs from records whose codes are
  all in P.  Then the words of P never become 0 and no such record is
  removed.  P is PSET r K for a consistent set K, and what is proved for
  the saved table holds for all K at once (READY in verify.ml).
- Byte pointers that change in a loop (dc_pointers in hol/decomp.ml) are
  for code written by hand; they are only on for check.
- Pitfall: the decompiler makes constants with the names it is given, and
  these can be variables in files that are loaded later: `add` (now addup)
  broke Multivariate/topology.ml.  tools/clash.py does not see this.
- Pitfall: REWRITE_TAC[UPD] also unfolds the memory inside other
  predicates (STATE P (UPD ...)): split the conjuncts first.
- hol/tables.ml: the tables are right (SOUND: colourings of table 1 are
  tri-colourings; COMPLETE: every tri-colouring modulo the contract is in
  table 2 up to a permutation of the colours), CHECKED_REDUCED, and
  DATA_CHAIN for the list of all configurations.
- hol/tabledata.ml: evaluation in the logic, a few inferences per pair
  of neighbours and per entry: TABLE_DATA (55 ms per configuration, 34 s
  in all).
- hol/rsst_32.ml: every run halts (the safety theorem for the rule),
  the run, RSST_3_2.
- The argument is one-sided: the set K of critical colourings stays live
  in the program; the program is not proved to find the critical set.
- Loading rsst_main.ml in a fresh session takes 23 minutes (at nice 19, on a
  shared machine; it passed on 2026-12-31), of which the two runs take about
  39 s and 11 s; build/m/verified.hol and .edges and build/m/cartwheel.hol and
  .slots must be there (make builds them).  `prove`
  refuses hypotheses: prove_arm in rsst_main.ml allows ARM_COMPUTATION.
- A proof counts only when a fresh session with the real `prove` has
  accepted it.  A development `prove` with a time limit that goes on with
  mk_thm hid failures here, and a MESON that succeeds in one session can
  explode in another (the names of its variables differ).

## (4.4): the verified discharging program

port/src/cartwheel.c with the data of tools/mkcartwheel.py (`mkcartwheel.py
SIZE out.c code.c [slots]`): a new program (my design), not discharge.c.
- An axle gives for each position around the hub the set of possible degrees
  (8 bits: 5, ..., 11, 12 or more).  The invariant is a covering: every
  neighbourhood is good (a good configuration appears or the charge is <= 0)
  or fits an axle on the stack.  Lines of data: 1 split the top axle, 2 t
  bounds for sets of spokes that cover each spoke twice (t = 0: it is
  reducible; degree 12: at most 5 from one spoke), 3 symmetry (it fits,
  rotated or reflected, a set M that is disjoint from all axles on the
  stack).  bound() splits by itself, on the rules and the configurations.
- The data of the case distinction need no check (the program checks them);
  only the tables of configurations and rules do.  Loops have fuel or bounds,
  so that termination is easy.
- Degrees 5 and 6 (by hand in the paper) are one line each: 6 ms and 2.6 s.
  Degrees 7 ... 11 use the presentations of RSST.
- All degrees together: 1107 instructions, 280000 words of memory, 68555 of
  data; about 8 s with gcc -O2, 10.9 s from cc.py (both return 0).
- hol/cartprog.ml decompiles it (the calls come from tools/cartprog.py); every
  function with a frame must be called at one depth only.  In hol/decomp.ml a
  bug with flags that mention an argument register was fixed (it failed, it
  did not prove anything wrong).
- A bug that made everything too fast: 1 as mark for "reducible" was also the
  code of a split.
- The proof, in the order of loading (WP as in hol/verify.ml):
  hol/rsst_place.ml: the places 0 ... 5n of the program as vertices (PV) of a
    wheel (WHEEL_AT G w v n; n = 12: 12 spokes or more), triangle table.
  hol/rsst_entry.ml: the 633 configurations in the data by evaluation
    (conf_seen; needs build/m/cartwheel.hol and .slots).
  hol/rsst_search.ml: skeleton, match, search (a hit gives NEARBY G w).
  hol/rsst_flows.ml: bits, FITTED (a wheel fits an axle), halve, outlets,
    flows.
  hol/rsst_bound.ml: degrees, leaf, bound; CAPPED (a bound for a set of
    spokes), COVERED (the invariant of the stack).
  hol/rsst_charge.ml: turned and reflected wheels (MOVED_PV), the charge as a
    sum over the spokes, charges.  SETTLED: NEARBY or charge <= 0.
  hol/rsst_symmetry.ml: symmetry.
  hol/rsst_cases.ml: cases, main, ALL_SETTLED.  With 12 spokes the bound (at
    most 5 from spoke 5) is used for all turned wheels together.
  hol/rsst_data.ml: the tables INDEXED and RULED by evaluation, MAIN_DATA.
  hol/rsst_44.ml: every run halts, the run by ARM_COMPUTE, NEAR_POSITIVE.

## The skeleton of the RSST proof

FOUR_COLOUR_THEOREM: |- !G. PLANE G ==> COLOURABLE G in HOL Light,
with ARM_COMPUTATION (the hypothesis of the rule) as its only hypothesis and
only the three axioms of HOL Light; rsst_main.ml checks this at its end.
All statements of the paper that it uses are proved; (3.2) and (4.4) by
running ARM code.  UNPROVED (mk_thm plus the list rsst_unproved) is no longer
used.  Load rsst_main.ml in hol/ (the other files through needs).
- hol/rsst.ml: the definitions, and the data read from
  rsst/reduce/unavoidable.conf (GOOD, 633 configurations) and
  rsst/discharge/rules (RULES, 67 = the 32 rules with mirror images, all
  of value 1).  Graph = (vertices, adjacency, NEXT u v = the neighbour of
  u after v); PLANE is Euler's formula; simple graphs (the paper allows
  parallel edges).  APPEARS and PROJECTION allow both orientations.  A
  configuration is given by the rows of its free completion.
- hol/rsst_graph.ml: orbits, regions, triangles, counting, (4.2).
- hol/rsst_plane.ml: planarity from Euler's formula, by counting sets:
  PLANE_EVEN (plane if and only if every set of edges that meets every
  region in an even number of darts is a cut), and (2.4) from it.
- hol/rsst_kempe.ml: (3.1).  A chain (LINKED, CHAIN_END: two involutions)
  is a cut, so another chain stays at one side of it.
- hol/rsst_surgery.ml: deleting (PLANE_DEL) and contracting (PLANE_CON) an
  edge, induced subgraphs (PLANE_SUB), all from PLANE_EVEN; (2.5).
- hol/rsst_rigid.ml: GOOD_RIGID, more facts about the 633 configurations by
  evaluation (corners, ring rows, GAPS: the neighbours in K of a vertex of K
  determine the others).
- hol/rsst_project.ml: (3.3).  The maps around the vertices of K (EXTEND)
  agree at the ring (GLUE); MIRROR for the other orientation.
- hol/rsst_wrap.ml: (3.4).  K is connected (CHAINED, evaluated), so a
  projection has one orientation (ORIENTED); the walk around a ring vertex
  goes through K (RING_WALK).
- hol/rsst_short.ml: (3.5), without Jordan or counting triangles: if there
  is no short circuit, three mutually adjacent vertices are a region
  (NO_SHORT_3), a 4-circuit has a chord (NO_SHORT_4), and a 5-circuit without
  chords is a wheel (NO_SHORT_5).
- hol/rsst_birkhoff.ml: (2.1), my own route: adding a chord in a corner keeps
  the graph plane (PLANE_CHORD), so a minimal counterexample is a triangulation
  (flip an edge and contract: MIN_CORNER); a circuit separates its two sides
  (JORDAN); a circuit without chords has a disc at each side (DISC), whose
  colourings are a consistent set by (3.1) (SIDE_FACTS), and two such sets for
  3, 4 or 5 edges always meet (NO_PAIR: Kempe changes on lists of colours, then
  TAUT), so that the colourings of the sides fit together (GLUE_SIDES).
- hol/rsst_wheel.ml: for (4.4), the vertices within distance 2 of w (the
  paper's (4.1)): SPOKE G w v i (the neighbours of w), FAN G w v i j (those
  of the spoke i + 1, from the spoke i on), which are equal (FAR_EQ) and which
  adjacent (FAR_ADJ), and MIN_DEG (degrees >= 5).  TIGHT is internally
  6-connected in a form that holds for the mirror image too.
- hol/rsst_outlet.ml: the 67 rules as bounds on degrees at places (j,m) around
  w (SPOT; m = 4 is the spoke itself), each translated by a proof (ou_rule):
  FLOW_IN, FLOW_OUT.
- tools/clash.py finds names (ML or constants) that are defined twice or hide
  a name of HOL Light: these made a fresh load fail once (three commits had
  only been checked file by file).  Each file ends with
  type_invention_error := false, because the ARM files need that.
- hol/rsst_good.ml: GOOD_FREE (the rows are free completions) and (3.6),
  by evaluation in the logic, no ARM code.
- hol/rsst_main.ml: the statements and the derivations.
- Differences from the paper (my choices): (2.1) and (2.3) say that there
  are at least 5 vertices (as printed (2.3) is false for the
  triangulations with 3 and 4 vertices: no short circuits, no good
  configuration); (4.4) speaks of the charge of a vertex in the
  triangulation, not of cartwheels; (3.4) also says that the finite
  regions of the rest are the regions of T in it.
- tools/rssttest.py [SECONDS [SEED]] tests the definitions on random
  triangulations: sum of the charges 120, a good configuration near every
  vertex of positive charge, (3.3), (3.4), (3.6), and (3.1) by brute
  force on 18 small near-triangulations.  Test a new unproved
  statement when that is possible: a false one makes everything after it
  worthless.
- mk_thm adds to axioms (): after a full load length (axioms ()) must be 3.
- Pitfalls: {t | p} binds every variable that t and p share, also a
  graph G: write {t | x | p}; type_invention_error := true in these files
  turns that into an error.  T, o, inf, REST, I are constants.
  FORALL_PAIR_THM splits a quantified graph: GEN_TAC first.  computeLib
  takes about 50 us per step; one lemma instance per edge was 10 times
  faster, with all quotations outside the functions.  Check that a file
  loaded by asking for its last theorem in a fresh session: an old
  version of a theorem in the session looks the same.

## The topological versions

hol/rsst_map.ml (load this for everything): FOUR_COLOR_MAP (|- !M. plane_map M
==> map_colorable 4 M, Gonthier's statement) and FOUR_COLOR_PLANAR_GRAPH (a
finite graph drawn in the plane with arcs), both with only ARM_COMPUTATION.
The user wants the statements exactly as in the 4CT directory of Candle (a
formalization after Gonthier, in /usr/local/git/candle/4CT, no hypotheses;
originally from the HOL Light distribution, announced by John Harrison on
2026-10-20: credit that);
the definitions are copied literally from there, with credit.
- hol/plane_graph.ml: the 1300 lines needed of the 95000 of
  Autoformalization/planar_graph.ml (graphs, minors, planar_graph).
- hol/plane_map.ml: their map_defs, map_grid and map_main without planarity:
  the graph of a finite map is a minor of a grid (ADJACENCY_GRAPH_MINOR);
  compactness for infinite maps.
- hol/rsst_minor.ml (ours): a grid is PLANE, and minors of PLANE graphs are
  PLANE (PLANE_SUB, PLANE_RESTR, PLANE_CON).
- hol/rsst_map.ml (ours): the theorem for maps, and from it the one for
  graphs: cut each edge in the middle; the points nearer to the star of half
  edges of u than to the other stars are the region of u (NEARER).  So the
  hard direction of planar_graph.ml (a drawing gives Euler's formula, 42000
  lines) is not needed.
- It needs Multivariate up to paths.ml, 15 minutes of loading (40 minutes for
  everything; a fresh load passed on 2026-12-31).  That defines ITER, so the
  constant for loops of the decompiler is now RERUN.
- Pitfall: codes.ml leaves int before real in the overloading, and then
  Library/card.ml fails; plane_graph.ml restores the order.
- With use_file_raise_failure a load stops at the first error, but the
  session then forgets all that the interrupted loadt had defined: load in
  steps, and do not continue in such a session.
