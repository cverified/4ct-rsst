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
- Instruction subset (a restricted labLang), "sounds good
  for a start":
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
- The PDFs and unavoidable.conf are in git (they won't
  change).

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
- The discharging program (arXiv:1401.6485) runs in 1.5 s
  total against 54 s for reduce.c, so it is not of interest.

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

- Ignore the subdirectory 4ct-cake/ (a different experiment of the
  user): it is in .gitignore, do not look at it or touch it.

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

  All return 0.  The machine-code packed sweep (47.5 s) is
  faster than the original reduce.c (54.2 s): the user calls
  this a success.  The machine-code variants and the 64-bit
  packed/sweep C variants have not yet been through `make
  check` (the last run was killed for lack of memory).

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
Two files (the user's design): hol/arm_rule.ml is the rule
and the activation check, loaded early, right after parser.ml
(in Candle it would be part of the kernel); hol/arm_machine.ml
implements what the activation wants to see, loaded much
later.  arm_rule.ml uses only fusion.ml and the syntax
functions up to parser.ml (not even bool.ml) and parses only
when activating or running.  It is a module (Arm_rule, with
a signature) so the activation state cannot be set from
outside.  It fixes the meaning: arm_types (bool fun num prod
list option marg mcmp minstr with arities), arm_constants
(names and types: the logical constants = T F ~ /\ \/ ==> ! ?,
COND, the num and list constants, the constructors and the
machine constants ARG WADD WSUB HALF BITS SHL SHR CMP VALID
INIT READ EXEC STEP RUN), and the 74 statements of arm_spec:
arm_spec_logic (bool.ml's eight definitions and the two COND
clauses; COND comes from class.ml with select), arm_spec_num
(22, phrased with _0) and arm_spec_defs (42 equations).
arm_activate checks types, constants (up to renaming of type
variables), that the statements are closed, and the theorems
(no hypotheses, aconv, in order).  ARM_COMPUTATION is defined
with the primitives as (\p. p) = (\p. (\x. x) = (\x. x)),
i.e. F unfolded (arm_machine.ml proves ARM_COMPUTATION <=> F);
the result A, ARM_COMPUTATION |- tm is derived with ASSUME,
EQ_MP, MK_COMB, BETA, TRANS, INST only.  arm_machine.ml:
define_type for marg/mcmp/minstr, `define` on arm_spec_defs,
the other statements from bool.ml's definitions or by
tactics, then arm_activate; it loads arm_rule.ml itself if
the rule is not there yet (normal HOL Light).
tools/holarm.sh starts a HOL Light with arm_rule.ml inserted
after parser.ml (modified copies of hol.ml and hol_lib.ml in
build/hol/, the installation is untouched), reading phrases
from stdin in hol/.  arm_rule.ml loads unix.cma (not loaded
that early otherwise).  Words are nums < 2^64 (the rule
rejects larger constants); faults: access outside the
aligned words of [base, base + 8 * size), shift count >= 64,
pc > LENGTH P.  Recursive calls must not occur in both
branches of an `if` (rewriting then blows up).

Redesign decided with the user (after the prototype below):
- The rule is about ARM machine code directly: its semantics
  is (a fragment of) an AArch64 ISA model, as close as
  possible to the ones CakeML is verified against (HOL4's
  L3 arm8 model used by compiler/encoders/arm8, or the
  ASL-derived arm8_asl), not labLang or our own instruction
  type.  The x86 portability of the subset is "for morals".
- Words are HOL Light's `:64 word` (Library/words.ml); the
  activation set is extended with the facts needed.
- Relational style (possibly non-deterministic semantics):
  the result says there exists an initial state with given
  properties (memory part, registers) that reaches a halted
  state with given properties; which final registers are
  reported is a parameter, like the part of memory.
- The ISA model to transliterate (cut down to the subset) is
  HOL4's L3 arm8 model (/usr/local/git/HOL, examples/
  l3-machine-code/arm8/model/arm8Script.sml, step/
  arm8_stepScript.sml; checkout 2025-10, the model itself only
  changed syntactically since 2024; the user offered to pull
  a newer HOL4 if needed).
- Halted: pc = the address just after the code ("jump to the
  end"; compositional).
- The addresses of code and data are numbers in the theorem
  (chosen by the rule).
- Proposed by the user after the first attempt got
  complicated: two layers, a simple semantics for the rule
  (nums, our instruction words only) and a faithful HOL Light
  version of the HOL4 L3 semantics related to it by a proved
  theorem.  The L3 arm8 model builds in 16 s from a copy in
  the scratchpad (common/Import only, no INCLUDES); hol
  < dump.sml prints its definitions; HOL4 can evaluate it, so
  it can serve as an oracle for testing the transliteration.
- Decided: in the simple layer the code is separate (a list of
  32-bit instruction words, instruction k at address c + 4k;
  any other pc is a fault) and data memory is 64-bit words
  with aligned 8-byte accesses only; first the simple layer
  with the rule, cc.py, example, tests and the 4CT run, then
  the faithful arm8 layer and the relation.
- Consequences: the rule needs no assembler (it runs the
  code bytes; the assembler, cc.py + as, is untrusted), the
  state has X0-X30, pc, flags, byte memory with an allowed
  domain, the spec has a decoder for the instruction words
  of the subset, the safety theorem says every reachable
  state is halted or has a successor.

Interface of the rule (decided with the user, prototype):

    A |- !n. ~(RUN P base size n s = NONE)
    ------------------------------------------ ARM_COMPUTE lo len
    A, ARM_COMPUTATION |- ?n r m.
      RUN P base size n s = SOME (LENGTH P,r,m) /\
      READ r 0 1 k = [v0; ...] /\ READ m lo 8 len = [w1; ...]

with s = SOME (0,INIT 0 1 regs,INIT base 8 data), k = LENGTH
regs: a program, initial registers and memory data, the size
of memory, the part of memory asked for; the result gives
all initial registers' final values and that part, no
return value.  Decisions of the user:
- memory starts at a base address that is an argument and
  appears in the theorem (addresses natively and in the
  semantics are the same, no extra add per access);
- the rule takes the safety theorem (formal sandboxing, no
  run-time checks); a fault-checking variant is not wanted.

The rule's implementation (prototype).  It reads P, regs, data,
base, size from the safety theorem, writes AArch64 assembly
(register i = xi, memory at base, code after it, Loc gives
the index, JumpReg goes through a table of branches,
unencodable immediates via a scratch register: one that P
does not mention, else one saved on the native stack), runs
as + ld and the binary (Sys.command), which writes the
registers and the requested words to stdout, and builds the
theorem from ARM_COMPUTATION (no kernel change).  It
rejects words >= 2^64, registers > 30, more than 31 initial
registers, data longer than memory, a base
not a multiple of 4096 or below 65536, memory beyond 2^40,
an unaligned or outside requested part.  arm_times (): wall
times of the last run (write files, as + ld, run).
hol/example.ml: a 6-instruction program with initial
registers; the theorem the rule gives is proved by rewriting
with the spec, HALF n = n DIV 2 (proved, so that addresses
near 65536 can be evaluated) and NUM_REDUCE_CONV (0.2 s);
its safety needs induction; ARM_COMPUTE on that safety
theorem gives the same conclusion (EXAMPLE_AGREES).
hol/test.ml: every instruction and immediate/offset path
(74 steps), rule (with assumed safety) against step-by-step
evaluation in the logic, with and without a free scratch
register (test_ok).  example, test and reduce (sweeppacked:
r0 = 0, flag 0) all pass both with the rule loaded after
parser.ml (tools/holarm.sh) and loaded late (repl session).
hol/reduce.ml: cc_compute on the output of cc.py --hol
(make builds build/m/NAME.hol: memory size, flag index,
instructions with labels resolved, data), safety theorem
assumed, x9 = base, x10 = end of the array.  Results (base
4194304): sweeppacked r0 = 0, flag 0.  Back to back on a
quiet machine: standalone binary 44.6 and 45.5 s wall, the
rule's native run 50.0 s in between (about 10% slower: the
rule's code differs, mainly JumpReg through a branch table,
since Loc values are indices; the earlier 47.4 against 46.8 s
were measured at different times); writing files 0.06 s,
as + ld 0.03 s, the rest of the rule 0.3 s, loading the .hol file
(parsing 2934 instructions, 93k data words) 2.1 s; straight
r0 = 0, flag 0, native 71.9 s.  Without a free scratch
register (push/pop on every JumpReg) the sweep took 53.2 s.
Whenever the activation set (signature or statements in
arm_rule.ml) changes, run `make doc` (the user asked for this).
`make doc` writes doc/armspec.pdf (tools/armspec.py: the
signature and the 74 theorems in HOL Light input syntax,
generated from the lists in arm_rule.ml, so it shows exactly
what is checked; the .tex and .pdf are not in git).
HOL Light sessions: ~/claude/hol-light/bin repl-* scripts
(repl-new-template 4ct in hol/); the sessions cannot see
/tmp files.  `o` is a keyword in HOL Light's OCaml, and
num_of_int is shadowed (use Num.num_of_int).
Vetting of the machine code waits until the machine is
quieter.
