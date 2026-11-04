# Open questions

Your answers (ARM machine code directly, `:64 word`, relational style
with the reported registers as a parameter) are now in CLAUDE.md.  A
proposal for the new interface, and what I need to know for it:

    A |- !s s'. INITIAL code c regs data b size s /\ STEPS s s'
                ==> HALTED c code s' \/ ?s''. STEP s' s''
    ------------------------------------------------ ARM_COMPUTE outs
    A, ARM_COMPUTATION |- ?s s'.
      INITIAL code c regs data b size s /\ STEPS s s' /\
      HALTED c code s' /\
      s'.X i1 = w1 /\ ... /\ READ s'.mem lo len = [v1; ...]

- `code`: the machine code, a list of 32-bit instruction words, at
  address `c` (pc = c initially)
- `regs`: the initial values of some registers (the others are
  unconstrained, so they are not mentioned)
- `data`: the initial contents of memory at address `b`, `size` bytes
  of memory there are allowed (the rest of it unconstrained); code and
  data are the only allowed memory
- `STEP` the step relation of the ISA fragment (a stuck state is a
  fault), `STEPS` its reflexive transitive closure
- `outs`: which registers and which part of memory to report

1. Which ISA model to transliterate?  (a) HOL4's L3 arm8 model, what
   CakeML's compiler/encoders/arm8 is verified against.  (b) The
   ASL-derived arm8 (CakeML's arm8_asl, generated from ARM's official
   specification).  (c) s2n-bignum's AArch64 model, which is already in
   HOL Light, but is not CakeML's.  Neither HOL4 nor s2n-bignum is on
   this machine; for (a) or (b) I would clone the HOL4 (and for (b)
   the ASL model) sources to read them.  I suggest (a), cut down to the
   instructions of our subset: movz/movk, orr (mov), add/sub, and/orr/
   eor (immediate and register), lsl/lsr (ubfm and lslv/lsrv),
   ldr/str/ldur/stur (64 bit), b, b.cond, cmp/tst (subs/ands to xzr),
   adr, br.

Answer:

2. When is a state halted?  (a) pc = the address just after the code
   (as now: "jump to the end").  (b) pc = the initial value of X30, so
   the code is a function that returns with `ret` (s2n-bignum's
   convention).  I suggest (a).

Answer:

3. The addresses `c` and `b`: (a) numbers in the theorem (the rule
   chooses them, as now with base); (b) existentially quantified, so
   the theorem does not depend on where the native run put the code
   and the data (but then registers pointing into the data can only be
   described relative to `b`, which needs regs given as expressions in
   `b`).  I suggest (a).

Answer:
