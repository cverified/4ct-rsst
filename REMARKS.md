# Open questions

Redesign of the semantics of ARM_COMPUTE to be as close as possible to
CakeML's, as you asked.  CakeML has two relevant levels: asmSem/
targetSem (pc a byte address, jumps by byte offsets, byte memory, and
each step requires the encoding `c.encode i` of the instruction to be
in memory, so the encoder is part of the semantics), and labSem (the
semantics of labLang, the level of our programs: pc an instruction
index skipping labels, jumps to labels `Lab n1 n2` in sections, values
`Word w | Loc n1 n2` where code pointers are symbolic and arithmetic on
them is an error, word-addressed memory with a `mem_domain`, explicit
`Halt`, `evaluate` with a clock giving `TimeOut`, `Error` or
`Halt ...`, instructions in CakeML's three-register `asm` form, move =
`Or r1 r2 (Reg r2)`).

1. Which level?  (a) labSem, cut down to our subset (no FFI, code
   buffer, Install, floating point; the state only regs, mem,
   mem_domain, pc, code, clock).  The definitions would transliterate
   CakeML's, programs are labLang (sections, labels), and since code
   pointers are symbolic, the native code can use real addresses (adr/br
   as in cc.py: no jump table, the 10% goes away).  The Candle proof
   would rest on CakeML's lab_to_target correctness.  I recommend (a).
   (b) asmSem/targetSem with byte addresses: the AArch64 encoder (bytes
   of each instruction) becomes part of the specification.

Answer:

2. Words.  (a) HOL Light's `:64 word` (Library/words.ml, as in
   s2n-bignum), closest to CakeML's `'a word` (or `:N word` with the
   width a parameter); the activation then needs the facts about
   word_add, word_and, ... that the manual proof uses.  (b) Keep nums
   below 2^64 with our own WADD, BITS, ... (simpler specification,
   further from CakeML).  I lean to (a).

Answer:

3. Final registers in the result.  With symbolic code pointers a
   register may hold a `Loc` at the end (cc.py's link register does),
   and the native value (an address) does not say which.  (a) Report
   only memory (registers stay in the theorem only through the initial
   state); (b) report registers too, but the safety theorem must then
   also say that the reported registers hold words at Halt (a
   postcondition of the partial triple); (c) report each register as
   `Word v` or "some Loc".  I'd take (a), or (b) if you want registers.

Answer:
