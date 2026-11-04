# Open questions

Proposed interface of the rule, following your description:

    ARM_COMPUTE P regs data size lo len

- `P`: the program (`minstr list`)
- `regs`: initial values of the registers (a list)
- `data`: initial contents of the start of memory (a list of words);
  the rest of memory is 0
- `size`: the size of memory, in words
- `lo`, `len`: the part of memory to report (`len` words from word `lo`)

result:

    ARM_COMPUTATION |- ?n m.
      RUN P size n (initial state from regs and data) =
      SOME (LENGTH P, final registers, m) /\
      READ m lo len = [w1; ...; wk]

(`READ` would be a new constant giving `len` words of memory as a list.)

1. Where does memory start?  (a) At address 0 in the semantics.
   Linux doesn't allow memory at address 0, so natively every load and
   store gets one extra add (the base address), maybe 5% slower.
   (b) At a base address that is an argument of the rule and appears
   in the theorem, as I have it now.  Then addresses in registers and
   memory are the same natively and in the semantics, with no
   overhead.  I recommend (b), but it puts a fixed, arbitrary number
   in the theorems.

Answer:

Yes, (b)

2. Your description has no safety theorem as input.  Without one the
   rule is not sound unless the native code checks everything that is
   a fault in the semantics: every load and store (2 extra
   instructions), every `JumpReg` and every shift by a register.
   (a) The rule takes `|- !n. ~(RUN ... = NONE)` (proved via the
   partial triple): formal sandboxing, no checks, fastest.
   (b) No theorem; the rule adds the checks, and a fault gives no
   theorem.  Then the rule also works for programs whose safety has
   not been proved.
   (c) Both, as two rules.

Answer:

You are right, there need to be a safety theorem.  Yes, (a)
