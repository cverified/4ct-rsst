# Machine-code port: open questions

Terminology: `asm` is CakeML's own small, machine-independent assembly
language, the last stage of the CakeML compiler before machine code
(defined in compiler/encoders/asm/asmScript.sml).  Its instructions are
`Const r w` (constant into register), `Arith` (Add/Sub/And/Or/Xor,
shifts, ...), `Mem` (Load/Store of a word, or of 32/16/8 bits), `Jump`,
`JumpCmp` (compare and branch), `Call`, `JumpReg` and `Loc` (address of
a label).  For each target (arm8 = AArch64, x64, arm7, RISC-V, ...)
CakeML has an encoder that turns each instruction into one or a few
real instructions, with a proof that this is correct, and a
configuration (`arm8_config`, `x64_config`) that says which instructions
and immediates the target accepts (`asm_ok`).  The word size is a
parameter: arm8 and x64 use it at 64 bits, arm7 and ag32 at 32 bits.

My plan: the program is written in a subset of `asm`, such that
every instruction satisfies `asm_ok` for both `arm8_config` and
`x64_config`.  CakeML's encoders then map each instruction to one (or a
few) AArch64 and x86-64 instructions, so the same program, printed in two
syntaxes, runs on both.  The questions below are about the details; each
has my default, which I will follow unless you answer otherwise.

1. Is this instruction subset right?

   - `Const r w`
   - `Binop b r r ri` for b in Add, Sub, And, Or, Xor, in two-register
     form (x64 has `two_reg_arith`; a register move is `Or r1 r2 r2`,
     which CakeML allows as the exception).  Immediates only where both
     targets accept them: Add/Sub 0..4095, And/Or/Xor arm8 bitmask
     immediates below 2^31 (x64 takes 32-bit sign-extended ones).
   - `Shift Lsl/Lsr r r (Imm n)`.  Shift by a register is only allowed
     with the count in register 1 (RCX) on x64; I would avoid it (the
     C code has a few variable shifts, which can become table lookups).
   - `Mem Load/Store` (64-bit variant) or `Mem Load32/Store32` (32-bit
     variant) with `Addr r offset`, offset small enough for one arm8
     instruction.  `Addr` is register plus constant only, while gcc's
     code for the C port indexes with a scaled register
     (`ldr w9, [x2, w4, uxtw 2]`), so each array access `a[e]` costs
     an extra shift and add here.
   - `Jump`, `JumpCmp c r ri` for c in Equal, NotEqual, Lower, NotLower,
     Test, NotTest (only unsigned comparisons are needed).
   - `Loc r label` and `JumpReg r`, for calls and returns: CakeML has no
     `Call` on x64 (`link_reg = NONE`).

   Not used: Skip, Div, LongMul, LongDiv, AddCarry, AddOverflow,
   SubOverflow, Less/NotLess, Asr/Ror, Load8/16, Store8/16, FP, Call.
   All multiplications in the program are by constants (shifts and
   adds) and the only division is by 2.  Registers: 0-15 without 4 and
   5 (RSP and RBP on x64), so 14 registers (x0-x15 on AArch64).

   Answer:

How many instructions are this?  I'd like to see a list.

But it sounds good for a start.

2. What do the 32- and 64-bit variants mean here?  CakeML's arm8 and x64
   targets are both 64-bit, and there is no 32-bit x86 target (only
   ARMv7, MIPS, RISC-V, Ag32).  The 64-bit variant is clear: `asm` at
   word size 64, the array of 64-bit words (Load/Store), registers
   holding exactly the values of the C program compiled with `unsigned
   long`, and exactly CakeML's arm8/x64 encodings.  For 32 bits there
   are three options:

   (a) `asm` at word size 32 (CakeML's `asm` is parametric in the word
       size; arm7 and ag32 use it at 32), encoded on the 64-bit machines
       with the 32-bit forms of the instructions: W registers on AArch64
       (`add w0, w0, w1`), 32-bit operand size on x86-64 (`add eax,
       ecx`).  Both zero the upper 32 bits of the destination, so the
       registers always hold a 32-bit value, exactly as in the C
       program.  This is what gcc does for our 32-bit C port: in
       port/reduce.c compiled for AArch64, 1087 of the 1333 ALU
       instructions use W registers, and all 390 loads/stores of array
       elements are 32-bit (`ldr w9, [x2, w4, uxtw 2]`).  Addresses are
       then 32-bit values, so the array must lie below 4 GB (true for
       static data in a non-PIE executable).  Semantically this is
       CakeML's `asm`, but these encodings are not the ones CakeML's
       arm8/x64 encoders produce (apart from Load32/Store32).
   (b) `asm` at word size 64 for both variants, the 32-bit variant
       storing 32-bit words (Load32/Store32) and masking with `And r r
       0xFFFFFFFF` where the C program relies on 32-bit wraparound (the
       negated codes in `stillreal`, the bit that shifts out of a word
       of `real`, `~` in `checkcontract`).  Literally CakeML's
       encodings, but the 32-bit program differs from the C program at
       those places.
   (c) ARMv7 for 32 bits, without an x86 counterpart.

   With 64-bit array elements (the 64-bit variant) the memory doubles:
   for the C ports 4 MB against 8 MB for the straight port (same
   speed), and it would be about 50 MB against 25 MB for sweep.  Option
   (b) keeps 32-bit array elements with 64-bit registers.

   My default: (a).

   Answer:

Can you pack more bits in a word at 64 bits?  If so, why would the
memory double if you make that optimization?

3. Hand-written assembly, or compiled from the C subset?  The C ports
   are already in a tiny language (only `unsigned`, scalar locals, one
   array, if/while/for/break/continue/return, calls, recursion).  My
   default is a small compiler (Python) from that subset to the `asm`
   subset, with a fixed instruction pattern per construct, so that the
   machine code follows the C code function by function.  The compiler
   itself is not meant to be trusted; verification would be about the
   generated machine code.  Or would you rather have hand-written code,
   e.g. structured to make loop invariants easy to state?

   Answer:

Do compiled first.  The verification then might also be Dafny/Why3
style on the C level?  But if the performance is disappointing,
let's explore alternatives.

4. Locals and the stack.  There is no machine stack, so frames live in
   the big array, addressed by a frame register.  My default: the most
   used locals of each function in registers, the rest in the frame,
   with registers saved in the frame around calls.  Registers needed
   besides locals: array base, frame pointer, return address, one or
   two temporaries; that leaves about 9 for locals (some C functions
   have up to 17).  The simplest alternative to verify is all locals in
   the frame, which will be several times slower.

   Answer:

Faster is better, so the suggestion sounds good.

5. Calling convention: a call is `Loc link ret; Jump f; ret:`, a return
   is `JumpReg link`; arguments and result in fixed registers; the
   callee saves the return address in its frame if it calls further
   (only `augment` is recursive).  OK?

   Answer:

Yes.  It would be nice if the approach extended to programs
that have more intricate recursion.

6. Entry and exit.  The subset cannot make system calls, so each
   architecture gets a tiny trusted wrapper: `_start` puts the array
   address in the base register, sets the frame register and jumps to
   `main`; `main` ends by jumping to `halt` with the result in register
   0, and `halt` does the exit system call (`svc #0` / `syscall`).  The
   exit code is the result, as in the C ports.  OK?

   Answer:

OK

7. Unlike C, assembly can put the initialized part of the array in
   `.data` and the zero part in `.bss` directly after it (with a small
   linker script to guarantee they are contiguous), so the executable
   stays small (about 400 KB of data instead of 4-40 MB).  Default: do
   that.

   Answer:

Yes!

8. Which programs?  Default: first the straight port (32 and 64 bit),
   whose traces can be compared with the original line by line, then
   the sweep variant (also 32 and 64 bit).

   Answer:

OK

9. Output format.  Default: one source in my own textual form of `asm`
   (with labels), printed as GNU assembly for AArch64 and x86-64, plus
   a checker that every instruction is `asm_ok` for both configs
   (mirroring the CakeML definitions, including the offset ranges).
   Should I also emit the program as a HOL term (a list of CakeML `asm`
   instructions with resolved offsets), so that it can be fed to
   CakeML's `asm` semantics and encoder proofs later?

   Answer:

Ignore HOL for now.

10. Testing.  AArch64 runs natively here, x86-64 under `qemu-x86_64`
    (installed).  Assembling and linking x86-64 on this ARM machine needs
    `binutils-x86-64-linux-gnu`.  Could you install it (`sudo apt
    install binutils-x86-64-linux-gnu`)?  Checks as before: exit code 0,
    and the 12 mutated inputs, on both architectures.  For the trace
    comparison I would add, in test builds only, a debug hook (a jump
    into a wrapper routine that prints a register), outside the subset.

    Answer:

If the architecture is flexible enough to support x86, then ignore
x86, and just make it work with ARM.  But don't forget about this!
