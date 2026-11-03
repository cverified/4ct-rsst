# Open questions

1. What do the 32- and 64-bit variants of the machine code mean?
   CakeML's arm8 and x64 targets are both 64-bit, and there is no
   32-bit x86 target.  Options:

   (a) `asm` at word size 32, encoded on the 64-bit machines with the
       32-bit forms of the instructions (W registers on AArch64, 32-bit
       operand size on x86-64), which zero the upper half: registers
       hold 32-bit values exactly as in the C program, which is also
       what gcc generates for the 32-bit C port.  Needs the array below
       4 GB (true with our linker script).  Not literally CakeML's
       arm8/x64 encodings (except Load32/Store32).
   (b) `asm` at word size 64 for both, the 32-bit variant storing 32-bit
       words (Load32/Store32) and masking where the C program relies on
       32-bit wraparound.
   (c) ARMv7 for 32 bits (no x86 counterpart).

   About your question whether more bits can be packed in a word at 64
   bits: yes, almost all values in the program are small (`live`
   entries use 4 bits, the counts of the sweep variant 31 bits, list
   records hold values below 2^23), so a 64-bit variant can pack two or
   more of them per word, and then its memory need not double (or can
   even shrink).  The price is extra shifts and masks: packing `live`
   in nibbles made the C list variant slower (40.1 s against 38.5 s).
   The straight port has one value per word, so there it doubles.

   I am following (a), with one value per word in both variants for
   the straight port.

   Answer:
