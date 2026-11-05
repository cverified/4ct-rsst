// Correct AArch64, but not in the subset: insubset.py rejects it.

  .text
  .global main
main:
  mov x0, #-1             // movn
  umulh x0, x0, x0        // no high half of a product
  add x1, sp, #16         // no stack pointer
  ldrb w2, [x1]           // no byte loads, no 32-bit registers
  bl main                 // no bl
  ret                     // no ret
  b.gt main               // only eq, ne, hs (cs), lo (cc)
  b halt
