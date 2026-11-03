// Trusted wrapper for the generated code (AArch64 Linux).
// _start: x9 = address of the array, x10 = end of the array (the
// stack grows down from there), then the generated code.
// halt: exit with the result in x0.  (Stack overflow is handled by the
// generated code: it sets the flag a[size], the word below the stack,
// and halts with 98.)
// __trace (test builds only): print "NAME value\n" for kind x6 and
// value x5, preserving all registers, return via x16.

  .text
  .global _start
_start:
  ldr x9, =a
  ldr x10, =a_end
  b main_entry

  .global halt
halt:
  mov x8, #93
  svc #0

  .global __trace
__trace:
  sub sp, sp, #256
  stp x0, x1, [sp]
  stp x2, x3, [sp, #16]
  stp x4, x5, [sp, #32]
  stp x6, x7, [sp, #48]
  str x8, [sp, #64]
  add x1, sp, #255
  mov x2, #10
  strb w2, [x1]
  mov x3, x5
1:
  udiv x4, x3, x2
  msub x7, x4, x2, x3
  add x7, x7, #48
  sub x1, x1, #1
  strb w7, [x1]
  mov x3, x4
  cbnz x3, 1b
  sub x6, x6, #1
  adr x2, tlens
  ldrb w3, [x2, x6]
  adr x2, tnames
  add x2, x2, x6, lsl #3
2:
  sub x3, x3, #1
  ldrb w7, [x2, x3]
  sub x1, x1, #1
  strb w7, [x1]
  cbnz x3, 2b
  add x2, sp, #256
  sub x2, x2, x1
  mov x0, #1
  mov x8, #64
  svc #0
  ldp x0, x1, [sp]
  ldp x2, x3, [sp, #16]
  ldp x4, x5, [sp, #32]
  ldp x6, x7, [sp, #48]
  ldr x8, [sp, #64]
  add sp, sp, #256
  br x16

tnames:
  .ascii "EXTENT  NLIVE   HASH    "
tlens:
  .byte 7, 6, 5
  .balign 4
