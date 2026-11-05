// Wrapper for zeta.c compiled by tools/cc.py (AArch64 Linux).
// _start: x9 = address of the array a, x10 = its end (the stack grows
// down from there), then the generated code.
// halt: store the result x0 in a[3], write a[0] .. a[9 + m] (m = a[1])
// to stdout as raw 64-bit words, exit with the result.

  .text
  .global _start
_start:
  ldr x9, =a
  ldr x10, =a_end
  b main_entry

  .global halt
halt:
  mov x19, x0
  str x0, [x9, #24]
  ldr x2, [x9, #8]
  add x2, x2, #10
  lsl x2, x2, #3
  mov x1, x9
1:
  mov x0, #1
  mov x8, #64
  svc #0
  cmp x0, #0
  b.le 2f
  add x1, x1, x0
  sub x2, x2, x0
  cbnz x2, 1b
2:
  mov x0, x19
  mov x8, #93
  svc #0
