// The environment of the sample programs.  It is not in the subset (it
// uses system calls, division and byte stores); the programs are.
//
// _start: x0 := the address of the program's data (its label mem, or 0
//   if it has none), then jump to the program's label main.
// halt:   print x0 as an unsigned decimal number, exit with status 0.

  .text
  .global _start
_start:
  ldr x0, =mem
  b main

  .global halt
halt:
  ldr x1, =buf_end        // the digits are written backwards into buf
  mov x2, #10
  sub x1, x1, #1
  strb w2, [x1]           // the newline
1:
  udiv x3, x0, x2         // x3 := x0 / 10
  msub x4, x3, x2, x0     // x4 := x0 - 10 * x3, the last digit
  add x4, x4, #'0'
  sub x1, x1, #1
  strb w4, [x1]
  mov x0, x3
  cbnz x0, 1b
  ldr x2, =buf_end
  sub x2, x2, x1          // the number of characters
  mov x0, #1              // write(1, x1, x2)
  mov x8, #64
  svc #0
  mov x0, #0              // exit(0)
  mov x8, #93
  svc #0

  .weak mem

  .bss
buf:
  .zero 32
buf_end:
