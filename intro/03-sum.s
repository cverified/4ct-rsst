// The sum 1 + 2 + ... + 100.

  .text
  .global main
main:
  mov x0, #0              // x0: the sum so far
  mov x1, #1              // x1: the next number to add
loop:
  add x0, x0, x1          // x0 := x0 + x1
  add x1, x1, #1          // x1 := x1 + 1
  cmp x1, #101            // compare x1 with 101, set the flags
  b.lo loop               // if x1 < 101, go to loop
  b halt
