// Multiplication by shifting and adding, as a subroutine (the subset
// has no multiplication instruction).

  .text
  .global main
main:
  mov x1, #1234
  mov x2, #5678
  adr x30, back           // x30 := the address of back
  b mul                   // call mul, which returns to back
back:
  b halt                  // x0 = 1234 * 5678

// mul: x0 := x1 * x2 (modulo 2^64), then jump to the address in x30.
// Changes x1 and x2.
mul:
  mov x0, #0
mul_loop:
  cmp x2, #0
  b.eq mul_done           // no 1 bits left in x2
  tst x2, #1              // test the lowest bit of x2
  b.eq mul_skip           // if it is 0, do not add
  add x0, x0, x1
mul_skip:
  lsl x1, x1, #1          // x1 := 2 * x1
  lsr x2, x2, #1          // x2 := x2 / 2
  b mul_loop
mul_done:
  br x30                  // return
