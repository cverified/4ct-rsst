// The greatest common divisor of 1071 and 462 by Euclid's algorithm, as
// a subroutine.

  .text
  .global main
main:
  mov x1, #1071
  mov x2, #462
  adr x30, back           // x30 := the address of back
  b gcd                   // call gcd, which returns to back
back:
  b halt                  // x0 = gcd(1071, 462)

// gcd: x0 := the greatest common divisor of x1 and x2, then jump to the
// address in x30.  Changes x1, x2 and x3.
gcd:
  cmp x2, #0
  b.eq gcd_done           // gcd(x1, 0) = x1
  udiv x3, x1, x2         // x3 := x1 / x2, rounded down
  mul x3, x3, x2
  sub x3, x1, x3          // x3 := x1 mod x2
  mov x1, x2
  mov x2, x3
  b gcd
gcd_done:
  mov x0, x1
  br x30                  // return
