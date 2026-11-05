// The larger of -5 and 3 as signed numbers.  The subset only compares
// unsigned numbers (lo, hs), but flipping the top bit turns the signed
// order into the unsigned order.

  .text
  .global main
main:
  mov x1, #5
  sub x1, xzr, x1         // x1 := 0 - 5, that is 2^64 - 5, or -5
  mov x2, #3
  eor x3, x1, #0x8000000000000000     // flip the top bits
  eor x4, x2, #0x8000000000000000
  mov x0, x1
  cmp x3, x4
  b.hs done               // if x1 >= x2 as signed numbers, x0 = x1
  mov x0, x2              // otherwise x0 = x2
done:
  b halt
