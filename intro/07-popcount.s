// The number of 1 bits in a 64-bit word, without a loop over the bits:
// first count in each pair of bits, then in each group of 4, of 8, ...

  .text
  .global main
main:
  movz x0, #0xcdef
  movk x0, #0x89ab, lsl #16
  movk x0, #0x4567, lsl #32
  movk x0, #0x0123, lsl #48           // x0 := 0x0123456789abcdef
  lsr x1, x0, #1
  and x1, x1, #0x5555555555555555
  sub x0, x0, x1                      // 32 counts of 2 bits
  and x1, x0, #0x3333333333333333
  lsr x0, x0, #2
  and x0, x0, #0x3333333333333333
  add x0, x0, x1                      // 16 counts of 4 bits
  lsr x1, x0, #4
  add x0, x0, x1
  and x0, x0, #0x0f0f0f0f0f0f0f0f     // 8 counts of 8 bits
  lsr x1, x0, #8
  add x0, x0, x1                      // add the counts:
  lsr x1, x0, #16                     // the total ends up in
  add x0, x0, x1                      // the lowest byte
  lsr x1, x0, #32
  add x0, x0, x1
  and x0, x0, #0xff
  b halt
