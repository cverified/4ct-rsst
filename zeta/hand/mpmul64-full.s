// mpmul(z = x0, x = x2, y = x3), hand-written (full AArch64): z := x y
// for the fixed-point numbers of zeta64.c (L = a[2000] 64-bit limbs, F =
// a[2001] fraction limbs, two's complement); the same products as the C
// version.  Uses only registers that the compiled mpmul clobbers.
f_mpmul:
  ldr x17, [x9, #16000]         // l
  ldr x22, [x9, #16008]         // f
  lsl x0, x0, #3
  add x0, x0, x9                // z, x, y as byte addresses
  lsl x2, x2, #3
  add x2, x2, x9
  lsl x3, x3, #3
  add x3, x3, x9
  lsl x21, x17, #3              // 8 l
  movz x4, #0                   // the sign of the product
  movz x19, #32000
  add x19, x19, x9              // the product a[4000 ..]
  add x5, x2, x21
  ldur x5, [x5, #-8]
  tbz x5, #63, 3f               // x >= 0
  mov x11, x2
  movz x12, #40000
  add x12, x12, x9              // |x| in a[5000 ..]
  add x13, x12, x21
  movz x6, #1                   // negate: carry 1
2:
  ldr x5, [x11], #8
  mvn x5, x5
  adds x5, x5, x6
  cset x6, cs
  str x5, [x12], #8
  cmp x12, x13
  b.lo 2b
  movz x2, #40000
  add x2, x2, x9
  eor x4, x4, #1
3:
  add x5, x3, x21
  ldur x5, [x5, #-8]
  tbz x5, #63, 5f               // y >= 0
  mov x11, x3
  movz x12, #40320
  add x12, x12, x9              // |y| in a[5040 ..]
  add x13, x12, x21
  movz x6, #1                   // negate: carry 1
4:
  ldr x5, [x11], #8
  mvn x5, x5
  adds x5, x5, x6
  cset x6, cs
  str x5, [x12], #8
  cmp x12, x13
  b.lo 4b
  movz x3, #40320
  add x3, x3, x9
  eor x4, x4, #1
5:
  mov x11, x19
  add x13, x19, x21
  add x13, x13, x21
6:
  str xzr, [x11], #8            // clear 2 l product limbs
  cmp x11, x13
  b.lo 6b
  add x23, x3, x21              // the end of y
  movz x15, #0                  // i
7:
  cmp x15, x17
  b.hs 11f
  ldr x24, [x2, x15, lsl #3]    // x_i
  cbz x24, 10f
  movz x25, #0                  // j0 = f - 1 - i if positive
  add x5, x15, #1
  cmp x5, x22
  b.hs 8f
  sub x25, x22, x5
8:
  add x11, x19, x15, lsl #3     // the product limb i
  add x12, x3, x25, lsl #3      // y_j0
  add x11, x11, x25, lsl #3     // the product limb i + j0
  movz x14, #0                  // carry
9:
  ldr x6, [x12], #8             // y_j
  ldr x13, [x11]                // the product limb i + j
  mul x5, x24, x6
  umulh x6, x24, x6
  adds x13, x13, x5
  adc x6, x6, xzr
  adds x13, x13, x14
  adc x14, x6, xzr
  str x13, [x11], #8
  cmp x12, x23
  b.lo 9b
  str x14, [x11]
10:
  add x15, x15, #1
  b 7b
11:
  add x11, x19, x22, lsl #3     // the product limbs f .. f + l - 1
  mov x12, x0
  add x13, x0, x21
  cbnz x4, 13f
12:
  ldr x5, [x11], #8             // into z
  str x5, [x12], #8
  cmp x12, x13
  b.lo 12b
  b 15f
13:
  movz x6, #1                   // negate: carry 1
14:
  ldr x5, [x11], #8
  mvn x5, x5
  adds x5, x5, x6
  cset x6, cs
  str x5, [x12], #8
  cmp x12, x13
  b.lo 14b
15:
  movz x0, #0
  br x30
