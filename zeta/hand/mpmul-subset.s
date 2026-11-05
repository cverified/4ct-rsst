// mpmul(z = x0, x = x2, y = x3), hand-written (the subset): z := x y
// for the fixed-point numbers of zeta.c (L = a[2000] 32-bit limbs, F =
// a[2001] fraction limbs, two's complement); the same products as the C
// version.  Uses only registers that the compiled mpmul clobbers.
f_mpmul:
  ldr x17, [x9, #16000]         // l
  ldr x1, [x9, #16008]          // f
  lsl x0, x0, #3
  add x0, x0, x9                // z, x, y as byte addresses
  lsl x2, x2, #3
  add x2, x2, x9
  lsl x3, x3, #3
  add x3, x3, x9
  lsl x8, x17, #3               // 8 l
  movz x4, #0                   // the sign of the product
  movz x19, #32000
  add x19, x19, x9              // the product a[4000 ..]
  add x5, x2, x8
  ldur x5, [x5, #-8]
  tst x5, #0x80000000
  b.eq 3f                       // x >= 0
  mov x11, x2
  movz x12, #40000
  add x12, x12, x9              // |x| in a[5000 ..]
  add x13, x12, x8
  movz x6, #1                   // negate: carry 1
2:
  ldr x5, [x11]
  eor x5, x5, #0xffffffff
  add x5, x5, x6
  and x7, x5, #0xffffffff
  str x7, [x12]
  lsr x6, x5, #32
  add x11, x11, #8
  add x12, x12, #8
  cmp x12, x13
  b.lo 2b
  movz x2, #40000
  add x2, x2, x9
  eor x4, x4, #1
3:
  add x5, x3, x8
  ldur x5, [x5, #-8]
  tst x5, #0x80000000
  b.eq 5f                       // y >= 0
  mov x11, x3
  movz x12, #40320
  add x12, x12, x9              // |y| in a[5040 ..]
  add x13, x12, x8
  movz x6, #1                   // negate: carry 1
4:
  ldr x5, [x11]
  eor x5, x5, #0xffffffff
  add x5, x5, x6
  and x7, x5, #0xffffffff
  str x7, [x12]
  lsr x6, x5, #32
  add x11, x11, #8
  add x12, x12, #8
  cmp x12, x13
  b.lo 4b
  movz x3, #40320
  add x3, x3, x9
  eor x4, x4, #1
5:
  mov x11, x19
  add x13, x19, x8
  add x13, x13, x8
6:
  str xzr, [x11]                // clear 2 l product limbs
  add x11, x11, #8
  cmp x11, x13
  b.lo 6b
  add x20, x3, x8               // the end of y
  movz x15, #0                  // i
7:
  cmp x15, x17
  b.hs 11f
  lsl x5, x15, #3
  add x5, x5, x2
  ldr x5, [x5]                  // x_i
  cmp x5, #0
  b.eq 10f
  movz x7, #0                   // j0 = f - 1 - i if positive
  add x6, x15, #1
  cmp x6, x1
  b.hs 8f
  sub x7, x1, x6
8:
  lsl x7, x7, #3
  lsl x6, x15, #3
  add x11, x19, x6
  add x11, x11, x7              // the product limb i + j0
  add x12, x3, x7               // y_j0
  mov x7, x5                    // x_i
  movz x14, #0
9:
  ldr x13, [x11]                // the product limb
  ldr x6, [x12]                 // y_j
  mul x5, x7, x6
  add x13, x13, x5
  add x13, x13, x14             // + carry
  and x6, x13, #0xffffffff
  str x6, [x11]
  lsr x14, x13, #32             // carry
  add x11, x11, #8
  add x12, x12, #8
  cmp x12, x20
  b.lo 9b
  str x14, [x11]
10:
  add x15, x15, #1
  b 7b
11:
  lsl x5, x1, #3
  add x11, x19, x5              // the product limbs f .. f + l - 1
  mov x12, x0
  add x13, x0, x8
  cmp x4, #0
  b.ne 13f
12:
  ldr x5, [x11]                 // into z
  str x5, [x12]
  add x11, x11, #8
  add x12, x12, #8
  cmp x12, x13
  b.lo 12b
  b 15f
13:
  movz x6, #1                   // negate: carry 1
14:
  ldr x5, [x11]
  eor x5, x5, #0xffffffff
  add x5, x5, x6
  and x7, x5, #0xffffffff
  str x7, [x12]
  lsr x6, x5, #32
  add x11, x11, #8
  add x12, x12, #8
  cmp x12, x13
  b.lo 14b
15:
  movz x0, #0
  br x30
