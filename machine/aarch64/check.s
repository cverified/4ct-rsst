// check(e) of port/src/verified.c by hand (tools/cc.py --asm): 1 if the
// entries of the table a[1048576 + b] are nonzero for all codes b of the
// record e, and otherwise 0; proved correct in hol/check.ml
f_check:
  lsl x0, x0, #3
  add x0, x0, x9
  movz x5, #128, lsl #16
  add x5, x5, x9
  ldr x2, [x0, #8]
  ldr x3, [x5, x2, lsl #3]
  cmp x3, #0
  b.eq 4f
  ldr x6, [x0]
  and x6, x6, #15
  lsl x6, x6, #3
  add x6, x6, x0
  movz x7, #33568
  movk x7, #12, lsl #16
  add x7, x7, x9
  str x2, [x7]
  movz x8, #1
  add x0, x0, #16
  b 3f
1:
  ldr x4, [x0]
  mov x11, x7
  lsl x12, x8, #3
  add x12, x12, x7
2:
  ldr x2, [x11]
  sub x2, x2, x4
  ldr x3, [x5, x2, lsl #3]
  cmp x3, #0
  b.eq 4f
  str x2, [x11, x8, lsl #3]
  add x11, x11, #8
  cmp x11, x12
  b.ne 2b
  lsl x8, x8, #1
  add x0, x0, #8
3:
  cmp x6, x0
  b.hs 1b
  movz x0, #1
  br x30
4:
  movz x0, #0
  br x30
