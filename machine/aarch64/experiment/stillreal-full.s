f_stillreal:
  mov x19, #2147483648
  add x1, x9, #819200
  movz x8, #0x6a00
  movk x8, #0x18, lsl 16
  add x8, x9, x8
  add x11, x1, #1600
  add x12, x1, #2400
  cmp x0, x19
  b.lo .B0
  neg x6, x0
  ldr x5, [x8, x6, lsl #3]
  cbz x5, .Bret0
  str x6, [x11], #8
  b .B1
.B0:
  ldr x5, [x8, x0, lsl #3]
  cbz x5, .Bret0
  str x0, [x12], #8
.B1:
  str x0, [x1, #800]
  add x13, x1, #808
  add x14, x1, #16
  add x0, x1, x2, lsl #3
  b .Bitest
.Bilp:
  ldr x17, [x14], #8
  add x7, x1, #800
  mov x15, x13
.Bjlp:
  ldr x4, [x7], #8
  sub x4, x4, x17
  cmp x4, x19
  b.hs .Bneg
  ldr x5, [x8, x4, lsl #3]
  cbz x5, .Bret0
  str x4, [x12], #8
.Bnext:
  str x4, [x13], #8
  cmp x7, x15
  b.lo .Bjlp
.Bitest:
  cmp x0, x14
  b.hs .Bilp
  add x4, x1, #1600
  add x7, x1, #2400
  cbz x3, .Boff
  mov x15, #8
  mov x17, #4
  b .Bt1t
.Boff:
  mov x15, #2
  mov x17, #2
  b .Bt1t
.Bt1:
  ldr x5, [x4], #8
  ldr x6, [x8, x5, lsl #3]
  orr x6, x6, x15
  str x6, [x8, x5, lsl #3]
.Bt1t:
  cmp x4, x11
  b.lo .Bt1
  b .Bt2t
.Bt2:
  ldr x5, [x7], #8
  ldr x6, [x8, x5, lsl #3]
  orr x6, x6, x17
  str x6, [x8, x5, lsl #3]
.Bt2t:
  cmp x7, x12
  b.lo .Bt2
  mov x0, #1
  br x30
.Bneg:
  neg x6, x4
  ldr x5, [x8, x6, lsl #3]
  cbz x5, .Bret0
  str x6, [x11], #8
  b .Bnext
.Bret0:
  mov x0, #0
  br x30
