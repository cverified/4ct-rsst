f_stillreal:
  movz x19, #0
  movk x19, #32768, lsl 16
  movz x1, #32768
  movk x1, #12, lsl 16
  add x1, x1, x9
  movz x8, #0
  movk x8, #24, lsl 16
  add x8, x8, x9
  mov x11, x1
  mov x12, x1
  cmp x0, x19
  b.lo .A0
  movz x6, #0
  sub x6, x6, x0
  mov x5, x6
  lsl x5, x5, #3
  add x5, x5, x8
  ldr x5, [x5, #27136]
  cmp x5, #0
  b.eq .Aret0
  str x6, [x11, #1600]
  add x11, x11, #8
  b .A1
.A0:
  mov x5, x0
  lsl x5, x5, #3
  add x5, x5, x8
  ldr x5, [x5, #27136]
  cmp x5, #0
  b.eq .Aret0
  str x0, [x12, #2400]
  add x12, x12, #8
.A1:
  str x0, [x1, #800]
  mov x13, x1
  add x13, x13, #8
  mov x14, x1
  add x14, x14, #16
  mov x0, x2
  lsl x0, x0, #3
  add x0, x0, x1
  b .Aitest
.Ailoop:
  ldr x17, [x14, #0]
  add x14, x14, #8
  mov x7, x1
  mov x15, x13
.Ajloop:
  ldr x4, [x7, #800]
  add x7, x7, #8
  sub x4, x4, x17
  cmp x4, x19
  b.hs .Aneg
  mov x5, x4
  lsl x5, x5, #3
  add x5, x5, x8
  ldr x5, [x5, #27136]
  cmp x5, #0
  b.eq .Aret0
  str x4, [x12, #2400]
  add x12, x12, #8
.Anext:
  str x4, [x13, #800]
  add x13, x13, #8
  cmp x7, x15
  b.lo .Ajloop
.Aitest:
  cmp x0, x14
  b.hs .Ailoop
  cmp x3, #0
  b.eq .Aoff
  mov x14, x1
  b .At1t
.At1:
  ldr x5, [x14, #1600]
  add x14, x14, #8
  lsl x5, x5, #3
  add x5, x5, x8
  ldr x6, [x5, #27136]
  orr x6, x6, #8
  str x6, [x5, #27136]
.At1t:
  cmp x14, x11
  b.lo .At1
  mov x14, x1
  b .At2t
.At2:
  ldr x5, [x14, #2400]
  add x14, x14, #8
  lsl x5, x5, #3
  add x5, x5, x8
  ldr x6, [x5, #27136]
  orr x6, x6, #4
  str x6, [x5, #27136]
.At2t:
  cmp x14, x12
  b.lo .At2
  b .Aret1
.Aoff:
  mov x14, x1
  b .At3t
.At3:
  ldr x5, [x14, #1600]
  add x14, x14, #8
  lsl x5, x5, #3
  add x5, x5, x8
  ldr x6, [x5, #27136]
  orr x6, x6, #2
  str x6, [x5, #27136]
.At3t:
  cmp x14, x11
  b.lo .At3
  mov x14, x1
  b .At4t
.At4:
  ldr x5, [x14, #2400]
  add x14, x14, #8
  lsl x5, x5, #3
  add x5, x5, x8
  ldr x6, [x5, #27136]
  orr x6, x6, #2
  str x6, [x5, #27136]
.At4t:
  cmp x14, x12
  b.lo .At4
.Aret1:
  movz x0, #1
  br x30
.Aneg:
  movz x6, #0
  sub x6, x6, x4
  mov x5, x6
  lsl x5, x5, #3
  add x5, x5, x8
  ldr x5, [x5, #27136]
  cmp x5, #0
  b.eq .Aret0
  str x6, [x11, #1600]
  add x11, x11, #8
  b .Anext
.Aret0:
  movz x0, #0
  br x30
