// A 64-bit constant, built 16 bits at a time.

  .text
  .global main
main:
  movz x0, #0xcdef            // x0 := 0x000000000000cdef
  movk x0, #0x89ab, lsl #16   // bits 16-31 of x0 := 0x89ab
  movk x0, #0x4567, lsl #32   // bits 32-47 of x0 := 0x4567
  movk x0, #0x0123, lsl #48   // bits 48-63 of x0 := 0x0123
  b halt                      // x0 = 0x0123456789abcdef
