// The smallest program: put 42 in register x0 and stop.

  .text
  .global main
main:
  mov x0, #42             // x0 := 42
  b halt                  // stop; the environment prints x0
