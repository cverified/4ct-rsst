// The largest of a list of numbers in memory.  On entry x0 points to
// the data: the length n, then the n numbers, 8 bytes each.

  .text
  .global main
main:
  ldr x1, [x0]            // x1 := n, the word at address x0
  add x2, x0, #8          // x2 := the address of the first number
  lsl x1, x1, #3          // x1 := 8 * n, the size in bytes
  add x1, x2, x1          // x1 := the address after the last number
  mov x0, #0              // x0: the largest number so far
loop:
  cmp x2, x1
  b.hs done               // stop if x2 >= x1
  ldr x3, [x2]            // x3 := the next number
  add x2, x2, #8
  cmp x3, x0
  b.lo loop               // if x3 < x0, go on with the next
  mov x0, x3              // otherwise x3 is the largest so far
  b loop
done:
  b halt

  .data
  .balign 8
  .global mem
mem:
  .quad 6
  .quad 31, 4, 159, 26, 53, 58
