// The factorial 20! by recursion.  The return addresses are saved on a
// stack in memory: x28 points to the top of the stack, which grows
// down from the end of the data (128 words).

  .text
  .global main
main:
  add x28, x0, #1024      // x28 := the end of the stack area
  mov x1, #20
  adr x30, main_back
  b fact                  // x0 := 20!
main_back:
  b halt

// fact: x0 := x1!, then jump to the address in x30.
fact:
  cmp x1, #0
  b.ne fact_rec
  mov x0, #1              // 0! = 1
  br x30
fact_rec:
  sub x28, x28, #16       // room for two words on the stack
  str x30, [x28]          // save the return address
  str x1, [x28, #8]       // save n
  sub x1, x1, #1
  adr x30, fact_back1
  b fact                  // x0 := (n - 1)!
fact_back1:
  ldr x1, [x28, #8]       // x1 := n again
  mov x2, x0
  adr x30, fact_back2
  b mul                   // x0 := n * (n - 1)!
fact_back2:
  ldr x30, [x28]          // the saved return address
  add x28, x28, #16       // pop the two words
  br x30

// mul: x0 := x1 * x2 (modulo 2^64), as in 05-multiply.s.
mul:
  mov x0, #0
mul_loop:
  cmp x2, #0
  b.eq mul_done
  tst x2, #1
  b.eq mul_skip
  add x0, x0, x1
mul_skip:
  lsl x1, x1, #1
  lsr x2, x2, #1
  b mul_loop
mul_done:
  br x30

  .data
  .balign 8
  .global mem
mem:
  .zero 1024
