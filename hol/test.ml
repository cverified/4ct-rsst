(* ========================================================================= *)
(* Test of ARM_COMPUTE: a program with every instruction form of the subset  *)
(* (assembled by GNU as), run by the rule with the safety theorem assumed    *)
(* and evaluated in the logic step by step from an initial state that        *)
(* satisfies ARM_INITIAL; the registers and the memory must agree.  The      *)
(* program ends by storing the count 15 at b, so the rule reports the other  *)
(* 15 words of the data region.                                              *)
(* ========================================================================= *)

needs "arm_tools.ml";;

let test_text = {|
  b main
func:
  add x24, x24, #5
  br x30
main:
  movz x1, #0x1234, lsl #16
  movk x1, #0xabcd, lsl #48
  movk x1, #0x5a3c
  movk x1, #0x0077, lsl #32
  mov x2, #5
  sub x2, xzr, x2
  add x3, x1, #4095
  sub x3, x3, #1
  adds x4, x3, #7
  cmn x3, #7
  subs x4, x3, x1
  add x4, x4, x2
  mov x23, #0
  mov x25, #1
  adds x26, x1, x1
  b.hs 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  adds x26, x26, x3
  b.lo 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  and x5, x1, #0xff00
  orr x6, xzr, x1
  eor x7, x6, x5
  orr x7, x7, #0xf0
  eor x7, x7, #0x3
  and x8, x7, x1
  ands x8, x7, x5
  ands x9, x1, #0xffff0000
  tst x7, #1
  b.eq 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  tst x7, x5
  b.ne 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  lsl x9, x1, #12
  lsr x9, x9, #3
  ubfx x10, x1, #8, #8
  ubfiz x11, x1, #4, #9
  mov x19, #7
  lsl x12, x1, x19
  lsr x20, x1, x19
  mov x21, #70
  lsl x21, x1, x21
  mul x5, x1, x2
  mul xzr, x1, x2
  umulh x6, x1, x2
  umulh x12, x2, x2
  udiv x7, x1, x19
  udiv x8, x1, xzr
  movz x26, #1000
  udiv x26, x26, x19
  adds x18, x1, x2
  adc x18, x18, xzr
  adcs x27, x2, x2
  b.lo 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  str x27, [x0, #80]
  adc x27, xzr, xzr
  str x27, [x0, #88]
  adcs x27, xzr, xzr
  b.hs 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  adcs x27, x27, x27
  adc x27, x27, x1
  str x27, [x0, #96]
  adcs xzr, x2, x25
  adc x18, x18, x18
  adr x13, main
  adr x14, func
  sub x13, x13, x14
  str x1, [x0]
  str x2, [x0, #8]
  ldr x15, [x0, #8]
  add x22, x0, #64
  stur x3, [x22, #-40]
  ldur x16, [x0, #24]
  mov x28, #2
  ldr x17, [x0, x28, lsl #3]
  mov x29, #5
  str x15, [x22, x29, lsl #3]
  ldr x29, [x0, xzr, lsl #3]
  str xzr, [x0, #72]
  ldr xzr, [x0]
  cmp x1, x2
  b.eq 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.ne 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.hs 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.lo 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  cmp x2, x1
  b.eq 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.ne 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.hs 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.lo 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  cmp x19, #7
  b.eq 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.ne 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.hs 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.lo 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  mov x24, #0
  adr x30, 3f
  b func
3:
  adr x27, 2f
  br x27
  add x24, x24, #1000
2:
  str x5, [x0, #40]
  str x7, [x0, #48]
  str x11, [x0, #56]
  str x23, [x0, #64]
  mov x5, #15
  str x5, [x0]
|};;

let test_code = arm_assemble test_text;;

let test_size = 16;;

let test_regs = [`0`,`b:num`; `1`,`7`; `30`,`12345`];;

let test_data = [3; 4];;

let test_outs = 0--30;;

let num_list l = mk_list(map mk_small_numeral l,`:num`);;

let code_tm = num_list test_code and size_tm = mk_small_numeral test_size;;

(* the rule, with the (relocatable) safety theorem assumed *)

let test_safe = subst
  [code_tm,`code:num list`;
   mk_list(map mk_pair test_regs,`:num#num`),`regs:(num#num)list`;
   num_list test_data,`data:num list`; size_tm,`size:num`]
  `ARM_PLACE code size c b ==>
   !s s'. ARM_INITIAL code c regs data b size s /\
          ARM_STEPS code c b size s s'
          ==> ARM_HALTED code c s' \/ ?s''. ARM_STEP code c b size s' s''`
  |> fun t -> list_mk_forall([`c:num`; `b:num`],t);;

let TEST_COMPUTED =
  ARM_COMPUTE (ASSUME test_safe) (num_list test_outs) `b:num`;;

(* a count at b larger than the rest of the data region: no theorem, the    *)
(* rule fails (16 is one word too many, also 2^64 - 1)                       *)

let test_toolong =
  let fails text =
    let code = num_list (arm_assemble text) in
    let safe = subst [code,`code:num list`; size_tm,`size:num`]
      `ARM_PLACE code size c b ==>
       !s s'. ARM_INITIAL code c [0,b] [] b size s /\
              ARM_STEPS code c b size s s'
              ==> ARM_HALTED code c s' \/ ?s''. ARM_STEP code c b size s' s''`
      |> fun t -> list_mk_forall([`c:num`; `b:num`],t) in
    try ignore (ARM_COMPUTE (ASSUME safe) `[]:num list` `b:num`); false
    with Failure s ->
      s = "ARM_COMPUTE: the count at lo exceeds the data region" in
  fails "  mov x1, #16\n  str x1, [x0]\n" &&
  fails "  mov x1, #0\n  sub x1, x1, #1\n  str x1, [x0]\n";;

(* the placement chosen by the rule, and the results *)

let test_c,test_b,test_rule =
  let _,body = strip_exists (concl TEST_COMPUTED) in
  match conjuncts body with
    [ini; _; _; r; _; m] ->
      (match snd (strip_comb ini) with
         [_; c; _; _; b; _; _] -> dest_small_numeral c,dest_small_numeral b,
                                  (rand r,rand m)
       | _ -> failwith "test_rule")
  | _ -> failwith "test_rule";;

let c_tm = mk_small_numeral test_c and b_tm = mk_small_numeral test_b;;

(* evaluation in the logic, one step at a time, from an initial state that   *)
(* satisfies ARM_INITIAL (unlisted registers 0, the flags false)             *)

let test_logic =
  let regs = itlist (fun (i,v) f ->
               mk_cond(mk_eq(`i:num`,i),subst [b_tm,`b:num`] v,f))
               test_regs `0` in
  let mem = itlist (fun (k,v) f ->
               mk_cond(mk_eq(`a:num`,mk_small_numeral (test_b + 8 * k)),
                       mk_small_numeral v,f))
               (List.mapi (fun k v -> k,v) test_data) `0` in
  let s0 = list_mk_comb(`ARM_STATE`,
             [c_tm; mk_abs(`i:num`,regs); `F`; `F`; mk_abs(`a:num`,mem)]) in
  let halt = test_c + 4 * length test_code in
  let ev t = rhs (concl (ARM_EVAL_CONV t)) in
  let rec go s k =
    if k > 1000 then failwith "test_logic: no halt" else
    let pc = dest_small_numeral (ev (mk_comb(`ARM_PC`,s))) in
    if pc = halt then s,k else
    match ev (list_mk_comb(`ARM_EXEC`,
                [b_tm; size_tm; list_mk_comb(`ARM_FETCH`,
                  [code_tm; c_tm; mk_comb(`ARM_PC`,s)]); s])) with
      Comb(Const("SOME",_),s') -> go s' (k + 1)
    | t -> failwith ("test_logic: " ^ string_of_term t) in
  let s,k = go s0 0 in
  let reg i = ev (list_mk_comb(`ARM_REG`,[s; mk_small_numeral i])) in
  let mem a = ev (list_mk_comb(`ARM_MEM`,[s; mk_small_numeral a])) in
  k,
  mk_list(map (fun i -> mk_pair(mk_small_numeral i,reg i)) test_outs,
          `:num#num`),
  mem test_b,
  mk_list(map (fun j -> mem (test_b + 8 * j)) (1--(test_size - 1)),`:num`);;

let test_ok =
  let _,r,n,m = test_logic in
  n = mk_small_numeral (test_size - 1) && test_rule = (r,m) && test_toolong;;

(* instructions outside the subset decode to NONE: forms cc.py does not      *)
(* emit, register 31 as the stack pointer, 32-bit and other instructions     *)

let test_rejected_text = {|
  movn x1, #5
  add x1, x1, #1, lsl #12
  add x1, x1, x2, lsl #3
  sub x1, x1, x2, asr #1
  orr x1, x1, x2, ror #4
  bic x1, x1, x2
  orn x1, x1, x2
  eon x1, x1, x2
  asr x1, x1, x2
  ror x1, x1, x2
  asr x1, x1, #3
  sbfx x1, x2, #4, #9
  bfi x1, x2, #4, #4
  bl .
  blr x1
  ret
  b.mi .
  b.vs .
  b.hi .
  b.ge .
  b.gt .
  b.al .
  adrp x1, .
  add sp, x0, #32
  add x1, sp, #8
  mov x1, sp
  cmp sp, #8
  orr sp, x1, #0xff
  ldr x1, [sp, #8]
  str x1, [sp, #8]
  ldur x1, [sp, #-8]
  ldr x1, [x0, #8]!
  ldr x1, [x0], #8
  ldr x1, [x0, x2]
  ldr x1, [x0, w2, uxtw #3]
  ldr x1, [sp, x2, lsl #3]
  ldr w1, [x0, x2, lsl #2]
  add w1, w1, #1
  ldr w1, [x0]
  ldrb w1, [x0]
  cbz x1, .
  madd x1, x1, x2, x3
  mneg x1, x1, x2
  smulh x1, x1, x2
  sdiv x1, x1, x2
  sbc x1, x1, x2
  sbcs x1, x1, x2
  ngc x1, x2
  adc w1, w1, w2
  adcs w1, w1, w2
  cset x1, hs
  csel x1, x1, x2, eq
  svc #0
|};;

let test_rejected =
  forall (fun w ->
    rhs (concl (ARM_EVAL_CONV (mk_comb(`ARM_DECODE`,mk_small_numeral w))))
    = `NONE:ainstr option`) (arm_assemble test_rejected_text);;
