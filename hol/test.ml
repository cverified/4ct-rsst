(* ========================================================================= *)
(* Test of ARM_COMPUTE: a program with every instruction form of the subset *)
(* (assembled by GNU as), run by the rule with the safety theorem assumed   *)
(* and evaluated in the logic step by step from an initial state that       *)
(* satisfies ARM_INITIAL; the registers and the memory must agree.          *)
(* ========================================================================= *)

needs "arm_tools.ml";;

let test_text = {|
  b main
func:
  add x24, x24, #5
  ret
func2:
  add x24, x24, #100
  ret
main:
  movz x1, #0x1234, lsl #16
  movk x1, #0xabcd, lsl #48
  movk x1, #0x5a3c
  movn x2, #5
  add x3, x1, #4095
  sub x3, x3, #1, lsl #12
  adds xzr, x3, #7
  subs x4, x3, x1
  add x4, x4, x2, lsl #3
  cmp x4, #0
  and x5, x1, #0xff00
  orr x6, xzr, x1
  eor x7, x6, x5, ror #4
  bic x7, x7, x1
  tst x7, #1
  ands x8, x7, x5, lsr #2
  lsl x9, x1, #12
  lsr x9, x9, #3
  asr x9, x9, #1
  mov x19, #7
  lsl x10, x1, x19
  lsr x10, x10, x19
  asr x20, x2, x19
  ror x21, x1, x19
  sbfx x11, x1, #4, #9
  bfi x11, x1, #4, #4
  ubfx x12, x1, #8, #8
  adr x13, main
  adrp x14, main
  sub x13, x13, x14
  str x1, [x0]
  str x2, [x0, #8]
  ldr x15, [x0, #8]
  add x22, x0, #64
  stur x3, [x22, #-40]
  ldur x16, [x0, #24]
  add sp, x0, #32
  str x4, [sp, #8]
  ldr x17, [sp, #8]
  mov x18, sp
  mov x23, #0
  mov x25, #1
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
  b.mi 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.pl 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.vs 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.vc 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.hi 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.ls 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.ge 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.lt 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.gt 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.le 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  cmp x2, x1
  b.gt 1f
  orr x23, x23, x25
1: lsl x25, x25, #1
  b.al 1f
  orr x23, x23, x25
1:
  mov x24, #0
  bl func
  adr x26, func2
  blr x26
  adr x27, 2f
  br x27
  add x24, x24, #1000
2:
  str x5, [x0, #40]
  str x7, [x0, #48]
  str x11, [x0, #56]
  str x23, [x0, #64]
|};;

let test_code = arm_assemble test_text;;

let test_c = 1048576 and test_b = 65536 and test_size = 16;;

let test_regs = [0,test_b; 1,7; 30,12345];;

let test_data = [3; 4];;

let test_outs = 0--30;;

let num_list l = mk_list(map mk_small_numeral l,`:num`);;

let pair_list l =
  mk_list(map (fun (i,v) -> mk_pair(mk_small_numeral i,mk_small_numeral v))
            l,`:num#num`);;

let code_tm = num_list test_code
and c_tm = mk_small_numeral test_c and b_tm = mk_small_numeral test_b
and size_tm = mk_small_numeral test_size;;

(* the rule, with the safety theorem assumed *)

let test_safe = subst
  [code_tm,`code:num list`; c_tm,`c:num`;
   pair_list test_regs,`regs:(num#num)list`;
   num_list test_data,`data:num list`; b_tm,`b:num`; size_tm,`size:num`]
  `!s s'. ARM_INITIAL code c regs data b size s /\
          ARM_STEPS code c b size s s'
          ==> ARM_HALTED code c s' \/ ?s''. ARM_STEP code c b size s' s''`;;

let TEST_COMPUTED =
  ARM_COMPUTE (ASSUME test_safe) (num_list test_outs) b_tm size_tm;;

let test_rule =
  let _,body = strip_exists (concl TEST_COMPUTED) in
  match conjuncts body with
    [_; _; _; r; m] -> rand r, rand m
  | _ -> failwith "test_rule";;

(* evaluation in the logic, one step at a time, from an initial state that *)
(* satisfies ARM_INITIAL (unlisted registers, sp and the flags 0 or false) *)

let test_logic =
  let regs = itlist (fun (i,v) f ->
               mk_cond(mk_eq(`i:num`,mk_small_numeral i),mk_small_numeral v,f))
               test_regs `0` in
  let mem = itlist (fun (k,v) f ->
               mk_cond(mk_eq(`a:num`,mk_small_numeral (test_b + 8 * k)),
                       mk_small_numeral v,f))
               (List.mapi (fun k v -> k,v) test_data) `0` in
  let s0 = list_mk_comb(`ARM_STATE`,
             [c_tm; mk_abs(`i:num`,regs); `0`; `F`; `F`; `F`; `F`;
              mk_abs(`a:num`,mem)]) in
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
  mk_list(map (fun j -> mem (test_b + 8 * j)) (0--(test_size - 1)),`:num`);;

let test_ok =
  let _,r,m = test_logic in
  test_rule = (r,m);;
