(* ========================================================================= *)
(* A small program, run by hand in the logic: the theorem the rule would    *)
(* give, proved from the specified theorems (by rewriting with them and     *)
(* numeral arithmetic), and the hypothesis of the rule, which needs         *)
(* induction.                                                                *)
(* ========================================================================= *)

needs "machine.ml";;

machine_activate machine_thms;;

(* numeral k > 0 to SUC (k - 1), in the recursive argument of RUN, EL,      *)
(* SHL, SHR, BITS and HALF                                                  *)

let NUM_SUC_CONV tm =
  if is_numeral tm && dest_numeral tm >/ num 0 then num_CONV tm
  else failwith "NUM_SUC_CONV";;

let SUC_ARG_CONV tm =
  match strip_comb tm with
    Const(("RUN"),_),[_;_;_;_;_] -> PATH_CONV "lr" NUM_SUC_CONV tm
  | Const(("EL"|"SHL"|"SHR"),_),[_;_] -> PATH_CONV "lr" NUM_SUC_CONV tm
  | Const("BITS",_),[_;_;_;_] -> PATH_CONV "llr" NUM_SUC_CONV tm
  | Const("HALF",_),[_] -> PATH_CONV "r" NUM_SUC_CONV tm
  | _ -> failwith "SUC_ARG_CONV";;

(* the specified theorems for the machine; numeral arithmetic by           *)
(* NUM_REDUCE_CONV, lists by the standard theorems (with 0 instead of _0)   *)

let eval_thms = funpow 22 tl machine_thms @ [LENGTH; EL; HD; TL];;

let EVAL_CONV =
  REPEATC (CHANGED_CONV (ONCE_DEPTH_CONV SUC_ARG_CONV THENC
                         REWRITE_CONV eval_thms THENC NUM_REDUCE_CONV));;

(* mem[64] + mem[72] stored in mem[80], halt if the sum is below 10 *)

let prog =
 `[Const 9 64; Load 0 9 0; Load 1 9 8; Add 0 (Reg 1); Store 0 9 16;
   JumpCmp Lower 0 (Imm 10) 7; Sub 0 (Imm 1)]`;;

let start = `SOME (0,(\x:num. 0),INITMEM 64 [3; 4])`;;

let run n =
  EVAL_CONV (list_mk_comb (`RUN`, [prog; `64`; `88`; mk_small_numeral n;
                                    start]));;

let RUN_6 = time run 6;;

let final_r,final_m =
  dest_pair (snd (dest_pair (rand (rand (concl RUN_6)))));;

(* what the rule would return (without the hypothesis ARM_COMPUTATION) *)

let EXAMPLE_RESULT = prove
 (subst [prog,`P:minstr list`; start,`s:(num#(num->num)#(num->num))option`]
   `?n r m. RUN P 64 88 n s = SOME (LENGTH P,r,m) /\ r 0 = 7 /\ m 80 = 7`,
  MAP_EVERY EXISTS_TAC [`6`; final_r; final_m] THEN
  REWRITE_TAC[RUN_6] THEN CONV_TAC EVAL_CONV);;

(* the hypothesis of the rule: the program does not go wrong *)

let EXAMPLE_HALTED = prove
 (subst [prog,`P:minstr list`; start,`s:(num#(num->num)#(num->num))option`]
   (mk_forall(`k:num`,
     mk_eq(`RUN P 64 88 (k + 6) s`, rand (concl RUN_6)))),
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; RUN_6];
    ASM_REWRITE_TAC[ADD_CLAUSES; RUN_DEF] THEN CONV_TAC EVAL_CONV]);;

let NOT_SOME_NONE = prove
 (`!x:A. ~(SOME x = NONE)`,
  REWRITE_TAC[GSYM (distinctness "option")]);;

let EXAMPLE_SAFE = prove
 (subst [prog,`P:minstr list`; start,`s:(num#(num->num)#(num->num))option`]
   `!n. ~(RUN P 64 88 n s = NONE)`,
  GEN_TAC THEN ASM_CASES_TAC `n < 6` THENL
   [FIRST_ASSUM (MP_TAC o MATCH_MP (ARITH_RULE
      `n < 6 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4 \/ n = 5`)) THEN
    DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC EVAL_CONV THEN REWRITE_TAC[NOT_SOME_NONE];
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP (ARITH_RULE
      `~(n < 6) ==> n = (n - 6) + 6`)) THEN
    REWRITE_TAC[EXAMPLE_HALTED; NOT_SOME_NONE]]);;
