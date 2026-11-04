(* ========================================================================= *)
(* A small program, run by hand in the logic: the theorem the rule gives,    *)
(* proved from the specified theorems (by rewriting with them and numeral    *)
(* arithmetic, plus HALF n = n DIV 2 to keep addresses manageable), and the  *)
(* safety theorem the rule needs (which needs induction); then the rule      *)
(* itself on the safety theorem, which must give the same conclusion.        *)
(* ========================================================================= *)

needs "arm.ml";;

machine_activate machine_thms;;

let HALF_LEMMA = prove
 (`!n. 2 * HALF n + (if ODD n then 1 else 0) = n`,
  INDUCT_TAC THEN REWRITE_TAC[HALF_DEF; ODD] THENL
   [ARITH_TAC;
    POP_ASSUM MP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC]);;

let HALF_DIV = prove
 (`!n. HALF n = n DIV 2`,
  GEN_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `if ODD n then 1 else 0` THEN
  MP_TAC (SPEC `n:num` HALF_LEMMA) THEN COND_CASES_TAC THEN ARITH_TAC);;

(* numeral k > 0 to SUC (k - 1), in the recursive argument of RUN, READ,     *)
(* EL, SHL, SHR and BITS                                                     *)

let NUM_SUC_CONV tm =
  if is_numeral tm && dest_numeral tm >/ num 0 then num_CONV tm
  else failwith "NUM_SUC_CONV";;

let SUC_ARG_CONV tm =
  match strip_comb tm with
    Const(("RUN"),_),[_;_;_;_;_] -> PATH_CONV "lr" NUM_SUC_CONV tm
  | Const(("EL"|"SHL"|"SHR"),_),[_;_] -> PATH_CONV "lr" NUM_SUC_CONV tm
  | Const("BITS",_),[_;_;_;_] -> PATH_CONV "llr" NUM_SUC_CONV tm
  | Const("READ",_),[_;_;_;_] -> PATH_CONV "r" NUM_SUC_CONV tm
  | _ -> failwith "SUC_ARG_CONV";;

(* the specified theorems for the machine without those for HALF;            *)
(* numeral arithmetic by NUM_REDUCE_CONV, lists by the standard theorems     *)
(* (with 0 instead of _0)                                                    *)

let eval_thms =
  filter (fun th -> not (mem th (CONJUNCTS HALF_DEF)))
    (funpow 22 tl machine_thms) @ [HALF_DIV; LENGTH; EL; HD; TL];;

let EVAL_CONV =
  REPEATC (CHANGED_CONV (ONCE_DEPTH_CONV SUC_ARG_CONV THENC
                         REWRITE_CONV eval_thms THENC NUM_REDUCE_CONV));;

(* registers: r0 = base, r1 = 10; mem[base + 16] := mem[base] +              *)
(* mem[base + 8] in r2, halt if that is below r1, otherwise r2 - 1           *)

let prog =
 `[Load 2 0 0; Load 3 0 8; Add 2 (Reg 3); Store 2 0 16;
   JumpCmp Lower 2 (Reg 1) 6; Sub 2 (Imm 1)]`;;

let start = `SOME (0,INIT 0 1 [65536; 10; 0; 0],INIT 65536 8 [3; 4])`;;

let instantiate =
  subst [prog,`P:minstr list`; start,`s:(num#(num->num)#(num->num))option`];;

let run n =
  EVAL_CONV (list_mk_comb (`RUN`, [prog; `65536`; `3`; mk_small_numeral n;
                                    start]));;

let RUN_5 = time run 5;;

let final_r,final_m =
  dest_pair (snd (dest_pair (rand (rand (concl RUN_5)))));;

(* what the rule gives (without the hypothesis ARM_COMPUTATION) *)

let EXAMPLE_RESULT = prove
 (instantiate
   `?n r m. RUN P 65536 3 n s = SOME (LENGTH P,r,m) /\
            READ r 0 1 4 = [65536; 10; 7; 4] /\
            READ m 65536 8 3 = [3; 4; 7]`,
  MAP_EVERY EXISTS_TAC [`5`; final_r; final_m] THEN
  REWRITE_TAC[RUN_5] THEN CONV_TAC EVAL_CONV);;

(* the hypothesis of the rule: the program does not go wrong *)

let EXAMPLE_HALTED = prove
 (instantiate
   (mk_forall(`k:num`,
     mk_eq(`RUN P 65536 3 (k + 5) s`, rand (concl RUN_5)))),
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; RUN_5];
    ASM_REWRITE_TAC[ADD_CLAUSES; RUN_DEF] THEN CONV_TAC EVAL_CONV]);;

let NOT_SOME_NONE = prove
 (`!x:A. ~(SOME x = NONE)`,
  REWRITE_TAC[GSYM (distinctness "option")]);;

let EXAMPLE_SAFE = prove
 (instantiate `!n. ~(RUN P 65536 3 n s = NONE)`,
  GEN_TAC THEN ASM_CASES_TAC `n < 5` THENL
   [FIRST_ASSUM (MP_TAC o MATCH_MP (ARITH_RULE
      `n < 5 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3 \/ n = 4`)) THEN
    DISCH_THEN (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC EVAL_CONV THEN REWRITE_TAC[NOT_SOME_NONE];
    FIRST_ASSUM (SUBST1_TAC o MATCH_MP (ARITH_RULE
      `~(n < 5) ==> n = (n - 5) + 5`)) THEN
    REWRITE_TAC[EXAMPLE_HALTED; NOT_SOME_NONE]]);;

(* the rule *)

let EXAMPLE_COMPUTED = time (ARM_COMPUTE EXAMPLE_SAFE `65536`) `3`;;

let EXAMPLE_AGREES =
  hyp EXAMPLE_COMPUTED = [`ARM_COMPUTATION`] &&
  concl EXAMPLE_COMPUTED = concl EXAMPLE_RESULT;;
