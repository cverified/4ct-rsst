(* ========================================================================= *)
(* A small program, run by hand in the logic, for every placement of the     *)
(* code at c and the data at b allowed by ARM_PLACE: the theorem the rule    *)
(* gives (from an initial state built from c and b) and the safety theorem   *)
(* the rule needs (for every initial state; symbolic execution with the      *)
(* known registers and memory, and the fact that ARM_STEP is a function).    *)
(* The run is evaluated with computeLib, normalizing the address arithmetic  *)
(* and deciding the remaining conditions by ARITH from the facts of          *)
(* ARM_PLACE.  Then the rule itself on the safety theorem, which must give   *)
(* the instance of the first theorem at the placement it chooses.            *)
(* ========================================================================= *)

needs "arm_tools.ml";;

(* mem[b + 16] := mem[b] + mem[b + 8] in x2, halt if that is below x1,       *)
(* otherwise x2 - 1; x0 = b                                                  *)

let example_code = arm_assemble {|
  ldr x2, [x0]
  ldr x3, [x0, #8]
  add x2, x2, x3
  str x2, [x0, #16]
  cmp x2, x1
  b.lo 1f
  sub x2, x2, #1
1:
|};;

let example_inst = subst
  [mk_list(map mk_small_numeral example_code,`:num`),`code:num list`];;

(* ------------------------------------------------------------------------- *)
(* Symbolic evaluation.                                                      *)
(* ------------------------------------------------------------------------- *)

let ARM_MOD8 = prove
 (`!b n. b MOD 8 = 0 ==> (b + n) MOD 8 = n MOD 8`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM MOD_ADD_MOD] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; MOD_MOD_REFL]);;

let ARM_NORM_THMS = [GSYM ADD_ASSOC; ADD_SUB2; SUB_REFL; ADD_0];;

(* decide a condition by ARITH from the arithmetic hypotheses *)

let ARM_DECIDE_CONV hyps tm =
  if tm = `T` || tm = `F` || type_of tm <> bool_ty then failwith "decide" else
  let h = end_itlist CONJ hyps in
  try EQT_INTRO (MP (ARITH_RULE (mk_imp(concl h,tm))) h)
  with Failure _ -> EQF_INTRO (MP (ARITH_RULE (mk_imp(concl h,mk_neg tm))) h);;

let ARM_COND_CONV hyps tm =
  match tm with
    Comb(Comb(Comb(Const("COND",_),p),_),_) ->
      (RATOR_CONV (RATOR_CONV (RAND_CONV (ARM_DECIDE_CONV hyps))) THENC
       REWR_CONV (CONJUNCT1 (SPEC_ALL COND_CLAUSES)) ORELSEC
       (RATOR_CONV (RATOR_CONV (RAND_CONV (ARM_DECIDE_CONV hyps))) THENC
        REWR_CONV (CONJUNCT2 (SPEC_ALL COND_CLAUSES)))) tm
  | _ -> failwith "ARM_COND_CONV";;

(* rws: rewrites from hypotheses, ariths: hypotheses for deciding *)

let ARM_SYM_CONV rws ariths =
  REPEATC (CHANGED_CONV
   (ARM_EVAL_CONV THENC PURE_REWRITE_CONV (rws @ ARM_NORM_THMS) THENC
    NUM_REDUCE_CONV THENC ONCE_DEPTH_CONV (ARM_COND_CONV ariths)));;

let example_exec s = example_inst
  (subst [s,`s:astate`] `ARM_EXEC b 3 (ARM_FETCH code c (ARM_PC s)) s`);;

(* the run from state s: the states and the theorems                         *)
(* hyps |- exec s_k = SOME s_k+1, ending with one hyps |- exec s_n = NONE    *)

let example_run rws ariths s =
  let rec go s acc =
    let th = ARM_SYM_CONV rws ariths (example_exec s) in
    match rhs (concl th) with
      Comb(Const("SOME",_),s') -> go s' ((s,th)::acc)
    | Const("NONE",_) -> List.rev ((s,th)::acc)
    | t -> failwith ("example_run: " ^ string_of_term t) in
  go s [];;

(* the facts of ARM_PLACE code 3 c b, with ARM_PLACE as hypothesis *)

let example_place = example_inst `ARM_PLACE code 3 c b`;;

let example_place_thms =
  let th = (REWRITE_CONV[arm_def "ARM_PLACE"; LENGTH] THENC NUM_REDUCE_CONV)
             example_place in
  CONJUNCTS (EQ_MP th (ASSUME example_place));;

let example_rws =
  [MP (SPEC_ALL ARM_MOD8) (el 1 example_place_thms)];;

let ARM_STEP_EXEC = prove
 (example_inst `!s t. ARM_STEP code c b 3 s t <=>
                      ARM_EXEC b 3 (ARM_FETCH code c (ARM_PC s)) s = SOME t`,
  REWRITE_TAC[arm_def "ARM_STEP"]);;

let ARM_STEPS_STEP = prove
 (`!code c b size s t u.
     ARM_STEP code c b size s t /\ ARM_STEPS code c b size t u
     ==> ARM_STEPS code c b size s u`,
  MESON_TAC[ARM_STEPS_RULES]);;

(* ------------------------------------------------------------------------- *)
(* The theorem the rule gives, for every placement.                          *)
(* ------------------------------------------------------------------------- *)

let example_s0 =
  `ARM_STATE c (\i. if i = 0 then b else if i = 1 then 10 else 0)
     0 F F F F (\a. if a = b then 3 else if a = b + 8 then 4 else 0)`;;

let EXAMPLE_INITIAL = prove
 (example_inst (subst [example_s0,`s:astate`]
   `ARM_INITIAL code c [0,b; 1,10] [3; 4] b 3 s`),
  REWRITE_TAC[arm_def "ARM_INITIAL"; arm_def "ARM_REGS"; arm_def "ARM_WORDS";
              arm_def "ARM_PC"; arm_def "ARM_REG"; arm_def "ARM_MEM";
              LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ARITH_RULE `~(b + 8 = b)`] THEN
  GEN_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let EXAMPLE_RESULT_ALL =
  let run = example_run example_rws example_place_thms example_s0 in
  let sn = fst (last run) in
  let steps = map (fun (s,th) ->
    EQ_MP (SYM (SPECL [s; rand (rhs (concl th))] ARM_STEP_EXEC)) th)
    (butlast run) in
  let steps_th = itlist (fun st acc -> MATCH_MP ARM_STEPS_STEP (CONJ st acc))
    steps (ISPECL [example_inst `code:num list`; `c:num`; `b:num`; `3`; sn]
             (CONJUNCT1 ARM_STEPS_RULES)) in
  let final = ARM_SYM_CONV example_rws example_place_thms
    (example_inst (subst [sn,`s':astate`]
      `ARM_HALTED code c s' /\ ARM_REGS s' [2,7] /\
       ARM_WORDS s' b [3; 4; 7]`)) in
  let th = CONJ EXAMPLE_INITIAL (CONJ steps_th (EQT_ELIM final)) in
  let th = EXISTS (mk_exists(`s':astate`,subst [`s':astate`,sn] (concl th)),
                   sn) th in
  let th = EXISTS (mk_exists(`s:astate`,
                             subst [`s:astate`,example_s0] (concl th)),
                   example_s0) th in
  GEN `c:num` (GEN `b:num` (DISCH example_place th));;

(* ------------------------------------------------------------------------- *)
(* The safety theorem, for every placement and every initial state.          *)
(* ------------------------------------------------------------------------- *)

let example_hyps =
  [`(r:num->num) 0 = b`; `(r:num->num) 1 = 10`; `(m:num->num) b = 3`;
   `(m:num->num) (b + 8) = 4`];;

let example_sym = `ARM_STATE c r sp n z cf v m`;;

let EXAMPLE_INITIAL_FORM = prove
 (example_inst
   `!s. ARM_INITIAL code c [0,b; 1,10] [3; 4] b 3 s
        ==> ?r sp n z cf v m. s = ARM_STATE c r sp n z cf v m /\
              r 0 = b /\ r 1 = 10 /\ m b = 3 /\ m (b + 8) = 4`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `s:astate` (cases "astate")) THEN
  REWRITE_TAC[arm_def "ARM_INITIAL"; arm_def "ARM_REGS"; arm_def "ARM_WORDS";
              arm_def "ARM_PC"; arm_def "ARM_REG"; arm_def "ARM_MEM";
              LENGTH; injectivity "astate"] THEN
  CONV_TAC NUM_REDUCE_CONV THEN MESON_TAC[]);;

let example_goal s = example_inst (subst [s,`s:astate`]
  `!t. ARM_STEPS code c b 3 s t
       ==> ARM_HALTED code c t \/ ?u. ARM_STEP code c b 3 t u`);;

(* hyps |- example_goal s_k, from the last state back to the first *)

let EXAMPLE_SAFE_SYM =
  let rws = example_rws @ map ASSUME example_hyps in
  let run = example_run rws example_place_thms example_sym in
  let sn,thn = last run in
  let last_th = TAC_PROOF(([],example_goal sn),
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN
    REWRITE_TAC[ARM_STEP_EXEC; thn; distinctness "option"] THEN
    DISCH_THEN SUBST1_TAC THEN DISJ1_TAC THEN
    CONV_TAC (ARM_SYM_CONV rws example_place_thms)) in
  itlist (fun (s,th) acc -> TAC_PROOF(([],example_goal s),
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN
    REWRITE_TAC[ARM_STEP_EXEC; th; injectivity "option"; UNWIND_THM1] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC (rand (rhs (concl th))) THEN REWRITE_TAC[th];
      MATCH_MP_TAC (REWRITE_RULE[ARM_STEP_EXEC] acc) THEN
      ASM_REWRITE_TAC[]]))
    (butlast run) last_th;;

let EXAMPLE_SAFE =
  let sym = GENL [`r:num->num`; `sp:num`; `n:bool`; `z:bool`; `cf:bool`;
                  `v:bool`; `m:num->num`]
              (itlist DISCH (example_place :: example_hyps)
                 EXAMPLE_SAFE_SYM) in
  prove
   (example_inst
     `!c b. ARM_PLACE code 3 c b ==>
      !s s'. ARM_INITIAL code c [0,b; 1,10] [3; 4] b 3 s /\
             ARM_STEPS code c b 3 s s'
             ==> ARM_HALTED code c s' \/ ?s''. ARM_STEP code c b 3 s' s''`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
    DISCH_THEN (CONJUNCTS_THEN2
      (MP_TAC o MATCH_MP EXAMPLE_INITIAL_FORM) ASSUME_TAC) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM (SUBST_ALL_TAC o check ((=) `s:astate` o lhs o concl)) THEN
    MP_TAC (SPECL [`r:num->num`; `sp:num`; `n:bool`; `z:bool`; `cf:bool`;
                   `v:bool`; `m:num->num`] sym) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN (MP_TAC o SPEC `s':astate`) THEN
    ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rule, and its result as an instance of EXAMPLE_RESULT_ALL.            *)
(* ------------------------------------------------------------------------- *)

let EXAMPLE_COMPUTED =
  time (ARM_COMPUTE EXAMPLE_SAFE `[2]` `b:num`) `3`;;

let EXAMPLE_AGREES =
  let ini = fst (dest_conj (snd (strip_exists (concl EXAMPLE_COMPUTED)))) in
  let c,b = match snd (strip_comb ini) with
              [_; c; _; _; b; _; _] -> c,b | _ -> failwith "EXAMPLE_AGREES" in
  let place = (REWRITE_CONV[arm_def "ARM_PLACE"; LENGTH] THENC
               NUM_REDUCE_CONV) (example_inst
                 (subst [c,`c:num`; b,`b:num`] `ARM_PLACE code 3 c b`)) in
  let inst = MP (SPECL [c; b] EXAMPLE_RESULT_ALL) (EQT_ELIM place) in
  hyp EXAMPLE_COMPUTED = [`ARM_COMPUTATION`] && hyp inst = [] &&
  concl EXAMPLE_COMPUTED = concl inst;;
