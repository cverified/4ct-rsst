(* ========================================================================= *)
(* A small program, run by hand in the logic: the theorem the rule gives,   *)
(* proved from a concrete initial state, and the safety theorem the rule    *)
(* needs, proved for every initial state (symbolic execution with the known *)
(* registers and memory, and the fact that ARM_STEP is a function); then    *)
(* the rule itself on the safety theorem, which must give the same          *)
(* conclusion.                                                              *)
(* ========================================================================= *)

needs "arm_tools.ml";;

(* mem[b + 16] := mem[b] + mem[b + 8] in x2, halt if that is below x1,    *)
(* otherwise x2 - 1; x0 = b                                               *)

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

(* evaluation, rewriting with hypotheses about the state in between *)

let ARM_SYM_CONV hyps =
  REPEATC (CHANGED_CONV (ARM_EVAL_CONV THENC PURE_REWRITE_CONV hyps));;

let example_exec s = example_inst
  (subst [s,`s:astate`]
    `ARM_EXEC 65536 3 (ARM_FETCH code 1048576 (ARM_PC s)) s`);;

(* the run from state s: the states and the theorems                       *)
(* hyps |- exec s_k = SOME s_k+1, ending with one hyps |- exec s_n = NONE  *)

let example_run hyps s =
  let rec go s acc =
    let th = ARM_SYM_CONV hyps (example_exec s) in
    match rhs (concl th) with
      Comb(Const("SOME",_),s') -> go s' ((s,th)::acc)
    | Const("NONE",_) -> List.rev ((s,th)::acc)
    | t -> failwith ("example_run: " ^ string_of_term t) in
  go s [];;

let ARM_STEP_EXEC = prove
 (example_inst `!s t. ARM_STEP code 1048576 65536 3 s t <=>
                      ARM_EXEC 65536 3 (ARM_FETCH code 1048576 (ARM_PC s)) s =
                      SOME t`,
  REWRITE_TAC[arm_def "ARM_STEP"]);;

let ARM_STEPS_STEP = prove
 (`!code c b size s t u.
     ARM_STEP code c b size s t /\ ARM_STEPS code c b size t u
     ==> ARM_STEPS code c b size s u`,
  MESON_TAC[ARM_STEPS_RULES]);;

(* ------------------------------------------------------------------------- *)
(* The theorem the rule gives, from a concrete initial state.               *)
(* ------------------------------------------------------------------------- *)

let example_s0 =
  `ARM_STATE 1048576 (\i. if i = 0 then 65536 else if i = 1 then 10 else 0)
     0 F F F F (\a. if a = 65536 then 3 else if a = 65544 then 4 else 0)`;;

let EXAMPLE_INITIAL = prove
 (example_inst (subst [example_s0,`s:astate`]
   `ARM_INITIAL code 1048576 [0,65536; 1,10] [3; 4] 65536 3 s`),
  REWRITE_TAC[arm_def "ARM_INITIAL"; arm_def "ARM_REGS"; arm_def "ARM_WORDS";
              arm_def "ARM_PC"; arm_def "ARM_REG"; arm_def "ARM_MEM";
              LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let EXAMPLE_RESULT =
  let run = example_run [] example_s0 in
  let sn = fst (last run) in
  let steps = map (fun (s,th) ->
    EQ_MP (SYM (SPECL [s; rand (rhs (concl th))] ARM_STEP_EXEC)) th)
    (butlast run) in
  let steps_th = itlist (fun st acc -> MATCH_MP ARM_STEPS_STEP (CONJ st acc))
    steps (ISPECL [example_inst `code:num list`; `1048576`; `65536`; `3`; sn]
             (CONJUNCT1 ARM_STEPS_RULES)) in
  prove
   (example_inst
     `?s s'. ARM_INITIAL code 1048576 [0,65536; 1,10] [3; 4] 65536 3 s /\
             ARM_STEPS code 1048576 65536 3 s s' /\
             ARM_HALTED code 1048576 s' /\
             ARM_REGS s' [2,7] /\ ARM_WORDS s' 65536 [3; 4; 7]`,
    MAP_EVERY EXISTS_TAC [example_s0; sn] THEN
    REWRITE_TAC[EXAMPLE_INITIAL; steps_th] THEN CONV_TAC ARM_EVAL_CONV);;

(* ------------------------------------------------------------------------- *)
(* The safety theorem, for every initial state.                             *)
(* ------------------------------------------------------------------------- *)

let example_hyps =
  [`r 0 = 65536`; `r 1 = 10`; `m 65536 = 3`; `m 65544 = 4`; `m 65552 = 0`];;

let example_sym = `ARM_STATE 1048576 r sp n z cf v m`;;

let EXAMPLE_INITIAL_FORM = prove
 (example_inst
   `!s. ARM_INITIAL code 1048576 [0,65536; 1,10] [3; 4] 65536 3 s
        ==> ?r sp n z cf v m. s = ARM_STATE 1048576 r sp n z cf v m /\
              r 0 = 65536 /\ r 1 = 10 /\
              m 65536 = 3 /\ m 65544 = 4 /\ m 65552 = 0`,
  GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `s:astate` (cases "astate")) THEN
  REWRITE_TAC[arm_def "ARM_INITIAL"; arm_def "ARM_REGS"; arm_def "ARM_WORDS";
              arm_def "ARM_PC"; arm_def "ARM_REG"; arm_def "ARM_MEM";
              LENGTH; injectivity "astate"] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPEC `65552`) THEN CONV_TAC NUM_REDUCE_CONV THEN
  ASM_MESON_TAC[]);;

let example_goal s = example_inst (subst [s,`s:astate`]
  `!t. ARM_STEPS code 1048576 65536 3 s t
       ==> ARM_HALTED code 1048576 t \/
           ?u. ARM_STEP code 1048576 65536 3 t u`);;

(* hyps |- example_goal s_k, from the last state back to the first *)

let EXAMPLE_SAFE_SYM =
  let hyps = map ASSUME example_hyps in
  let run = example_run hyps example_sym in
  let sn,thn = last run in
  let last_th = TAC_PROOF(([],example_goal sn),
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN
    REWRITE_TAC[ARM_STEP_EXEC; thn; distinctness "option"] THEN
    DISCH_THEN SUBST1_TAC THEN DISJ1_TAC THEN CONV_TAC (ARM_SYM_CONV hyps)) in
  itlist (fun (s,th) acc -> TAC_PROOF(([],example_goal s),
    GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN
    REWRITE_TAC[ARM_STEP_EXEC; th; injectivity "option"; UNWIND_THM1] THEN
    STRIP_TAC THENL
     [FIRST_X_ASSUM SUBST1_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC (rand (rhs (concl th))) THEN REWRITE_TAC[th];
      MATCH_MP_TAC (REWRITE_RULE[ARM_STEP_EXEC] acc) THEN
      ASM_REWRITE_TAC[]]))
    (butlast run) last_th;;

let EXAMPLE_SAFE = prove
 (example_inst
   `!s s'. ARM_INITIAL code 1048576 [0,65536; 1,10] [3; 4] 65536 3 s /\
           ARM_STEPS code 1048576 65536 3 s s'
           ==> ARM_HALTED code 1048576 s' \/
               ?s''. ARM_STEP code 1048576 65536 3 s' s''`,
  let sym = GENL [`r:num->num`; `sp:num`; `n:bool`; `z:bool`; `cf:bool`;
                  `v:bool`; `m:num->num`]
              (itlist DISCH example_hyps EXAMPLE_SAFE_SYM) in
  REPEAT GEN_TAC THEN DISCH_THEN (CONJUNCTS_THEN2
    (MP_TAC o MATCH_MP EXAMPLE_INITIAL_FORM) ASSUME_TAC) THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC (SPECL [`r:num->num`; `sp:num`; `n:bool`; `z:bool`; `cf:bool`;
                 `v:bool`; `m:num->num`] sym) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The rule.                                                                 *)
(* ------------------------------------------------------------------------- *)

let EXAMPLE_COMPUTED =
  time (ARM_COMPUTE EXAMPLE_SAFE `[2]` `65536`) `3`;;

let EXAMPLE_AGREES =
  hyp EXAMPLE_COMPUTED = [`ARM_COMPUTATION`] &&
  concl EXAMPLE_COMPUTED = concl EXAMPLE_RESULT;;
