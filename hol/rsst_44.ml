(* ========================================================================= *)
(* (4.4) of RSST: the discharging program port/src/cartwheel.c is run as ARM *)
(* code by the rule ARM_COMPUTE.  That it halts normally with 0 implies that *)
(* a good configuration is near every vertex of positive charge              *)
(* (NEAR_POSITIVE), with ARM_COMPUTATION as the only hypothesis.             *)
(* ========================================================================= *)

needs "rsst_data.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The program from the first instruction, a jump to main.  The variable u   *)
(* is there only because the vertices have a type.                           *)
(* ------------------------------------------------------------------------- *)

let CART_DATA = new_definition
 `CART_DATA (u:(A->bool)#(A->A->bool)#(A->A->A)->bool) data <=>
    !A x30 b c. SUF A 0 data /\
                (!i. LENGTH data <= i /\ i < 345536 ==> A i = 0)
                ==> WP (\(B,r). r = 0 ==> DONE_BELOW u 13)
                       (cw_main A x30 b c)`;;

let CART_LENGTH =
  let len = `LENGTH:num list->num` in
  let th = TRANS (AP_TERM len (ASSUME `code = cartwheel_code`))
                 (AP_TERM len cartwheel_code) in
  TRANS th (WORD_LENGTH_CONV (rand(concl th)));;

let CART_SIM =
  let b = MATCH_MP SIM_B (ASSUME `ARM_PLACE code 345536 c b`) in
  let b = MATCH_MP (MATCH_MP b (snd cw_prog.(0))) (fst cw_prog.(1051)) in
  let b = MATCH_MP b (EQT_ELIM (NUM_REDUCE_CONV
    `4204 < 18446744073709551616 /\
     (4 * 0 + 4204 = 4 * 1051 \/
      4 * 0 + 4204 = 4 * 1051 + 18446744073709551616)`)) in
  MATCH_MP b cw_main_sim;;

let CART_RUN = prove
 (`!code c b s data (u:(A->bool)#(A->A->bool)#(A->A->A)->bool).
     code = cartwheel_code /\ ARM_PLACE code 345536 c b /\
     ARM_INITIAL code c [9,b; 10,b + 8 * 345536; 30,0] data b 345536 s /\
     LENGTH data <= 200000 /\ ALL (\w. w < 18446744073709551616) data /\
     CART_DATA u data
     ==> ?t. ARM_STEPS code c b 345536 s t /\ ARM_HALTED code c t /\
             (ARM_REG t 0 = 0 ==> DONE_BELOW u 13)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`345536`; `2764288`; `cartwheel_code`; `c:num`; `b:num`;
    `s:astate`; `data:num list`; rand(rator(rator(rator(rator(rator
      (concl CART_SIM))))))] INITIAL_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `A = \i. ARM_MEM s (b + 8 * i)` THEN
  SUBGOAL_THEN `(!i. i < LENGTH data ==> A i = EL i (data:num list)) /\
                (!i. LENGTH data <= i /\ i < 345536 ==> A i = 0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`A:num->num`; `0`; `b:num`; `c:num`] o
    GEN_REWRITE_RULE I [CART_DATA]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[SUF; ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `cw_main A 0 b c = NONE \/ ?B v. cw_main A 0 b c = SOME (B,v)`
    (DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `B:num->num`
      (X_CHOOSE_THEN `v:num` ASSUME_TAC))) THENL
   [MP_TAC(ISPEC `cw_main A 0 b c` (cases "option")) THEN
    MESON_TAC[PAIR_SURJECTIVE];
    REWRITE_TAC[WP]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[WP] THEN DISCH_TAC THEN
  MP_TAC(DISCH_ALL(INST [`cartwheel_code`,`code:num list`; `0`,`x30:num`;
    `ARM_Z s`,`z:bool`; `ARM_C s`,`cf:bool`] CART_SIM)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARM_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`ARM_REG s`; `s:astate`;
                             `(B:num->num),(v:num)`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:astate` (X_CHOOSE_THEN `z':bool`
    (X_CHOOSE_THEN `cf':bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV GEN_BETA_CONV)) THEN
  REWRITE_TAC[ARM_AT] THEN STRIP_TAC THEN
  EXISTS_TAC `t:astate` THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REWRITE_TAC[arm_def "ARM_HALTED"] THEN
    ASM_REWRITE_TAC[arm_def "ARM_PC"] THEN
    REWRITE_TAC[PROVE_HYP (REFL `cartwheel_code`)
      (INST [`cartwheel_code`,`code:num list`] CART_LENGTH)];
    DISCH_TAC THEN SUBGOAL_THEN `v = 0` ASSUME_TAC THENL
     [ALL_TAC; ASM_MESON_TAC[]] THEN
    UNDISCH_TAC `ARM_REG t 0 = 0` THEN
    ASM_REWRITE_TAC[arm_def "ARM_REG"] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `v:num`] o check (fun th ->
      can (find_term ((=) `MEM:num#num->(num#num)list->bool`))
          (concl th))) THEN
    REWRITE_TAC[MEM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The safety theorem for the rule, and what its result means.               *)
(* ------------------------------------------------------------------------- *)

let CART_SAFE = prove
 (`!code data (u:(A->bool)#(A->A->bool)#(A->A->A)->bool).
     code = cartwheel_code /\ LENGTH data <= 200000 /\
     ALL (\w. w < 18446744073709551616) data /\ CART_DATA u data
     ==> !c b. ARM_PLACE code 345536 c b
               ==> !s s'. ARM_INITIAL code c
                            [9,b; 10,b + 8 * 345536; 30,0]
                            data b 345536 s /\
                          ARM_STEPS code c b 345536 s s'
                          ==> ARM_HALTED code c s' \/
                              ?s''. ARM_STEP code c b 345536 s' s''`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`code:num list`; `c:num`; `b:num`; `s:astate`;
    `data:num list`; `u:(A->bool)#(A->A->bool)#(A->A->A)->bool`]
    CART_RUN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:astate` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ARM_STEPS code c b 345536 s' t` MP_TAC THENL
   [ASM_MESON_TAC[RUN_UNIQUE]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN ASM_MESON_TAC[]);;

let CART_RESULT = prove
 (`!code data (u:(A->bool)#(A->A->bool)#(A->A->A)->bool) c b lo.
     (code = cartwheel_code /\ LENGTH data <= 200000 /\
      ALL (\w. w < 18446744073709551616) data /\ CART_DATA u data) /\
     ARM_PLACE code 345536 c b /\
     (?s s'. ARM_INITIAL code c [9,b; 10,b + 8 * 345536; 30,0]
               data b 345536 s /\
             ARM_STEPS code c b 345536 s s' /\
             ARM_HALTED code c s' /\ ARM_REGS s' [0,0] /\
             ARM_MEM s' lo = LENGTH ([]:num list) /\
             ARM_WORDS s' (lo + 8) [])
     ==> DONE_BELOW u 13`,
  REWRITE_TAC[arm_def "ARM_REGS"] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`code:num list`; `c:num`; `b:num`; `s:astate`;
    `data:num list`; `u:(A->bool)#(A->A->bool)#(A->A->A)->bool`]
    CART_RUN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:astate` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ARM_STEPS code c b 345536 s' t` ASSUME_TAC THENL
   [ASM_MESON_TAC[RUN_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN `t:astate = s'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[RUN_HALTED]; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The run (about 11 seconds), and what it gives for a plane graph.          *)
(* ------------------------------------------------------------------------- *)

let CART_DATA_OK =
  let th = REWR_CONV CART_DATA (mk_comb
    (`CART_DATA (t:(A->bool)#(A->A->bool)#(A->A->A)->bool)`,cw_list)) in
  let vs,body = strip_forall (rand(concl th)) in
  let suf,zero = CONJ_PAIR (ASSUME (lhand body)) in
  let main = PART_MATCH (rand o rand) MAIN_DATA (rand body) in
  let main = List.fold_left (fun th _ ->
    MP th (if aconv (lhand(concl th)) (concl suf) then suf else zero))
    main [1;2] in
  EQ_MP (SYM th) (GENL vs (DISCH (lhand body) main));;

let CART_READY =
  let le = `(<=):num->num->bool` and top = `200000` in
  let small = TRANS (AP_THM (AP_TERM le cw_len) top)
                (NUM_LE_CONV (mk_binop le (rand(concl cw_len)) top)) in
  end_itlist CONJ [SYM cartwheel_code; EQT_ELIM small; WORDS_SMALL cw_list;
                   CART_DATA_OK];;

let CART_SPEC th =
  SPECL [rand(concl cartwheel_code); cw_list;
         `t:(A->bool)#(A->A->bool)#(A->A->A)->bool`] th;;

let CART_COMPUTED =
  ARM_COMPUTE (MP (CART_SPEC CART_SAFE) CART_READY)
    `[0]` `b + 8 * 280000`;;

let CART_DONE =
  let ini = lhand(snd(strip_exists(concl CART_COMPUTED))) in
  let args = snd(strip_comb ini) in
  let c = el 1 args and b = el 4 args in
  let lo = vsubst [b,`b:num`] `b + 8 * 280000` in
  let th = SPECL [c; b; lo] (CART_SPEC CART_RESULT) in
  let place = lhand(rand(lhand(concl th))) in
  let ok = prove(subst [`cartwheel_code`,rand(concl cartwheel_code)] place,
    REWRITE_TAC[arm_def "ARM_PLACE";
      PROVE_HYP (REFL `cartwheel_code`)
        (INST [`cartwheel_code`,`code:num list`] CART_LENGTH)] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let app = rator(rator(rator(rator place))) in
  let eq = AP_THM (AP_THM (AP_THM (AP_TERM app cartwheel_code)
                                  `345536`) c) b in
  MP th (CONJ CART_READY (CONJ (EQ_MP eq ok) CART_COMPUTED));;

let CART_SETTLED = MATCH_MP ALL_SETTLED CART_DONE;;

(* (4.4) *)

let NEAR_POSITIVE =
  let settled = CART_SETTLED in
  let lem = prove
   (`(!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n.
        WHEEL_AT G w v n ==> SETTLED G w)
     ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
           TIGHT G /\ ADJ G w v /\ (!x. x IN VERT G ==> 5 <= DEG G x) /\
           w IN VERT G /\ &0 < CHARGE G w ==> NEARBY G w`,
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `SETTLED G (w:A)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `v:A` THEN
      ASM_CASES_TAC `DEG G (w:A) < 12` THENL
       [EXISTS_TAC `DEG G (w:A)`; EXISTS_TAC `12`] THEN
      ASM_REWRITE_TAC[WHEEL_AT] THEN ASM_SIMP_TAC[] THEN
      ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;
      REWRITE_TAC[SETTLED] THEN
      UNDISCH_TAC `&0 < CHARGE G (w:A)` THEN
      MATCH_MP_TAC(TAUT `(p ==> ~r) ==> p ==> q \/ r ==> q`) THEN
      INT_ARITH_TAC]) in
  MATCH_MP lem settled;;

if hyp NEAR_POSITIVE <> [`ARM_COMPUTATION`] ||
   frees (concl NEAR_POSITIVE) <> []
then failwith "NEAR_POSITIVE: other hypotheses";;

type_invention_error := false;;
