(* ========================================================================= *)
(* check, the hot loop of the reducibility program, which is written by hand *)
(* in assembly (machine/aarch64/check.s), and codes, which is compiled from  *)
(* C: both make the codes of a record in the scratch memory from 102500 on.  *)
(*                                                                           *)
(*   CHECK: the result is 1 if the entries of the table for all codes of the *)
(*   record are nonzero, and 0 otherwise.                                    *)
(*   CODES_WP: the number of codes, with the codes in the scratch memory.    *)
(* ========================================================================= *)

needs "wp.ml";;

(* the table has a place for every code, 1048576 in the middle              *)

let SLOT = new_definition
 `SLOT (e:int) = num_of_int (&1048576 + e)`;;

let SLOT_INT = prove
 (`!e. CODE_OK e ==> &(SLOT e) = &1048576 + e`,
  REWRITE_TAC[CODE_OK; SLOT] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC INT_OF_NUM_OF_INT THEN ASM_INT_ARITH_TAC);;

let SLOT_BOUNDS = prove
 (`!e. CODE_OK e ==> 251415 <= SLOT e /\ SLOT e < 1845738`,
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(MP_TAC o MATCH_MP SLOT_INT) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[CODE_OK; GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_LT] THEN
  INT_ARITH_TAC);;

let WADD_SLOT = prove
 (`!e. CODE_OK e ==> WADD (IW e) 1048576 = SLOT e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1048576 = IW (&1048576)` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IW_NUM THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IW_WADD; INT_ARITH `e + &1048576:int = &1048576 + e`] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SLOT_INT) THEN
  MATCH_MP_TAC IW_NUM THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN ARITH_TAC);;

(* the codes L in the scratch memory, which only has changed                 *)

let SCRATCH = new_definition
 `SCRATCH A0 (A:num->num) <=>
    !i. ~(102500 <= i /\ i < 102628) ==> A i = A0 i`;;

let CODES_AT = new_definition
 `CODES_AT A0 A L <=>
    (!k. k < LENGTH L ==> A (102500 + k) = IW (EL k L)) /\ SCRATCH A0 A`;;

let CODES_AT_ADD = prove
 (`!A0 A L e m. CODES_AT A0 A L /\ LENGTH L = m /\ m < 64
                ==> CODES_AT A0 (UPD A (102500 + m) (IW e)) (APPEND L [e])`,
  REWRITE_TAC[CODES_AT; SCRATCH; LENGTH_APPEND; LENGTH; ARITH] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[UPD] THENL
   [REWRITE_TAC[EQ_ADD_LCANCEL; EL_APPEND] THEN
    ASM_CASES_TAC `k:num = m` THENL
     [ASM_REWRITE_TAC[LT_REFL; SUB_REFL; EL; HD]; ALL_TAC] THEN
    SUBGOAL_THEN `k < LENGTH (L:int list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

let MAP_SNOC = prove
 (`!f:A->B l x. APPEND k (MAP f (APPEND l [x])) =
                APPEND (APPEND k (MAP f l)) [f x]`,
  REWRITE_TAC[MAP_APPEND; MAP; APPEND_ASSOC]);;

(* one step of the inner loops: x is the code that is read, e the new one    *)

let INNER_FACTS = prove
 (`!A0 B L L1 x L2 c.
     APPEND L1 (CONS x L2) = L /\ LENGTH L <= 32 /\
     ALL CODE_OK (MAP (\e. e - c) L) /\
     CODES_AT A0 B (APPEND L (MAP (\e. e - c) L1))
     ==> B (102500 + LENGTH L1) = IW x /\ CODE_OK (x - c) /\
         LENGTH L1 < LENGTH L /\
         CODES_AT A0 (UPD B (102500 + LENGTH L + LENGTH L1) (IW (x - c)))
                  (APPEND L (MAP (\e. e - c) (APPEND L1 [x])))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `LENGTH (L1:int list) < LENGTH (L:int list)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [CODES_AT]) THEN
    DISCH_THEN(MP_TAC o SPEC `LENGTH (L1:int list)`) THEN ANTS_TAC THENL
     [REWRITE_TAC[LENGTH_APPEND] THEN ASM_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN ONCE_REWRITE_TAC[EL_APPEND] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EL_APPEND; LT_REFL; SUB_REFL; EL; HD];
    UNDISCH_TAC `ALL CODE_OK (MAP (\e. e - c) L)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP ALL_MAP_SPLIT) THEN
    REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    REWRITE_TAC[MAP_SNOC] THEN MATCH_MP_TAC CODES_AT_ADD THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP] THEN ASM_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* check.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LIVES = new_definition
 `LIVES (A:num->num) L <=> ALL (\e. ~(A (SLOT e) = 0)) L`;;

let LIVE_SAME = prove
 (`!A0 A L e. CODES_AT A0 A L /\ CODE_OK e ==> A (SLOT e) = A0 (SLOT e)`,
  REWRITE_TAC[CODES_AT; SCRATCH] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN ARITH_TAC);;

let CHECK_23 = prove
 (`!A0 A L c x0.
     CODES_AT A0 A L /\ 0 < LENGTH L /\ LENGTH L <= 32 /\
     ALL CODE_OK (MAP (\e. e - c) L)
     ==> WP (SUMP (\(B,y0). y0 = x0 /\
                            CODES_AT A0 B (APPEND L (MAP (\e. e - c) L)) /\
                            LIVES A0 (MAP (\e. e - c) L))
                  (\B. SCRATCH A0 B /\ ~LIVES A0 (MAP (\e. e - c) L)))
            (check_23 (IW c) (LENGTH L) (102500 + LENGTH L) (A,x0,102500))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef check_defs "check_23"] THEN
  MP_TAC(ISPECL
   [`\(B,y0:num,p). y0 = x0 /\ ?L1 L2. APPEND L1 L2 = L /\ ~(L2 = []) /\
        p = 102500 + LENGTH L1 /\ LIVES A0 (MAP (\e. e - c) L1) /\
        CODES_AT A0 B (APPEND L (MAP (\e. e - c) L1))`;
    `\(B:num->num,y0:num,p). (102500 + LENGTH (L:int list)) - p`;
    `SUMP (\(B,y0:num). y0 = x0 /\
                        CODES_AT A0 B (APPEND L (MAP (\e. e - c) L)) /\
                        LIVES A0 (MAP (\e. e - c) L))
          (\B. SCRATCH A0 B /\ ~LIVES A0 (MAP (\e. e - c) L))`;
    `check_23_body (IW c) (LENGTH (L:int list)) (102500 + LENGTH L)`]
   ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`[]:int list`; `L:int list`] THEN
    ASM_REWRITE_TAC[APPEND; LENGTH; MAP; APPEND_NIL; LIVES; ALL;
                    ADD_CLAUSES] THEN
    DISCH_THEN SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[LENGTH]) THEN
    ASM_ARITH_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `y0:num`; `p:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (X_CHOOSE_THEN `L1:int list`
    (X_CHOOSE_THEN `L2:int list` MP_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `L3:int list`
    SUBST_ALL_TAC) o MATCH_MP (MESON[list_CASES]
      `~(l:A list = []) ==> ?h t. l = CONS h t`)) THEN
  MP_TAC(SPECL [`A0:num->num`; `B:num->num`; `L:int list`; `L1:int list`;
    `x:int`; `L3:int list`; `c:int`] INNER_FACTS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ABBREV_TAC `e:int = x - c` THEN STRIP_TAC THEN
  SUBGOAL_THEN `APPEND (APPEND L1 [x:int]) L3 = L` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (SLOT e) = A0 (SLOT e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[LIVE_SAME]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
  UNDISCH_THEN `p = 102500 + LENGTH (L1:int list)` SUBST_ALL_TAC THEN
  REWRITE_TAC[sdef check_defs "check_23_body"] THEN RUN_TAC THEN
  ASM_REWRITE_TAC[IW_WSUB] THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[WADD_SLOT] THEN RUN_TAC THEN
  SUBGOAL_THEN `LIVES A0 (MAP (\e. e - c) (APPEND L1 [x])) <=>
                ~((A0:num->num) (SLOT e) = 0)` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[LIVES]) THEN
    ASM_REWRITE_TAC[LIVES; MAP_APPEND; ALL_APPEND; MAP; ALL]; ALL_TAC] THEN
  ASM_CASES_TAC `(A0:num->num) (SLOT e) = 0` THENL
   [ASM_REWRITE_TAC[WP; SUMP] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[CODES_AT]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `APPEND (APPEND L1 [x:int]) L3 = L`
      then GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [SYM th]
      else failwith "") THEN
    ONCE_REWRITE_TAC[MAP_APPEND] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LIVES]) THEN
    REWRITE_TAC[LIVES; ALL_APPEND] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `LENGTH L + 102500 + LENGTH L1 =
                102500 + LENGTH (L:int list) + LENGTH (L1:int list)`
  ASSUME_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  RUN_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN RUN_TAC THEN
  ABBREV_TAC `C = UPD B (102500 + LENGTH (L:int list) + LENGTH (L1:int list))
                      (IW e)` THEN
  ASM_CASES_TAC `L3:int list = []` THENL
   [SUBGOAL_THEN `APPEND L1 [x:int] = L` (LABEL_TAC "whole") THENL
     [ASM_MESON_TAC[APPEND_NIL]; ALL_TAC] THEN
    SUBGOAL_THEN `LENGTH (L:int list) = LENGTH (L1:int list) + 1`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH]; ALL_TAC] THEN
    RUN_TAC THEN REWRITE_TAC[SUMP] THEN BETAS_TAC THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `LENGTH (L:int list) = LENGTH (L1:int list) + 1`)) THEN
    USE_THEN "whole" (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (L1:int list) + 1 < LENGTH (L:int list)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~(L3:int list = [])` THEN REWRITE_TAC[GSYM LENGTH_EQ_NIL] THEN
    FIRST_X_ASSUM(fun th ->
      if concl th = `APPEND (APPEND L1 [x:int]) L3 = L`
      then GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV) [SYM th]
      else failwith "") THEN
    REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  RUN_TAC THEN REWRITE_TAC[SUMP] THEN BETAS_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
  MAP_EVERY EXISTS_TAC [`APPEND L1 [x:int]`; `L3:int list`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* a record at e: its codes L (all sums) and whether it marks both ways      *)

let REC = new_definition
 `REC (A:num->num) e L on <=>
    ?col ch k. k <= 7 /\ on <= 1 /\ A e = k + 16 * on /\ A (e + 1) = IW col /\
               (!h. 2 <= h /\ h <= k ==> A (e + h) = IW (ch h)) /\
               L = CODES col ch (k - 1) /\ ALL CODE_OK L /\
               10000000 <= e /\ e <= 34999900`;;

let WAND_TABLE = end_itlist CONJ (map (fun x ->
  (REWRITE_CONV[WAND] THENC ARM_EVAL_CONV)
    (list_mk_comb(`WAND`,[mk_small_numeral x; `15`])))
  (0--31));;

let HEADER = prove
 (`!k on. k <= 7 /\ on <= 1
          ==> WAND (k + 16 * on) 15 = k /\ (k + 16 * on) DIV 16 = on`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `k <= 7 <=> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/
    k = 4 \/ k = 5 \/ k = 6 \/ k = 7`; ARITH_RULE `n <= 1 <=> n = 0 \/ n = 1`]
  THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WAND_TABLE]);;

(* one more choice doubles the codes                                         *)

let CODES_STEP = prove
 (`!col ch k j. j < k - 1 /\ k <= 7 /\ ALL CODE_OK (CODES col ch (k - 1))
     ==> LENGTH (CODES col ch j) = 2 EXP j /\ 0 < 2 EXP j /\ 2 EXP j <= 32 /\
         ALL CODE_OK (MAP (\e. e - ch (j + 2)) (CODES col ch j)) /\
         CODES col ch (j + 1) =
         APPEND (CODES col ch j) (MAP (\e. e - ch (j + 2)) (CODES col ch j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[LENGTH_CODES; EXP_LT_0; ARITH_EQ; GSYM ADD1; CODES] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `2 EXP j <= 2 EXP 5` MP_TAC THENL
     [REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`CODE_OK`; `col:int`; `ch:num->int`; `SUC j`; `k - 1`]
    CODES_PREFIX) THEN
  ASM_REWRITE_TAC[CODES; ALL_APPEND; LE_SUC_LT] THEN SIMP_TAC[]);;

let CODES_AT_NEXT = prove
 (`!A0 A L n. CODES_AT A0 A L /\ 10000000 <= n
                ==> A n = A0 n`,
  REWRITE_TAC[CODES_AT; SCRATCH] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let CHECK_34 = prove
 (`!A0 A col ch k e.
     k <= 7 /\ 10000000 <= e /\ e <= 34999900 /\
     (!h. 2 <= h /\ h <= k ==> A0 (e + h) = IW (ch h)) /\
     ALL CODE_OK (CODES col ch (k - 1)) /\
     CODES_AT A0 A [col] /\ LIVES A0 [col]
     ==> WP (SUMP (\B. SCRATCH A0 B /\ LIVES A0 (CODES col ch (k - 1)))
                  (\B. SCRATCH A0 B /\ ~LIVES A0 (CODES col ch (k - 1))))
            (check_34 (k + e) (A,e + 2,1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef check_defs "check_34"] THEN
  MP_TAC(ISPECL
   [`\(B,p,n). ?j. j <= k - 1 /\ p = e + 2 + j /\ n = 2 EXP j /\
        CODES_AT A0 B (CODES col ch j) /\ LIVES A0 (CODES col ch j)`;
    `\(B:num->num,p:num,n:num). (e + 10) - p`;
    `SUMP (\B. SCRATCH A0 B /\ LIVES A0 (CODES col ch (k - 1)))
          (\B. SCRATCH A0 B /\ ~LIVES A0 (CODES col ch (k - 1)))`;
    `check_34_body (k + e)`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[CODES; LE_0; ADD_CLAUSES; EXP]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `p:num`; `n:num`] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
      STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[sdef check_defs "check_34_body"] THEN
  ASM_CASES_TAC `j < k - 1` THENL
   [ALL_TAC;
    SUBGOAL_THEN `j = k - 1` SUBST_ALL_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    RUN_TAC THEN ASM_REWRITE_TAC[SUMP] THEN ASM_MESON_TAC[CODES_AT]] THEN
  MP_TAC(SPECL [`col:int`; `ch:num->int`; `k:num`; `j:num`] CODES_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) (e + 2 + j) = IW (ch (j + 2))` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A0:num->num) (e + 2 + j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CODES_AT_NEXT THEN
      EXISTS_TAC `CODES col ch j` THEN ASM_REWRITE_TAC[] THEN NARITH_TAC;
      REWRITE_TAC[ARITH_RULE `2 + j = j + 2`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC]; ALL_TAC] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[] THEN RUN_TAC THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A0:num->num`; `B:num->num`; `CODES col ch j`;
    `(ch:num->int) (j + 2)`; `e + 2 + j`] CHECK_23) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `102500 + n = n + 102500`] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_IMP_FORALL_THM] (MESON[WP_MONO]
    `(!x. p x ==> q x) ==> WP (p:V->bool) r ==> WP q r`)) THEN
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[FORALL_PAIR_THM; SUMP; SUMCASE] THEN BETAS_TAC THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`C:num->num`; `y:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
    RUN_TAC THEN REWRITE_TAC[SUMP] THEN BETAS_TAC THEN
    CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
    EXISTS_TAC `j + 1` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM ADD1; EXP] THEN
    REPEAT CONJ_TAC THEN TRY NARITH_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LIVES]) THEN
    ASM_REWRITE_TAC[LIVES; CODES; ALL_APPEND];
    X_GEN_TAC `C:num->num` THEN STRIP_TAC THEN
    RUN_TAC THEN REWRITE_TAC[SUMP] THEN BETAS_TAC THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC
     `~LIVES A0 (MAP (\e. e - ch (j + 2)) (CODES col ch j))` THEN
    MP_TAC(ISPECL [`\e. ~((A0:num->num) (SLOT e) = 0)`; `col:int`;
      `ch:num->int`; `SUC j`; `k - 1`] CODES_PREFIX) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LIVES]) THEN
    ASM_REWRITE_TAC[CODES; ALL_APPEND; LE_SUC_LT; LIVES] THEN
    SIMP_TAC[]]);;

let CHECK = prove
 (`!A e L on. REC A e L on
     ==> WP (\(B,v). SCRATCH A B /\ (~(v = 0) <=> LIVES A L)) (check A e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`CODE_OK`; `col:int`; `ch:num->int`; `0`; `k - 1`]
    CODES_PREFIX) THEN
  UNDISCH_THEN `L = CODES col ch (k - 1)` SUBST_ALL_TAC THEN
  ASM_REWRITE_TAC[LE_0; CODES; ALL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\e. ~((A:num->num) (SLOT e) = 0)`; `col:int`;
    `ch:num->int`; `0`; `k - 1`] CODES_PREFIX) THEN
  REWRITE_TAC[LE_0; CODES; ALL; GSYM LIVES] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
  REWRITE_TAC[sdef check_defs "check"] THEN RUN_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[WADD_SLOT] THEN RUN_TAC THEN
  ASM_CASES_TAC `(A:num->num) (SLOT col) = 0` THENL
   [ASM_REWRITE_TAC[WP; SCRATCH] THEN BETAS_TAC THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN UNDISCH_TAC `(A:num->num) (SLOT col) = 0` THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[LIVES; ALL]; ALL_TAC] THEN
  ASM_SIMP_TAC[HEADER] THEN RUN_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `UPD A 102500 (IW col)`; `col:int`;
    `ch:num->int`; `k:num`; `e:num`] CHECK_34) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REWRITE_TAC[LIVES; ALL] THEN
    MP_TAC(SPECL [`A:num->num`; `A:num->num`; `[]:int list`; `col:int`; `0`]
      CODES_AT_ADD) THEN
    REWRITE_TAC[APPEND; LENGTH; ADD_CLAUSES] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[CODES_AT; LENGTH; LT; SCRATCH] THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[WP_MONO]
    `(!x. p x ==> q x) ==> WP (p:V->bool) r ==> WP q r`) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[SUMP; SUMCASE; WP] THEN
  BETAS_TAC THEN REWRITE_TAC[ARITH_EQ]);;

(* ------------------------------------------------------------------------- *)
(* codes.                                                                    *)
(* ------------------------------------------------------------------------- *)

let CODES_22 = prove
 (`!A0 A L c n.
     CODES_AT A0 A L /\ LENGTH L = n /\ n <= 32
     ==> WP (\B. CODES_AT A0 B (APPEND L (MAP (\e. e - c) L)))
            (codes_22 (IW c) n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef codes_defs "codes_22"] THEN
  MP_TAC(ISPECL [`codes_22_body (IW c) n`; `102500 + n`; `n:num`;
    `A:num->num`; `\k. IW (EL k L - c)`] FILL_WP) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[sdef codes_defs "codes_22_body"; LT_REFL] THEN
    MAP_EVERY X_GEN_TAC [`B:num->num`; `k:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(B:num->num) (k + 102500) = IW (EL k L)` ASSUME_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (102500 + k)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[ARITH_RULE `k + 102500 = 102500 + k`] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
        RULE_ASSUM_TAC(REWRITE_RULE[CODES_AT]) THEN
        ASM_MESON_TAC[]]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    CONV_ASM W_CONV THEN CONV_ASM (fun ths -> ONCE_DEPTH_CONV(decide ths)) THEN
    ASM_REWRITE_TAC[IW_WSUB] THEN REPEAT AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CODES_AT; SCRATCH]) THEN
  REWRITE_TAC[CODES_AT; SCRATCH; LENGTH_APPEND; LENGTH_MAP] THEN
  ASM_REWRITE_TAC[EL_APPEND] THEN CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (102500 + k)` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_MESON_TAC[]];
      SUBGOAL_THEN `k - n < n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `102500 + k = (102500 + n) + (k - n)` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[EL_MAP]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) i` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

let CODES_WP = prove
 (`!A e L on. REC A e L on
     ==> WP (\(B,n). n = LENGTH L /\ n <= 64 /\ CODES_AT A B L) (codes A e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REC] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef codes_defs "codes"] THEN RUN_TAC THEN
  ASM_SIMP_TAC[HEADER] THEN REWRITE_TAC[WP_OBIND] THEN
  REWRITE_TAC[sdef codes_defs "codes_27"] THEN
  MP_TAC(ISPECL
   [`\(B,x0:num,n,h). x0 = e /\ ?j. j <= k - 1 /\ h = 2 + j /\ n = 2 EXP j /\
        CODES_AT A B (CODES col ch j)`;
    `\(B:num->num,x0:num,n:num,h:num). 10 - h`;
    `\(B,n). n = LENGTH (L:int list) /\ n <= 64 /\ CODES_AT A B L`;
    `codes_27_body k`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `UPD A 102500 (IW col),e:num,1,2`) THEN
    BETAS_TAC THEN ANTS_TAC THENL
     [REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
      REWRITE_TAC[CODES; LE_0; ADD_CLAUSES; EXP] THEN
      MP_TAC(SPECL [`A:num->num`; `A:num->num`; `[]:int list`; `col:int`;
        `0`] CODES_AT_ADD) THEN
      REWRITE_TAC[APPEND; LENGTH; ADD_CLAUSES] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[CODES_AT; LENGTH; LT; SCRATCH] THEN ARITH_TAC;
      DISCH_THEN WP_USE_TAC THEN REWRITE_TAC[WP] THEN BETAS_TAC THEN
      FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
        lhand (concl th) = `L:int list`)) THEN REWRITE_TAC[]]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `x0:num`; `n:num`; `h:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (X_CHOOSE_THEN `j:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
      (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))))) THEN
  REWRITE_TAC[sdef codes_defs "codes_27_body"] THEN
  UNDISCH_THEN `L = CODES col ch (k - 1)` SUBST_ALL_TAC THEN
  ASM_CASES_TAC `j < k - 1` THENL
   [ALL_TAC;
    SUBGOAL_THEN `j = k - 1` SUBST_ALL_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    RUN_TAC THEN ASM_REWRITE_TAC[SUMP] THEN BETAS_TAC THEN
    ASM_REWRITE_TAC[LENGTH_CODES] THEN
    SUBGOAL_THEN `2 EXP (k - 1) <= 2 EXP 6` MP_TAC THENL
     [REWRITE_TAC[LE_EXP; ARITH] THEN NARITH_TAC;
      CONV_TAC NUM_REDUCE_CONV]] THEN
  MP_TAC(SPECL [`col:int`; `ch:num->int`; `k:num`; `j:num`] CODES_STEP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) (e + 2 + j) = IW (ch (j + 2))` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (e + 2 + j)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CODES_AT_NEXT THEN
      EXISTS_TAC `CODES col ch j` THEN ASM_REWRITE_TAC[] THEN NARITH_TAC;
      REWRITE_TAC[ARITH_RULE `2 + j = j + 2`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC]; ALL_TAC] THEN
  RUN_TAC THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN RUN_TAC THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `B:num->num`; `CODES col ch j`;
    `(ch:num->int) (j + 2)`; `2 EXP j`] CODES_22) THEN
  ASM_REWRITE_TAC[] THEN FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  DISCH_THEN WP_USE_TAC THEN X_GEN_TAC `C:num->num` THEN DISCH_TAC THEN
  RUN_TAC THEN REWRITE_TAC[SUMP] THEN BETAS_TAC THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
  EXISTS_TAC `j + 1` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM ADD1; EXP] THEN
  REPEAT CONJ_TAC THEN TRY NARITH_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ADD1]) THEN ASM_REWRITE_TAC[]);;
