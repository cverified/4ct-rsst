(* ========================================================================= *)
(* What the functions of the reducibility program port/src/verified.c do:    *)
(* specifications of the functions that the decompiler made (program.ml):    *)
(* colourings, emit, matchings and main; check, count, sweep and reduce are  *)
(* in check.ml and sweep.ml, and WP and RUN_TAC in wp.ml.                    *)
(* ========================================================================= *)

needs "sweep.ml";;
needs "rsst.ml";;
needs "codes.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The powers of 3, and copying.                                             *)
(* ------------------------------------------------------------------------- *)

let POWERS = new_definition
 `POWERS (A:num->num) <=> !i. i < 15 ==> A (100500 + i) = 3 EXP i`;;

let MAIN_24 = prove
 (`!A. A 100500 = 1
       ==> WP (\A'. POWERS A' /\
                    !i. i < 100500 \/ 100515 <= i ==> A' i = A i)
              (main_24 (A,1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef main_defs "main_24"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,k). 1 <= k /\ k <= 15 /\
       (!i. i < k ==> B (100500 + i) = 3 EXP i) /\
       (!i. i < 100500 \/ 100515 <= i ==> B i = A i)`;
    `\(B:num->num,k). 15 - k`;
    `\A':num->num. POWERS A' /\
                   !i. i < 100500 \/ 100515 <= i ==> A' i = A i`;
    `main_24_body`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ARITH; ARITH_RULE `i < 1 <=> i = 0`] THEN
    SIMP_TAC[ADD_CLAUSES; EXP] THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `k:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef main_defs "main_24_body"] THEN
  ASM_CASES_TAC `k < 15` THENL
   [ALL_TAC; RUN_TAC THEN ASM_REWRITE_TAC[POWERS] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NPROVE_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (k + 100499) = 3 EXP (k - 1) /\
                3 EXP (k - 1) <= 3 EXP 13`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `k + 100499 = 100500 + (k - 1)` SUBST1_TAC THENL
       [NARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC];
      REWRITE_TAC[LE_EXP; ARITH] THEN NARITH_TAC]; ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_EXP_CONV)) THEN
  RUN_TAC THEN
  REPEAT CONJ_TAC THENL
   [NPROVE_TAC; NPROVE_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    ASM_CASES_TAC `i:num = k` THENL
     [ASM_REWRITE_TAC[ADD_SYM] THEN
      SUBGOAL_THEN `k = SUC (k - 1)`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
       [NARITH_TAC; REWRITE_TAC[EXP] THEN ARITH_TAC];
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    NPROVE_TAC]);;

let COPY = prove
 (`!A x y n.
     x + n <= 35000000 /\ y + n <= 35000000 /\
     (x + n <= y \/ y + n <= x)
     ==> WP (\(B,v). (!i. i < n ==> B (x + i) = A (y + i)) /\
                     (!i. i < x \/ x + n <= i ==> B i = A i))
            (copy A x y n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[sdef copy_defs "copy"; sdef copy_defs "copy_7"; WP_OBIND] THEN
  (MP_TAC(ISPECL
   [`\(B,x',k). x' = x /\ k <= n /\
        (!i. i < k ==> B (x + i) = (A:num->num) (y + i)) /\
        (!i. i < x \/ x + n <= i ==> B i = A i)`;
    `\(B:num->num,x':num,k). n - k:num`;
    `\B. (!i. i < n ==> B (x + i) = A (y + i)) /\
         (!i. i < x \/ x + n <= i ==> B i = (A:num->num) i)`;
    `copy_7_body y n`] ITER_WP) THEN
   ANTS_TAC THENL
    [ALL_TAC;
     DISCH_THEN(MP_TAC o SPEC `A:num->num,x:num,0`) THEN BETAS_TAC THEN
     REWRITE_TAC[LE_0; LT] THEN DISCH_THEN WP_USE_TAC THEN
     REPEAT STRIP_TAC THEN REWRITE_TAC[WP] THEN BETAS_TAC THEN
     ASM_REWRITE_TAC[]]) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `x':num`; `k:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[sdef copy_defs "copy_7_body"] THEN
  ASM_CASES_TAC `k:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[LT_REFL; WP; SUMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `k < n:num` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `WADD x k = x + k /\ WADD y k = y + k /\
                WADD k 1 = k + 1 /\ x + k < 35065536 /\
                y + k < 35065536 /\ (B:num->num) (y + k) = A (y + k)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC WADD_SMALL) THEN
    TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN REPEAT CONJ_TAC THENL
   [NARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    NARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)
(* colourings: bits.                                                         *)
(* ------------------------------------------------------------------------- *)

let WAND_255 = prove
 (`!x. WAND x 255 = x MOD 256`,
  GEN_TAC THEN REWRITE_TAC[WAND] THEN
  MP_TAC(SPECL [`8`; `64`; `x:num`] BITS_MASK) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* the colours of the program: 1, 2, 4 for 0, 1, -1 *)

let ISCOL = new_definition `ISCOL x <=> x = 1 \/ x = 2 \/ x = 4`;;

let CM = new_definition
 `CM x = if x = 1 then &0 else if x = 2 then &1 else -- &1:int`;;

let COL_TABLE = end_itlist CONJ (map (fun (x,v) ->
  (REWRITE_CONV[WAND] THENC ARM_EVAL_CONV)
    (list_mk_comb(`WAND`,[mk_small_numeral x; mk_small_numeral v])))
  (allpairs (fun x v -> x,v) [1;2;4] (0--7)));;

let COL_BITS = prove
 (`!x y. ISCOL x /\ ISCOL y
         ==> (WAND x y = 0 <=> ~(x = y)) /\ (WAND x (7 - y) = 0 <=> x = y) /\
             WAND x 0 = 0 /\ (WAND x 4 = 0 <=> ~(x = 4)) /\
             (WAND x 6 = 0 <=> x = 1)`,
  REWRITE_TAC[ISCOL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[COL_TABLE] THEN CONV_TAC NUM_REDUCE_CONV);;

let CM_COLOUR = prove
 (`!x. COLOUR (CM x)`,
  GEN_TAC THEN REWRITE_TAC[CM; COLOUR] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[]);;

let CM_NEXT = prove
 (`!d t. ISCOL d /\ ISCOL t
         ==> (d = (if t = 4 then 1 else t * 2) <=> CM d = CNEXT (CM t)) /\
             (d = t <=> CM d = CM t)`,
  REWRITE_TAC[ISCOL] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[CM; CNEXT] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

(* the restriction to the ring, and its index *)

let RCOL = new_definition
 `RCOL r (d:num->num) = \i. if i < r then CM (d i) else &0:int`;;

let RCOL_RING = prove
 (`!r d. RCOL r d IN RING_COLOURINGS r`,
  REWRITE_TAC[RING_COLOUR; RCOL] THEN REPEAT GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[CM_COLOUR]);;

let IW_POW = prove
 (`!i. i < 15 ==> IW (&3 pow i) = 3 EXP i`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[INT_OF_NUM_POW] THEN
  MATCH_MP_TAC IW_NUM THEN
  SUBGOAL_THEN `3 EXP i <= 3 EXP 14` MP_TAC THENL
   [REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let COLOURINGS_94 = prove
 (`!A r t.
     r <= 14 /\ POWERS A /\ ISCOL t /\
     (!i. i < r ==> ISCOL (A (101500 + i)))
     ==> WP (\s. s = IW (VAL r (\i. SH (CM t) (CM (A (101500 + i))))))
            (colourings_94 A r t (if t = 4 then 1 else t * 2) (0,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef colourings_defs "colourings_94"] THEN
  MP_TAC(ISPECL
   [`\(i,s). i <= r /\
             s = IW (VAL i (\i. SH (CM t) (CM (A (101500 + i)))))`;
    `\(i:num,s:num). r - i`;
    `\s. s = IW (VAL r (\i. SH (CM t) (CM (A (101500 + i)))))`;
    `colourings_94_body A r t (if t = 4 then 1 else t * 2)`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN
    REWRITE_TAC[LE_0; VAL] THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC IW_NUM THEN ARITH_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `s:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  REWRITE_TAC[sdef colourings_defs "colourings_94_body"] THEN
  ASM_CASES_TAC `i:num = r` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN RUN_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `i:num < r /\ i < 15` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `v = VAL i (\i. SH (CM t) (CM (A (101500 + i))))` THEN
  SUBGOAL_THEN `(A:num->num) (i + 100500) = IW (&3 pow i)` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[IW_POW] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[POWERS]) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `d = (A:num->num) (101500 + i)` THEN
  SUBGOAL_THEN `ISCOL d /\ (A:num->num) (i + 101500) = d`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ADD_SYM]; ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `t:num`] CM_NEXT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN RUN_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `VAL (i + 1) (\i. SH (CM t) (CM (A (101500 + i)))) =
                v + SH (CM t) (CM d) * &3 pow i` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ADD1; VAL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(CM t = CNEXT (CM t))` ASSUME_TAC THENL
   [MP_TAC(SPEC `t:num` CM_COLOUR) THEN REWRITE_TAC[COLOUR; CNEXT] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
    ALL_TAC] THEN
  ASM_CASES_TAC `CM d = CNEXT (CM t)` THENL
   [ASM_REWRITE_TAC[] THEN RUN_TAC THEN ASM_REWRITE_TAC[IW_WADD] THEN
    ASM_REWRITE_TAC[SH] THEN
    REPEAT CONJ_TAC THENL [NARITH_TAC; AP_TERM_TAC; NARITH_TAC] THEN
    INT_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `CM d = CM t` THENL
   [ASM_REWRITE_TAC[] THEN RUN_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[SH] THEN
    REPEAT CONJ_TAC THENL [NARITH_TAC; AP_TERM_TAC; NARITH_TAC] THEN
    INT_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN RUN_TAC THEN ASM_REWRITE_TAC[IW_WSUB] THEN
    ASM_REWRITE_TAC[SH] THEN
    REPEAT CONJ_TAC THENL [NARITH_TAC; AP_TERM_TAC; NARITH_TAC] THEN
    INT_ARITH_TAC]);;

(* a complete colouring: its index, and what is done with it *)

let ISCOL_LE = prove
 (`!x. ISCOL x ==> 1 <= x /\ x <= 4`,
  REWRITE_TAC[ISCOL] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ARITH_TAC);;

let IDX_BOUND = prove
 (`!r c. 0 < r /\ r <= 14 ==> IDX r c < 797162`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`r:num`; `c:num->int`] IDX_LT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `3 EXP (r - 1) <= 3 EXP 13` MP_TAC THENL
   [REWRITE_TAC[LE_EXP; ARITH] THEN ASM_ARITH_TAC;
    CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC]);;

let ZEROAT = new_definition
 `ZEROAT (A:num->num) r d <=>
    ?e. CODE_OK e /\ num_of_int (abs e) = IDX r (RCOL r d) /\
        A (SLOT e) = 0`;;

let COLOURINGS_77 = prove
 (`!A t r mode j.
     0 < r /\ r <= 14 /\ POWERS A /\
     (!i. i < r ==> ISCOL (A (101500 + i)))
     ==> ?e. CODE_OK e /\
             num_of_int (abs e) = IDX r (RCOL r (\i. A (101500 + i))) /\
             colourings_77 A t r mode j (A (r + 101499))
               (if A (r + 101499) = 4 then 1 else A (r + 101499) * 2) =
             if mode = 0
             then SOME (INL (UPD (UPD (UPD A (SLOT e) 0) (SLOT (--e)) 0)
                               101500 (A 101500 * 2),t,j))
             else if A (SLOT e) = 0
             then SOME (INL (UPD A 101500 (A 101500 * 2),t,j))
             else SOME (INR (A,1))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[sdef colourings_defs "colourings_77"] THEN
  ABBREV_TAC `top = (A:num->num) (r + 101499)` THEN
  SUBGOAL_THEN `(A:num->num) (101500 + (r - 1)) = top` ASSUME_TAC THENL
   [EXPAND_TAC "top" THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ISCOL top` ASSUME_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `0 < r ==> r - 1 < r`]; ALL_TAC] THEN
  MP_TAC(SPECL [`A:num->num`; `r:num`; `top:num`] COLOURINGS_94) THEN
  ASM_REWRITE_TAC[WP_CASES] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (CONJUNCTS_THEN2 SUBST1_TAC
    SUBST1_TAC)) THEN
  ABBREV_TAC `v = VAL r (\i. SH (CM top) (CM (A (101500 + i))))` THEN
  EXISTS_TAC `v:int` THEN
  SUBGOAL_THEN `num_of_int (abs v) = IDX r (RCOL r (\i. A (101500 + i)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IDX] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "v" THEN
    MATCH_MP_TAC VAL_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[RCOL; ARITH_RULE `0 < r ==> r - 1 < r`]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `RCOL r (\i. A (101500 + i))`] IDX_BOUND) THEN
  FIRST_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CODE_OK v` ASSUME_TAC THENL
   [REWRITE_TAC[CODE_OK] THEN
    SUBGOAL_THEN `&(num_of_int (abs v)) <= &797161:int` MP_TAC THENL
     [REWRITE_TAC[INT_OF_NUM_LE] THEN ASM_ARITH_TAC;
      SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[OBIND] THEN BETAS_TAC THEN
  ASM_SIMP_TAC[WADD_SLOT; WSUB_SLOT] THEN
  MP_TAC(SPEC `v:int` SLOT_BOUNDS) THEN
  MP_TAC(SPEC `--v:int` SLOT_BOUNDS) THEN
  ASM_SIMP_TAC[CODE_OK_NEG] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ISCOL (A 101500)` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `0 < r`) o SPEC `0` o
      check (is_forall o concl)) THEN REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ISCOL_LE) THEN
  SUBGOAL_THEN `SLOT v < 35065536 /\ SLOT (--v) < 35065536 /\
                WMUL (A 101500) 2 = A 101500 * 2 /\
                UPD (UPD A (SLOT v) 0) (SLOT (--v)) 0 101500 = A 101500`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_ARITH_TAC; ASM_ARITH_TAC;
      MATCH_MP_TAC WMUL_SMALL THEN ASM_ARITH_TAC;
      REWRITE_TAC[UPD] THEN
      REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]])];
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The search.  A table T has m rows, of four bytes b each: 127 says         *)
(* nothing, b < m that edge j differs from edge b, 64 + k that it is equal   *)
(* to edge k (always b, k > j).  Edge m - 1 has colour 1, edge m - 2 not 4.  *)
(* The colourings c are visited in lexicographic order, from edge m - 1      *)
(* down; UNV m d c j: d is still to be visited when the edges from j on have *)
(* the colours c.                                                            *)
(* ------------------------------------------------------------------------- *)

let BYT = new_definition `BYT x q = (x DIV 256 EXP q) MOD 256`;;

let CONF = new_definition
 `CONF (c:num->num) b x <=>
    if b = 127 then T else if b < 64 then ~(x = c b) else x = c (b - 64)`;;

let ALLOWED = new_definition
 `ALLOWED (T0:num->num) m c j x <=>
    if j + 1 = m then x = 1
    else (!q. q < 4 ==> CONF c (BYT (T0 j) q) x) /\ (j + 2 = m ==> ~(x = 4))`;;

let TABOK = new_definition
 `TABOK (T0:num->num) m <=>
    2 <= m /\ m <= 61 /\
    !j q. j + 1 < m /\ q < 4
          ==> BYT (T0 j) q = 127 \/ j < BYT (T0 j) q /\ BYT (T0 j) q < m \/
              j + 64 < BYT (T0 j) q /\ BYT (T0 j) q < m + 64`;;

let VALIDCOL = new_definition
 `VALIDCOL T0 m d <=> !j. j < m ==> ISCOL (d j) /\ ALLOWED T0 m d j (d j)`;;

let ALLOWED_EXT = prove
 (`!T0 m c d j x. TABOK T0 m /\ j < m /\
                  (!i. j < i /\ i < m ==> c i = d i)
                  ==> (ALLOWED T0 m c j x <=> ALLOWED T0 m d j x)`,
  REWRITE_TAC[TABOK] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[ALLOWED] THEN
  ASM_CASES_TAC `j + 1 = m` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. q < 4 ==> (CONF c (BYT (T0 (j:num)) q) x <=>
                               CONF d (BYT (T0 j) q) x)`
   (fun th -> ASM_REWRITE_TAC[] THEN MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[CONF] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `q:num`]) THEN
  ABBREV_TAC `b = BYT (T0 (j:num)) q` THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `(~(b = 127) /\ b < 64 ==> (c:num->num) b = d b) /\
                (~(b = 127) /\ ~(b < 64) ==> c (b - 64) = d (b - 64))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC); ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_imp o concl))) THEN
  ASM_CASES_TAC `b = 127` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `b < 64` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REFL_TAC);;

let UNV = new_definition
 `UNV m (d:num->num) c j <=>
    (!i. j <= i /\ i < m ==> d i = c i) \/
    ?i. j <= i /\ i < m /\ c i < d i /\ !k. i < k /\ k < m ==> d k = c k`;;

let ISCOL_DOUBLE = prove
 (`!x y. ISCOL x /\ ISCOL y /\ x < y ==> x * 2 = y \/ x * 2 < y`,
  REWRITE_TAC[ISCOL] THEN REPEAT STRIP_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN ARITH_TAC);;

let UNV_NEXT = prove
 (`!m d c c' j. j < m /\ (!i. i < m ==> ISCOL (d i)) /\ ISCOL (c j) /\
     (!i. j < i /\ i < m ==> c' i = c i) /\ c' j = c j * 2 /\
     UNV m d c j /\ ~(!i. j <= i /\ i < m ==> d i = c i)
     ==> UNV m d c' j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UNV] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 MP_TAC (X_CHOOSE_THEN `i:num`
    STRIP_ASSUME_TAC)) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `i:num = j` THENL
   [UNDISCH_THEN `i:num = j` SUBST_ALL_TAC THEN
    MP_TAC(SPECL [`(c:num->num) j`; `(d:num->num) j`] ISCOL_DOUBLE) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `k:num = j` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `j:num < k` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
      DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[LE_REFL]];
    DISJ2_TAC THEN EXISTS_TAC `i:num` THEN
    SUBGOAL_THEN `j:num < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let UNV_UP = prove
 (`!m d c c' j. j < m /\ (!i. i < m ==> ISCOL (d i)) /\ c j = 8 /\
     (!i. j < i /\ i < m ==> ISCOL (c i)) /\
     (!i. j + 1 < i /\ i < m ==> c' i = c i) /\
     (j + 1 < m ==> c' (j + 1) = c (j + 1) * 2) /\
     UNV m d c j
     ==> j + 1 < m /\ UNV m d c' (j + 1)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [UNV] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~(d j = 8) /\ ~(8 < (d:num->num) j)` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ISCOL ((d:num->num) j)` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[ISCOL] THEN ARITH_TAC]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 MP_TAC (X_CHOOSE_THEN `i:num`
    STRIP_ASSUME_TAC)) THENL [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC `i:num = j` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `j + 1 < m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `i = j + 1` THENL
   [MP_TAC(SPECL [`(c:num->num) (j + 1)`; `(d:num->num) (j + 1)`]
      ISCOL_DOUBLE) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `j < j + 1`]; ALL_TAC] THEN
    REWRITE_TAC[UNV] THEN STRIP_TAC THENL
     [DISJ1_TAC THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `k = j + 1` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `j + 1 < k` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_MESON_TAC[]];
      DISJ2_TAC THEN EXISTS_TAC `j + 1` THEN
      ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[]];
    REWRITE_TAC[UNV] THEN DISJ2_TAC THEN EXISTS_TAC `i:num` THEN
    SUBGOAL_THEN `j + 1 < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LT_IMP_LE] THEN REPEAT STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let UNV_DOWN = prove
 (`!m d c c' j. j + 1 < m /\ (!i. i < m ==> ISCOL (d i)) /\
     (!i. j < i /\ i < m ==> c' i = c i) /\ c' j = 1 /\
     UNV m d c (j + 1)
     ==> UNV m d c' j`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UNV] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 ASSUME_TAC (X_CHOOSE_THEN `i:num`
    STRIP_ASSUME_TAC)) THENL
   [ASM_CASES_TAC `(d:num->num) j = 1` THENL
     [DISJ1_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      ASM_CASES_TAC `i:num = j` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `j < i /\ j + 1 <= i` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
      DISJ2_TAC THEN EXISTS_TAC `j:num` THEN
      ASM_REWRITE_TAC[LE_REFL] THEN
      SUBGOAL_THEN `ISCOL ((d:num->num) j) /\ j < m` MP_TAC THENL
       [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ALL_TAC] THEN
        ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[ISCOL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
      ASM_MESON_TAC[ARITH_RULE `j < k ==> j + 1 <= k`]];
    DISJ2_TAC THEN EXISTS_TAC `i:num` THEN
    SUBGOAL_THEN `j:num < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[LT_IMP_LE] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* the measure: the colours as a number with digits less than 16 *)

let SUMC = new_recursive_definition num_RECURSION
 `(SUMC (c:num->num) j 0 = 0) /\
  (SUMC c j (SUC m) = SUMC c j m + (if j <= m then c m * 16 EXP m else 0))`;;

let SUMC_EXT = prove
 (`!c d j m. (!i. j <= i /\ i < m ==> c i = d i) ==> SUMC c j m = SUMC d j m`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[SUMC; LT] THEN DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    COND_CASES_TAC THEN ASM_SIMP_TAC[]]);;

let SUMC_EMPTY = prove
 (`!c m j. m <= j ==> SUMC c j m = 0`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SUMC] THEN GEN_TAC THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `m <= j /\ ~(j <= m:num)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[ADD_CLAUSES]]);;

let SUMC_SPLIT = prove
 (`!c j m. j < m ==> SUMC c j m = c j * 16 EXP j + SUMC c (j + 1) m`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LT; SUMC] THEN
  STRIP_TAC THENL
   [ASM_SIMP_TAC[SUMC_EMPTY; ARITH_RULE `m <= m + 1`; LE_REFL;
                 ARITH_RULE `~(m + 1 <= m)`; ADD_CLAUSES];
    ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `j < m ==> j + 1 <= m`; ADD_ASSOC]]);;

let SUMC_LT = prove
 (`!c j m. (!i. j <= i /\ i < m ==> c i <= 8) ==> SUMC c j m < 16 EXP m`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SUMC; EXP; LT] THENL
   [ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `SUMC c j m < 16 EXP m /\
                (if j <= m then c m * 16 EXP m else 0) <= 8 * 16 EXP m`
  MP_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LE_0; LE_MULT_RCANCEL] THEN
  ASM_SIMP_TAC[]);;

let TOGO = new_definition
 `TOGO c j m = 16 EXP m - (if j < m then SUMC c j m else 16 EXP m)`;;

let TOGO_NEXT = prove
 (`!c c' j m. j < m /\ ISCOL (c j) /\ c' j = c j * 2 /\
              (!i. j < i /\ i < m ==> ISCOL (c i) /\ c' i = c i)
              ==> TOGO c' j m < TOGO c j m`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TOGO] THEN
  SUBGOAL_THEN `SUMC c j m < 16 EXP m` MP_TAC THENL
   [MATCH_MP_TAC SUMC_LT THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ISCOL (c (i:num))` MP_TAC THENL
     [ASM_CASES_TAC `i:num = j` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[LE_LT]; REWRITE_TAC[ISCOL] THEN ARITH_TAC]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUMC_SPLIT] THEN
  SUBGOAL_THEN `SUMC c' (j + 1) m = SUMC c (j + 1) m` SUBST1_TAC THENL
   [MATCH_MP_TAC SUMC_EXT THEN
    ASM_MESON_TAC[ARITH_RULE `j + 1 <= i ==> j < i`]; ALL_TAC] THEN
  MP_TAC(SPECL [`j:num`; `16`] EXP_LT_0) THEN REWRITE_TAC[ARITH_EQ] THEN
  UNDISCH_TAC `ISCOL ((c:num->num) j)` THEN REWRITE_TAC[ISCOL] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TOGO_DOWN = prove
 (`!c c' j m. j + 1 < m /\ c' j = 1 /\
              (!i. j < i /\ i < m ==> ISCOL (c i) /\ c' i = c i)
              ==> TOGO c' j m < TOGO c (j + 1) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `j < m:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[TOGO] THEN
  SUBGOAL_THEN `SUMC c (j + 1) m < 16 EXP m` MP_TAC THENL
   [MATCH_MP_TAC SUMC_LT THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `ISCOL (c (i:num))` MP_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `j + 1 <= i ==> j < i`];
      REWRITE_TAC[ISCOL] THEN ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(SPECL [`c':num->num`; `j:num`; `m:num`] SUMC_SPLIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `SUMC c' (j + 1) m = SUMC c (j + 1) m` SUBST1_TAC THENL
   [MATCH_MP_TAC SUMC_EXT THEN
    ASM_MESON_TAC[ARITH_RULE `j + 1 <= i ==> j < i`]; ALL_TAC] THEN
  MP_TAC(SPECL [`j:num`; `16`] EXP_LT_0) THEN REWRITE_TAC[ARITH_EQ] THEN
  ARITH_TAC);;

let TOGO_UP = prove
 (`!c c' j m. j < m /\ c j = 8 /\
              (j + 1 < m ==> c' (j + 1) = c (j + 1) * 2) /\
              (!i. j < i /\ i < m ==> ISCOL (c i)) /\
              (!i. j + 1 < i /\ i < m ==> c' i = c i)
              ==> TOGO c' (j + 1) m < TOGO c j m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SUMC c j m < 16 EXP m` ASSUME_TAC THENL
   [MATCH_MP_TAC SUMC_LT THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `i:num = j` THENL [ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `ISCOL (c (i:num))` MP_TAC THENL
     [ASM_MESON_TAC[LE_LT]; REWRITE_TAC[ISCOL] THEN ARITH_TAC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[TOGO] THEN
  ASM_CASES_TAC `j + 1 < m` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `j + 1 < m`)) THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `SUMC`)) (concl th))) THEN
  ASM_SIMP_TAC[SUMC_SPLIT] THEN
  SUBGOAL_THEN `SUMC c' ((j + 1) + 1) m = SUMC c ((j + 1) + 1) m`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUMC_EXT THEN
    ASM_MESON_TAC[ARITH_RULE `(j + 1) + 1 <= i ==> j + 1 < i`]; ALL_TAC] THEN
  MP_TAC(SPECL [`j:num`; `16`] EXP_LT_0) THEN REWRITE_TAC[ARITH_EQ] THEN
  REWRITE_TAC[EXP_ADD; EXP_1] THEN
  SUBGOAL_THEN `ISCOL (c (j + 1))` MP_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `j < j + 1`]; REWRITE_TAC[ISCOL]] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The invariant of the search, and the three kinds of steps.                *)
(* ------------------------------------------------------------------------- *)

let CCOL = new_definition `CCOL (A:num->num) = \i. A (101500 + i)`;;

let SEARCH = new_definition
 `SEARCH (A0:num->num) T0 m r mode A j <=>
    j <= m /\ A 101627 = 0 /\
    (!i. j < i /\ i < m
         ==> ISCOL (CCOL A i) /\ ALLOWED T0 m (CCOL A) i (CCOL A i) /\
             A (101564 + i) = 7 - CCOL A i) /\
    (j < m ==> ISCOL (CCOL A j) \/ CCOL A j = 8) /\
    (!i x. j <= i /\ i < m /\ ISCOL x
           ==> (WAND x (A (101700 + i)) = 0 <=> ALLOWED T0 m (CCOL A) i x)) /\
    (!e. CODE_OK e
         ==> A (SLOT e) = A0 (SLOT e) \/
             mode = 0 /\ A (SLOT e) = 0 /\
             ?d. VALIDCOL T0 m d /\
                 num_of_int (abs e) = IDX r (RCOL r d)) /\
    (~(mode = 0)
     ==> !d. VALIDCOL T0 m d /\ ~(j < m /\ UNV m d (CCOL A) j)
             ==> ZEROAT A0 r d) /\
    (!p. ~(101500 <= p /\ p < 101800) /\ ~(251415 <= p /\ p < 1845738)
         ==> A p = A0 p)`;;

let VALIDCOL_ISCOL = prove
 (`!T0 m d. VALIDCOL T0 m d ==> !i. i < m ==> ISCOL (d i)`,
  REWRITE_TAC[VALIDCOL] THEN MESON_TAC[]);;

let STEP_NEXT = prove
 (`!A0 T0 m r mode A A' j.
     SEARCH A0 T0 m r mode A j /\ TABOK T0 m /\ j < m /\ ISCOL (CCOL A j) /\
     CCOL A' j = CCOL A j * 2 /\
     (!p. ~(p = 101500 + j) /\ ~(251415 <= p /\ p < 1845738)
          ==> A' p = A p) /\
     (!e. CODE_OK e
          ==> A' (SLOT e) = A (SLOT e) \/
              mode = 0 /\ A' (SLOT e) = 0 /\
              ?d. VALIDCOL T0 m d /\
                  num_of_int (abs e) = IDX r (RCOL r d)) /\
     (~(mode = 0)
      ==> !d. VALIDCOL T0 m d /\ (!i. j <= i /\ i < m ==> d i = CCOL A i)
              ==> ZEROAT A0 r d)
     ==> SEARCH A0 T0 m r mode A' j /\
         TOGO (CCOL A') j m < TOGO (CCOL A) j m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SEARCH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m <= 61` ASSUME_TAC THENL [ASM_MESON_TAC[TABOK]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. j < i /\ i < m ==> CCOL A' i = CCOL A i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[CCOL] THEN USE_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i x. j <= i /\ i < m
                      ==> (ALLOWED T0 m (CCOL A') i x <=>
                           ALLOWED T0 m (CCOL A) i x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALLOWED_EXT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC TOGO_NEXT THEN ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) 101627` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[LT_IMP_LE] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (101564 + i)` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]];
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ISCOL (CCOL A j)` THEN REWRITE_TAC[ISCOL] THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(A':num->num) (101700 + i) = A (101700 + i)`
    SUBST1_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]];
    X_GEN_TAC `e:int` THEN DISCH_TAC THEN ASM_MESON_TAC[];
    DISCH_TAC THEN X_GEN_TAC `d:num->num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `!i. j <= i /\ i < m ==> d i = CCOL A i` THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~UNV m d (CCOL A) j` MP_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(j < m /\ UNV m d (CCOL A') j)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC UNV_NEXT THEN
      EXISTS_TAC `CCOL A` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[VALIDCOL_ISCOL]; ASM_MESON_TAC[]];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(A:num->num) p` THEN CONJ_TAC THEN USE_ARITH_TAC]);;

let STEP_UP = prove
 (`!A0 T0 m r mode A A' j.
     SEARCH A0 T0 m r mode A j /\ TABOK T0 m /\ j < m /\ CCOL A j = 8 /\
     (j + 1 < m ==> CCOL A' (j + 1) = CCOL A (j + 1) * 2) /\
     (!p. ~(p = 101501 + j) ==> A' p = A p)
     ==> SEARCH A0 T0 m r mode A' (j + 1) /\
         TOGO (CCOL A') (j + 1) m < TOGO (CCOL A) j m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SEARCH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m <= 61` ASSUME_TAC THENL [ASM_MESON_TAC[TABOK]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. j + 1 < i /\ i < m ==> CCOL A' i = CCOL A i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[CCOL] THEN USE_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i x. j + 1 <= i /\ i < m
                      ==> (ALLOWED T0 m (CCOL A') i x <=>
                           ALLOWED T0 m (CCOL A) i x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALLOWED_EXT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. j + 1 < i ==> j < i /\ j + 1 <= i` ASSUME_TAC THENL
   [ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC TOGO_UP THEN ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) 101627` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (101564 + i)` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]];
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ISCOL (CCOL A (j + 1))` MP_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `j < j + 1`];
      REWRITE_TAC[ISCOL] THEN ARITH_TAC];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(A':num->num) (101700 + i) = A (101700 + i) /\ j <= i`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [USE_ARITH_TAC; ASM_ARITH_TAC]; ASM_SIMP_TAC[]];
    X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
    SUBGOAL_THEN `(A':num->num) (SLOT e) = A (SLOT e)`
    SUBST1_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `d:num->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~UNV m d (CCOL A) j` MP_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(j + 1 < m /\ UNV m d (CCOL A') (j + 1))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC UNV_UP THEN
      EXISTS_TAC `CCOL A` THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[VALIDCOL_ISCOL]; ASM_MESON_TAC[]];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(A:num->num) p` THEN CONJ_TAC THEN USE_ARITH_TAC]);;

let STEP_DOWN = prove
 (`!A0 T0 m r mode A A' j.
     SEARCH A0 T0 m r mode A (j + 1) /\ TABOK T0 m /\ j + 1 < m /\
     ISCOL (CCOL A (j + 1)) /\
     ALLOWED T0 m (CCOL A) (j + 1) (CCOL A (j + 1)) /\
     CCOL A' j = 1 /\ A' (101565 + j) = 7 - CCOL A (j + 1) /\
     (!x. ISCOL x ==> (WAND x (A' (101700 + j)) = 0 <=>
                       ALLOWED T0 m (CCOL A) j x)) /\
     (!p. ~(p = 101500 + j) /\ ~(p = 101565 + j) /\ ~(p = 101700 + j)
          ==> A' p = A p)
     ==> SEARCH A0 T0 m r mode A' j /\
         TOGO (CCOL A') j m < TOGO (CCOL A) (j + 1) m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SEARCH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `m <= 61` ASSUME_TAC THENL [ASM_MESON_TAC[TABOK]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. j < i /\ i < m ==> CCOL A' i = CCOL A i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[CCOL] THEN USE_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i x. j <= i /\ i < m
                      ==> (ALLOWED T0 m (CCOL A') i x <=>
                           ALLOWED T0 m (CCOL A) i x)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ALLOWED_EXT THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. j < i /\ i < m ==> ISCOL (CCOL A i) /\
                 ALLOWED T0 m (CCOL A) i (CCOL A i) /\
                 A' (101564 + i) = 7 - CCOL A i` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_CASES_TAC `i = j + 1` THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `101564 + j + 1 = 101565 + j`] THEN
      ASM_REWRITE_TAC[];
      SUBGOAL_THEN `j + 1 < i` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (101564 + i)` THEN
      CONJ_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]]]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC TOGO_DOWN THEN ASM_SIMP_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) 101627` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[LT_IMP_LE];
    ASM_REWRITE_TAC[ISCOL];
    MAP_EVERY X_GEN_TAC [`i:num`; `x:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN ASM_CASES_TAC `i:num = j` THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(A':num->num) (101700 + i) = A (101700 + i) /\ j + 1 <= i`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [USE_ARITH_TAC; ASM_ARITH_TAC]; ASM_SIMP_TAC[]];
    X_GEN_TAC `e:int` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
    SUBGOAL_THEN `(A':num->num) (SLOT e) = A (SLOT e)`
    SUBST1_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]];
    DISCH_TAC THEN X_GEN_TAC `d:num->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~UNV m d (CCOL A) (j + 1)` MP_TAC THENL
     [DISCH_TAC THEN
      UNDISCH_TAC `~(j < m /\ UNV m d (CCOL A') j)` THEN
      REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC UNV_DOWN THEN
      EXISTS_TAC `CCOL A` THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[VALIDCOL_ISCOL]; ASM_MESON_TAC[]];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(A:num->num) p` THEN CONJ_TAC THEN USE_ARITH_TAC]);;

(* the bits for a byte b of the table: the colours that it excludes *)

let BYTE_BITS = prove
 (`!A c m i b x.
     m <= 61 /\ A 101627 = 0 /\ ISCOL x /\
     (!k. i < k /\ k < m ==> ISCOL (c k) /\ A (101500 + k) = c k /\
                             A (101564 + k) = 7 - c k) /\
     (b = 127 \/ i < b /\ b < m \/ i + 64 < b /\ b < m + 64)
     ==> (WAND x (A (b + 101500)) = 0 <=> CONF c b x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "c") STRIP_ASSUME_TAC)))) THEN
  REWRITE_TAC[CONF] THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[COL_BITS];
    SUBGOAL_THEN `~(b = 127) /\ b < 64` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ISCOL (c (b:num)) /\ A (101500 + b) = c b`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `b + 101500 = 101500 + b`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[COL_BITS];
    SUBGOAL_THEN `~(b = 127) /\ ~(b < 64) /\ i < b - 64 /\ b - 64 < m /\
                  b + 101500 = 101564 + (b - 64)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `ISCOL (c (b - 64)) /\ A (101564 + (b - 64)) = 7 - c (b - 64)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[COL_BITS]]);;

let BYT_CASES = prove
 (`!x. BYT x 0 = x MOD 256 /\ BYT x 1 = (x DIV 256) MOD 256 /\
       BYT x 2 = (x DIV 65536) MOD 256 /\ BYT x 3 = (x DIV 16777216) MOD 256`,
  REWRITE_TAC[BYT] THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[DIV_1]);;

let ALL4 = prove
 (`!P. (!q. q < 4 ==> P q) <=> P 0 /\ P 1 /\ P 2 /\ P 3`,
  GEN_TAC THEN CONV_TAC(LAND_CONV EXPAND_CASES_CONV) THEN REWRITE_TAC[]);;

(* the bits for a row *)

let ROW_BITS = prove
 (`!T0 A c m i x.
     TABOK T0 m /\ A 101627 = 0 /\ ISCOL x /\ i + 1 < m /\
     (!k. i < k /\ k < m ==> ISCOL (c k) /\ A (101500 + k) = c k /\
                             A (101564 + k) = 7 - c k)
     ==> (WAND x (WOR (WOR (WOR (A ((T0 i) MOD 256 + 101500))
                                (A ((T0 i DIV 256) MOD 256 + 101500)))
                           (A ((T0 i DIV 65536) MOD 256 + 101500)))
                      (A ((T0 i DIV 16777216) MOD 256 + 101500))) = 0 <=>
          !q. q < 4 ==> CONF c (BYT (T0 i) q) x)`,
  REWRITE_TAC[TABOK] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[WAND_WOR; ALL4; GSYM BYT_CASES] THEN
  SUBGOAL_THEN `!q. q < 4 ==> (WAND x (A (BYT (T0 (i:num)) q + 101500)) = 0 <=>
                               CONF c (BYT (T0 i) q) x)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC BYTE_BITS THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `i:num`] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[ALL4] THEN STRIP_TAC THEN ASM_REWRITE_TAC[CONJ_ASSOC]]);;

let POST = new_definition
 `POST (A0:num->num) T0 m r mode (A,v:num) <=>
    (v = 0
     ==> (!e. CODE_OK e
              ==> A (SLOT e) = A0 (SLOT e) \/
                  mode = 0 /\ A (SLOT e) = 0 /\
                  ?d. VALIDCOL T0 m d /\
                      num_of_int (abs e) = IDX r (RCOL r d)) /\
         (~(mode = 0)
          ==> !d. VALIDCOL T0 m d
                  ==> ZEROAT A0 r d)) /\
    (mode = 0 ==> v = 0) /\
    (!p. ~(101500 <= p /\ p < 101800) /\ ~(251415 <= p /\ p < 1845738)
         ==> A p = A0 p)`;;

let COLOURINGS_112_DOWN = prove
 (`!A0 T0 m r t mode A j q.
     SEARCH A0 T0 m r mode A j /\ TABOK T0 m /\ t + m <= 100000 /\
     (!i. i < m ==> A0 (t + i) = T0 i) /\
     0 < j /\ j < m /\ ISCOL (CCOL A j) /\
     ALLOWED T0 m (CCOL A) j (CCOL A j)
     ==> WP (SUMP (\(B,t',i). (t' = t /\ SEARCH A0 T0 m r mode B i) /\
                              TOGO (CCOL B) i m < TOGO (CCOL A) j m) q)
            (colourings_112_body m r mode (A,t,j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?i. j = i + 1` (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `j - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m <= 61` ASSUME_TAC THENL [ASM_MESON_TAC[TABOK]; ALL_TAC] THEN
  ABBREV_TAC `y = CCOL A (i + 1)` THEN
  SUBGOAL_THEN `(A:num->num) (i + 101501) = y` ASSUME_TAC THENL
   [EXPAND_TAC "y" THEN REWRITE_TAC[CCOL] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISCOL_LE) THEN
  SUBGOAL_THEN `WAND y (A (i + 101701)) = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `SEARCH A0 T0 m r mode A (i + 1)` THEN
    REWRITE_TAC[SEARCH] THEN
    DISCH_THEN(MP_TAC o SPECL [`i + 1`; `y:num`] o el 4 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[LE_REFL; ARITH_RULE `101700 + i + 1 = i + 101701`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A:num->num) (t + i) = T0 i` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A0:num->num) (t + i)` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `SEARCH A0 T0 m r mode A (i + 1)` THEN
      REWRITE_TAC[SEARCH] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN NPROVE_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN NPROVE_TAC]; ALL_TAC] THEN
  REWRITE_TAC[sdef colourings_defs "colourings_112_body"] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[] THEN RUN_TAC THEN
  ASM_REWRITE_TAC[WAND_255] THEN
  REWRITE_TAC[ARITH_RULE `t + (i + 1) - 1 = t + i`] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `C = UPD A (i + 101565) (7 - y)` THEN
  SUBGOAL_THEN `!p. ~(p = i + 101565) ==> (C:num->num) p = A p`
  ASSUME_TAC THENL [EXPAND_TAC "C" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(C:num->num) (i + 101565) = 7 - y` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  MP_TAC(GEN `x:num` (SPECL [`T0:num->num`; `C:num->num`; `CCOL A`; `m:num`;
    `i:num`; `x:num`] ROW_BITS)) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`(T0:num->num) i`; `256`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`(T0:num->num) i DIV 256`; `256`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`(T0:num->num) i DIV 65536`; `256`] MOD_LT_EQ) THEN
  MP_TAC(SPECL [`(T0:num->num) i DIV 16777216`; `256`] MOD_LT_EQ) THEN
  REWRITE_TAC[ARITH_EQ] THEN
  SPEC_TAC(`((T0:num->num) i DIV 16777216) MOD 256`,`b3:num`) THEN
  SPEC_TAC(`((T0:num->num) i DIV 65536) MOD 256`,`b2:num`) THEN
  SPEC_TAC(`((T0:num->num) i DIV 256) MOD 256`,`b1:num`) THEN
  SPEC_TAC(`(T0:num->num) i MOD 256`,`b0:num`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN RUN_TAC THEN
  ABBREV_TAC `F0 = WOR (WOR (WOR (C (b0 + 101500)) (C (b1 + 101500)))
                           (C (b2 + 101500))) (C (b3 + 101500))` THEN
  SUBGOAL_THEN `!x. ISCOL x ==> (WAND x F0 = 0 <=>
                  !q. q < 4 ==> CONF (CCOL A) (BYT (T0 (i:num)) q) x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `SEARCH A0 T0 m r mode A (i + 1)` THEN
    REWRITE_TAC[SEARCH] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) 101627` THEN
      CONJ_TAC THENL [USE_ARITH_TAC; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(C:num->num) (101500 + k) = CCOL A k` SUBST1_TAC THENL
     [REWRITE_TAC[CCOL] THEN USE_ARITH_TAC; REWRITE_TAC[]] THEN
    ASM_CASES_TAC `k = i + 1` THENL
     [ASM_REWRITE_TAC[ARITH_RULE `101564 + i + 1 = i + 101565`];
      SUBGOAL_THEN `i + 1 < k` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (101564 + k)` THEN
      CONJ_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `!F1. (!x. ISCOL x ==> (WAND x F1 = 0 <=>
                                       ALLOWED T0 m (CCOL A) i x))
     ==> (t = t:num /\ SEARCH A0 T0 m r mode
           (UPD (UPD C (i + 101700) F1) (i + 101500) 1) i) /\
         TOGO (CCOL (UPD (UPD C (i + 101700) F1) (i + 101500) 1)) i m <
         TOGO (CCOL A) (i + 1) m`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC STEP_DOWN THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CCOL; UPD] THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC;
      REWRITE_TAC[ARITH_RULE `~(101565 + i = i + 101500) /\
                              ~(101565 + i = i + 101700)`] THEN
      ASM_REWRITE_TAC[ARITH_RULE `101565 + i = i + 101565`];
      REWRITE_TAC[ARITH_RULE `~(101700 + i = i + 101500) /\
                              101700 + i = i + 101700`] THEN
      ASM_REWRITE_TAC[GSYM CCOL];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
      USE_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `~(i + 1 = m)` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `i + 2 = m` THEN RUN_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ALLOWED; WAND_WOR] THEN ASM_MESON_TAC[COL_BITS]);;


let COLOURINGS_112_FULL = prove
 (`!A0 T0 m r t mode A.
     SEARCH A0 T0 m r mode A 0 /\ TABOK T0 m /\ POWERS A0 /\
     0 < r /\ r <= 14 /\ r <= m /\
     ISCOL (CCOL A 0) /\ ALLOWED T0 m (CCOL A) 0 (CCOL A 0)
     ==> WP (SUMP (\(B,t',i). (t' = t /\ SEARCH A0 T0 m r mode B i) /\
                              TOGO (CCOL B) i m < TOGO (CCOL A) 0 m)
                  (POST A0 T0 m r mode))
            (colourings_112_body m r mode (A,t,0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m <= 61` ASSUME_TAC THENL [ASM_MESON_TAC[TABOK]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SEARCH]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < m` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(A:num->num) 101500 = CCOL A 0` ASSUME_TAC THENL
   [REWRITE_TAC[CCOL; ADD_CLAUSES]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISCOL_LE) THEN
  SUBGOAL_THEN `WAND (CCOL A 0) (A 101700) = 0` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `CCOL A 0`] o check (fun th ->
      can (find_term ((=) `WAND`)) (concl th))) THEN
    ASM_REWRITE_TAC[LE_REFL; ADD_CLAUSES]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < m ==> ISCOL (CCOL A i) /\
                              ALLOWED T0 m (CCOL A) i (CCOL A i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `0 < i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`A:num->num`; `t:num`; `r:num`; `mode:num`; `0`]
    COLOURINGS_77) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[POWERS] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A0:num->num) (100500 + i)` THEN
      CONJ_TAC THENL
       [USE_ARITH_TAC; RULE_ASSUM_TAC(REWRITE_RULE[POWERS]) THEN
        ASM_SIMP_TAC[]];
      RULE_ASSUM_TAC(REWRITE_RULE[CCOL]) THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `i:num < m` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `ISCOL (A (r + 101499))` ASSUME_TAC THENL
   [SUBGOAL_THEN `r + 101499 = 101500 + (r - 1) /\ r - 1 < m` MP_TAC THENL
     [CONJ_TAC THEN NARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ISCOL (CCOL A (r - 1))` MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[CCOL]]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISCOL_LE) THEN
  REWRITE_TAC[GSYM CCOL] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:int` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o
      REWRITE_RULE[CCOL])))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
  SUBGOAL_THEN `CODE_OK (--e0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CODE_OK_NEG]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
  REWRITE_TAC[sdef colourings_defs "colourings_112_body"] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN RUN_TAC THEN
  SUBGOAL_THEN
   `(if A (r + 101499) = 4
     then colourings_77 A t r mode 0 (A (r + 101499)) 1
     else colourings_77 A t r mode 0 (A (r + 101499))
                                     (WMUL (A (r + 101499)) 2)) =
    colourings_77 A t r mode 0 (A (r + 101499))
      (if A (r + 101499) = 4 then 1 else A (r + 101499) * 2)`
  SUBST1_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC WMUL_SMALL THEN NARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM CCOL] THEN
  SUBGOAL_THEN `VALIDCOL T0 m (CCOL A)` ASSUME_TAC THENL
   [REWRITE_TAC[VALIDCOL] THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!d. (!i. 0 <= i /\ i < m ==> d i = CCOL A i)
                    ==> RCOL r d = RCOL r (CCOL A)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[RCOL; FUN_EQ_THM] THEN
    X_GEN_TAC `i:num` THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `mode = 0` THENL
   [UNDISCH_THEN `mode = 0` SUBST_ALL_TAC THEN
    REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC STEP_NEXT THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CCOL; UPD; ADD_CLAUSES];
      GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES; UPD] THEN STRIP_TAC THEN
      REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
      REWRITE_TAC[];
      X_GEN_TAC `e:int` THEN DISCH_TAC THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
      REWRITE_TAC[UPD] THEN
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[SLOT_EQ; CODE_OK_NEG] THEN
      ASM_CASES_TAC `abs e:int = abs e0` THENL
       [REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
        DISJ2_TAC THEN EXISTS_TAC `CCOL A` THEN ASM_REWRITE_TAC[];
        REPEAT(COND_CASES_TAC THENL [ASM_INT_ARITH_TAC; REWRITE_TAC[]])]];
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC STEP_NEXT THEN ASM_REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[CCOL; UPD; ADD_CLAUSES];
        GEN_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN
        CONV_ASM W_CONV THEN REWRITE_TAC[];
        X_GEN_TAC `e:int` THEN
        DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
        REWRITE_TAC[UPD] THEN
        COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
        REPEAT STRIP_TAC THEN REWRITE_TAC[ZEROAT] THEN
        EXISTS_TAC `e0:int` THEN
        SUBGOAL_THEN `RCOL r d = RCOL r (CCOL A)` SUBST1_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `CODE_OK e0`)) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
      REWRITE_TAC[WP; SUMP; POST; ARITH_EQ] THEN ASM_REWRITE_TAC[]]]);;

let COLOURINGS_112_BODY = prove
 (`!A0 T0 m r t mode A j.
     SEARCH A0 T0 m r mode A j /\ TABOK T0 m /\ t + m <= 100000 /\
     (!i. i < m ==> A0 (t + i) = T0 i) /\ POWERS A0 /\
     0 < r /\ r <= 14 /\ r <= m
     ==> WP (SUMP (\(B,t',i). (t' = t /\ SEARCH A0 T0 m r mode B i) /\
                              TOGO (CCOL B) i m < TOGO (CCOL A) j m)
                  (POST A0 T0 m r mode))
            (colourings_112_body m r mode (A,t,j))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m <= 61` ASSUME_TAC THENL [ASM_MESON_TAC[TABOK]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SEARCH]) THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:num = m` THENL
   [UNDISCH_THEN `j:num = m` SUBST_ALL_TAC THEN
    REWRITE_TAC[sdef colourings_defs "colourings_112_body"] THEN RUN_TAC THEN
    REWRITE_TAC[POST] THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LT_REFL]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `j:num < m` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(A:num->num) (j + 101500) = CCOL A j` ASSUME_TAC THENL
   [REWRITE_TAC[CCOL] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `CCOL A j = 8` THENL
   [REWRITE_TAC[sdef colourings_defs "colourings_112_body"] THEN
    RUN_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC STEP_UP THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [DISCH_TAC THEN REWRITE_TAC[CCOL; UPD] THEN
      REWRITE_TAC[ARITH_RULE `101500 + j + 1 = j + 101501`] THEN
      MATCH_MP_TAC WMUL_SMALL THEN
      SUBGOAL_THEN `ISCOL (CCOL A (j + 1))` MP_TAC THENL
       [ASM_MESON_TAC[ARITH_RULE `j < j + 1`]; ALL_TAC] THEN
      REWRITE_TAC[CCOL; ARITH_RULE `101500 + j + 1 = j + 101501`] THEN
      DISCH_THEN(MP_TAC o MATCH_MP ISCOL_LE) THEN ARITH_TAC;
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `ISCOL (CCOL A j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ISCOL_LE) THEN
  SUBGOAL_THEN `WAND (CCOL A j) (A (j + 101700)) = 0 <=>
                ALLOWED T0 m (CCOL A) j (CCOL A j)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `j + 101700 = 101700 + j`] THEN
    ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  ASM_CASES_TAC `ALLOWED T0 m (CCOL A) j (CCOL A j)` THENL
   [ALL_TAC;
    REWRITE_TAC[sdef colourings_defs "colourings_112_body"] THEN RUN_TAC THEN
    ASM_REWRITE_TAC[] THEN RUN_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC STEP_NEXT THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[CCOL; UPD; ADD_SYM] THEN REWRITE_TAC[CCOL];
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[UPD] THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
      X_GEN_TAC `e:int` THEN
      DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN DISJ1_TAC THEN
      REWRITE_TAC[UPD] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      ASM_ARITH_TAC;
      DISCH_TAC THEN X_GEN_TAC `d:num->num` THEN REWRITE_TAC[VALIDCOL] THEN
      DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `j:num`) ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`T0:num->num`; `m:num`; `d:num->num`; `CCOL A`; `j:num`;
                    `(d:num->num) j`] ALLOWED_EXT) THEN
      ASM_SIMP_TAC[LT_IMP_LE; LE_REFL]]] THEN
  ASM_CASES_TAC `j = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MATCH_MP_TAC COLOURINGS_112_FULL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC COLOURINGS_112_DOWN THEN ASM_REWRITE_TAC[] THEN
    NARITH_TAC]);;

let COLOURINGS = prove
 (`!A T0 m r t mode.
     TABOK T0 m /\ t + m <= 100000 /\
     (!i. i < m ==> A (t + i) = T0 i) /\ POWERS A /\
     0 < r /\ r <= 14 /\ r <= m
     ==> WP (POST A T0 m r mode) (colourings A t m r mode)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 <= m /\ m <= 61` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TABOK]; ALL_TAC] THEN
  REWRITE_TAC[sdef colourings_defs "colourings"] THEN RUN_TAC THEN
  REWRITE_TAC[sdef colourings_defs "colourings_112"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,t':num,j). t' = t /\ SEARCH A T0 m r mode B j`;
    `\(B:num->num,t':num,j). TOGO (CCOL B) j m`;
    `POST A T0 m r mode`; `colourings_112_body m r mode`] ITER_WP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
    MAP_EVERY X_GEN_TAC [`B:num->num`; `t':num`; `j:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC) THEN
    MP_TAC(SPECL [`A:num->num`; `T0:num->num`; `m:num`; `r:num`; `t:num`;
      `mode:num`; `B:num->num`; `j:num`] COLOURINGS_112_BODY) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
   `UPD (UPD (UPD A 101627 0) (m + 101499) 1) (m + 101699) 6,t:num,m - 1`)
  THEN BETAS_TAC THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN WP_USE_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[WP]] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `m + 101499 = 101500 + (m - 1) /\
                m + 101699 = 101700 + (m - 1)`
   (fun th -> REWRITE_TAC[th]) THENL [CONJ_TAC THEN NARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `B = UPD (UPD (UPD A 101627 0) (101500 + m - 1) 1)
                      (101700 + m - 1) 6` THEN
  SUBGOAL_THEN `B 101627 = 0 /\ CCOL B (m - 1) = 1 /\
                B (101700 + (m - 1)) = 6 /\
                (!p. ~(101500 <= p /\ p < 101800) ==> B p = (A:num->num) p)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[CCOL] THEN REPEAT CONJ_TAC THEN
    REPEAT GEN_TAC THEN TRY DISCH_TAC THEN CONV_ASM W_CONV THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SEARCH] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [NARITH_TAC;
    REPEAT STRIP_TAC THEN NARITH_TAC;
    REWRITE_TAC[ISCOL];
    MAP_EVERY X_GEN_TAC [`i:num`; `x:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = m - 1` SUBST1_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ALLOWED] THEN
    SUBGOAL_THEN `m - 1 + 1 = m` SUBST1_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN ASM_MESON_TAC[COL_BITS];
    X_GEN_TAC `e:int` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN DISJ1_TAC THEN
    USE_ARITH_TAC;
    DISCH_TAC THEN X_GEN_TAC `d:num->num` THEN REWRITE_TAC[VALIDCOL] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `m - 1`)
      (LABEL_TAC "u")) THEN
    SUBGOAL_THEN `m - 1 + 1 = m /\ m - 1 < m` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN NARITH_TAC; ASM_REWRITE_TAC[ALLOWED]] THEN
    STRIP_TAC THEN REMOVE_THEN "u" MP_TAC THEN ASM_REWRITE_TAC[UNV] THEN
    MATCH_MP_TAC(TAUT `p ==> ~(p \/ q) ==> r`) THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = m - 1` SUBST1_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN USE_ARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* emit: the records of one matching, for all choices of the signs.          *)
(* ------------------------------------------------------------------------- *)

let SGN = new_definition
 `SGN s h <=> WAND (WSHR s h) 1 = 0`;;

let SGN_EVEN = prove
 (`!s h. h < 64 ==> (SGN s h <=> EVEN (s DIV 2 EXP h))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SGN; WSHR; MOD_LT; WAND] THEN
  MP_TAC(SPECL [`1`; `64`; `s DIV 2 EXP h`] BITS_MASK) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[EVEN_MOD]);;

let SGN_EXISTS = prove
 (`!S k. k <= 64 ==> ?s. s < 2 EXP k /\ !h. h < k ==> (SGN s h <=> S h)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `0` THEN REWRITE_TAC[EXP; LT] THEN ARITH_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s + 2 EXP k * (if S (k:num) then 0 else 1)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXP] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:num` THEN REWRITE_TAC[LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `h < 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 SUBST_ALL_TAC ASSUME_TAC) THENL
   [ASM_SIMP_TAC[SGN_EVEN; DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; DIV_LT;
                 ADD_CLAUSES] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `SGN s h <=> S h` (SUBST1_TAC o SYM) THENL
   [ASM_SIMP_TAC[];
    REWRITE_TAC[MATCH_MP SGN_EVEN (ASSUME `h < 64`)]] THEN
  SUBGOAL_THEN `?d. k = h + SUC d` (X_CHOOSE_THEN `d:num` SUBST1_TAC) THENL
   [EXISTS_TAC `k - h - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; EXP; GSYM MULT_ASSOC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; EVEN_ADD; EVEN_MULT; ARITH]);;

let IW_WMUL2 = prove
 (`!x. WMUL (IW x) 2 = IW (x * &2)`,
  GEN_TAC THEN MATCH_MP_TAC(MESON[MOD_LT]
    `x < 18446744073709551616 /\ y < 18446744073709551616 /\
     x MOD 18446744073709551616 = y MOD 18446744073709551616 ==> x = y`) THEN
  REWRITE_TAC[IW_LT] THEN CONJ_TAC THENL
   [REWRITE_TAC[WMUL; MOD_WORD]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM; IW_INT; WMUL;
              GSYM INT_OF_NUM_MUL] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

(* one match: the choice and the new code *)

let EMIT_41 = prove
 (`!A on I0 J S s e m k r.
     m < k /\ k <= 7 /\ 10000000 <= e /\ e <= 34999900 /\
     (SGN s m <=> S m)
     ==> emit_41 A (if on then 1 else 0)
           (IW (if S m then &3 pow (J m) else --(&3 pow (J m))))
           (IW (COL r on I0 J S m)) m (IW (&3 pow (I0 m))) e s =
         SOME (INL (UPD A (e + m + 2) (IW (CH on I0 J S m)),
                    IW (COL r on I0 J S (SUC m)),m + 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SGN] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef emit_defs "emit_41"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `WADD e m = e + m /\ WADD (e + m) 2 = e + m + 2 /\
                WADD m 1 = m + 1 /\ e + m + 2 < 35065536`
  STRIP_ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN REWRITE_TAC[GSYM ADD_ASSOC] THEN NARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[CH; TT; COL] THEN
  BOOL_CASES_TAC `on:bool` THEN BOOL_CASES_TAC `(S:num->bool) m` THEN
  REWRITE_TAC[ARITH_EQ; IW_WADD; IW_WSUB; IW_WMUL2; injectivity "option";
              injectivity "sum"; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN REPEAT(AP_TERM_TAC ORELSE AP_THM_TAC) THEN
  INT_ARITH_TAC);;

(* the codes of a matching are small *)

let VAL_ONES = prove
 (`!r. &2 * VAL r (\i. &1) = &3 pow r - &1`,
  INDUCT_TAC THENL
   [REWRITE_TAC[VAL; INT_POW] THEN INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VAL; INT_POW] THEN FIRST_X_ASSUM MP_TAC THEN
  SPEC_TAC(`VAL r (\i. &1)`,`v:int`) THEN INT_ARITH_TAC);;

let CODES_OK = prove
 (`!r on k I0 J S.
     0 < r /\ r <= 14 /\ MATCHOK r k I0 J /\ LASTOK r on k I0 J
     ==> ALL CODE_OK (CODES (COL r on I0 J S k) (CHI on I0 J S) (k - 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  X_GEN_TAC `e:int` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r:num`; `on:bool`; `k:num`; `I0:num->num`; `J:num->num`;
                `S:num->bool`; `e:int`] CODE_FITS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `u:num->int`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (K ALL_TAC))))) THEN
  SUBGOAL_THEN `?n. r = SUC n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `r - 1` THEN NARITH_TAC; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[SUC_SUB1]) THEN
  ASM_REWRITE_TAC[VAL; INT_MUL_RZERO; INT_MUL_LZERO; INT_ADD_RID;
                  INT_ADD_LID] THEN
  MP_TAC(SPECL [`n:num`; `u:num->int`] VAL_BOUND) THEN ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC RING_LT THEN EXISTS_TAC `SUC n` THEN
    ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`]; ALL_TAC] THEN
  SUBGOAL_THEN `(&3:int) pow n <= &3 pow 13` MP_TAC THENL
   [MATCH_MP_TAC INT_POW_MONO THEN CONJ_TAC THENL
     [INT_ARITH_TAC; UNDISCH_TAC `SUC n <= 14` THEN ARITH_TAC];
    REWRITE_TAC[CODE_OK] THEN CONV_TAC INT_REDUCE_CONV THEN
    SPEC_TAC(`VAL n u`,`v:int`) THEN SPEC_TAC(`(&3:int) pow n`,`x:int`) THEN
    INT_ARITH_TAC]);;

(* all matches of one record *)

let EMIT_68 = prove
 (`!A on I0 J S s e k r.
     k <= 7 /\ 10000000 <= e /\ e <= 34999900 /\
     (!h. h < k ==> (SGN s h <=> S h)) /\
     (!h. h < k ==> A (100900 + h) = IW (&3 pow (I0 h)) /\
                    A (101000 + h) = IW (&3 pow (J h)))
     ==> WP (\(B,x). x = IW (COL r on I0 J S k) /\
                     (!h. h < k ==> B (e + h + 2) = IW (CH on I0 J S h)) /\
                     (!p. ~(e + 2 <= p /\ p < e + 2 + k) ==> B p = A p))
            (emit_68 k (if on then 1 else 0) e s
               (A,IW (COL r on I0 J S 0),0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef emit_defs "emit_68"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,x,m). m <= k /\ x = IW (COL r on I0 J S m) /\
       (!h. h < m ==> B (e + h + 2) = IW (CH on I0 J S h)) /\
       (!p. ~(e + 2 <= p /\ p < e + 2 + m) ==> B p = A p)`;
    `\(B:num->num,x:num,m). k - m:num`;
    `\(B,x). x = IW (COL r on I0 J S k) /\
             (!h. h < k ==> B (e + h + 2) = IW (CH on I0 J S h)) /\
             (!p. ~(e + 2 <= p /\ p < e + 2 + k) ==> B p = A p)`;
    `emit_68_body k (if on then 1 else 0) e s`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN
    REWRITE_TAC[LE_0; LT; ADD_CLAUSES]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `x:num`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[sdef emit_defs "emit_68_body"] THEN
  ASM_CASES_TAC `m:num < k` THENL
   [ALL_TAC;
    SUBGOAL_THEN `m:num = k` SUBST_ALL_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[LT_REFL; WP; SUMP]] THEN
  SUBGOAL_THEN `(B:num->num) (m + 100900) = IW (&3 pow (I0 m)) /\
                B (m + 101000) = IW (&3 pow (J m))` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
      can (find_term ((=) `100900`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN(SUBST1_TAC o SYM)) THEN
    CONJ_TAC THEN MATCH_MP_TAC EQ_TRANS THENL
     [EXISTS_TAC `(A:num->num) (m + 100900)`;
      EXISTS_TAC `(A:num->num) (m + 101000)`] THEN
    (CONJ_TAC THENL [USE_ARITH_TAC; AP_TERM_TAC THEN ARITH_TAC]);
    ALL_TAC] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(if WAND (WSHR s m) 1 = 0
     then emit_41 B (if on then 1 else 0) (IW (&3 pow (J m)))
            (IW (COL r on I0 J S m)) m (IW (&3 pow (I0 m))) e s
     else emit_41 B (if on then 1 else 0) (WSUB 0 (IW (&3 pow (J m))))
            (IW (COL r on I0 J S m)) m (IW (&3 pow (I0 m))) e s) =
    SOME (INL (UPD B (e + m + 2) (IW (CH on I0 J S m)),
               IW (COL r on I0 J S (SUC m)),m + 1))`
  SUBST1_TAC THENL
   [MP_TAC(SPECL [`B:num->num`; `on:bool`; `I0:num->num`; `J:num->num`;
      `S:num->bool`; `s:num`; `e:num`; `m:num`; `k:num`; `r:num`]
      EMIT_41) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num` o check (fun th ->
      can (find_term ((=) `SGN`)) (concl th))) THEN
    ASM_REWRITE_TAC[SGN] THEN DISCH_THEN SUBST1_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBST1_TAC(SYM IW_0) THEN REWRITE_TAC[IW_WSUB; INT_SUB_LZERO];
    ALL_TAC] THEN
  REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN REWRITE_TAC[ADD1] THEN
  REPEAT CONJ_TAC THENL
   [NARITH_TAC;
    X_GEN_TAC `h:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    ASM_CASES_TAC `h:num = m` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL [NARITH_TAC; USE_ARITH_TAC];
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; USE_ARITH_TAC];
    NARITH_TAC]);;

(* the records so far: below e, with codes L and mark type on, and a record  *)
(* for every (codes, type) in Q                                              *)

let RECAT = new_definition
 `RECAT A e x L on <=>
    10000000 <= x /\ x < e /\
    !B. (!p. 10000000 <= p /\ p < e ==> B p = (A:num->num) p)
        ==> REC B x L on`;;

let GEN_DEF = new_definition
 `GEN A cnt e (L:num->int list) (on:num->num) (Q:int list->num->bool) <=>
    10000000 <= e /\ e < 35000000 /\
    (!i. i < cnt ==> RECAT A e (A (2000000 + i)) (L (A (2000000 + i)))
                             (on (A (2000000 + i)))) /\
    (!c n. Q c n ==> ?i. i < cnt /\ L (A (2000000 + i)) = c /\
                         on (A (2000000 + i)) = n)`;;

let GEN_EMPTY = prove
 (`!A L on. GEN A 0 10000000 L on (\c n. F)`,
  REWRITE_TAC[GEN_DEF; LT] THEN CONV_TAC NUM_REDUCE_CONV);;

let GEN_EXT = prove
 (`!A B cnt e L on Q Q'.
     GEN A cnt e L on Q /\ cnt < 3000000 /\
     (!p. 2000000 <= p /\ p < 5000000 \/ 10000000 <= p /\ p < 35000000
          ==> B p = A p) /\
     (!c n. Q' c n ==> Q c n)
     ==> GEN B cnt e L on Q'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GEN_DEF; RECAT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < cnt ==> (B:num->num) (2000000 + i) = A (2000000 + i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `C:num->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (find_term ((=) `REC`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(Q:int list->num->bool) c n` MP_TAC THENL
     [ASM_SIMP_TAC[]; ASM_MESON_TAC[]]]);;

let GEN_ADD = prove
 (`!A B cnt e e' L on Q c n.
     GEN A cnt e L on Q /\ cnt < 2999999 /\ e < e' /\ e' < 35000000 /\
     RECAT B e' e c n /\ B (2000000 + cnt) = e /\
     (!p. 2000000 <= p /\ p < 2000000 + cnt \/ 10000000 <= p /\ p < e
          ==> B p = A p)
     ==> GEN B (cnt + 1) e' (\x. if x = e then c else L x)
             (\x. if x = e then n else on x)
             (\c' n'. Q c' n' \/ c' = c /\ n' = n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GEN_DEF; RECAT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < cnt ==> (B:num->num) (2000000 + i) = A (2000000 + i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < cnt ==> ~((A:num->num) (2000000 + i) = e)`
  ASSUME_TAC THENL [ASM_MESON_TAC[LT_REFL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:num = cnt` THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `i < cnt:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (find_term ((=) `on:num->num`)) (concl th) &&
      can (find_term ((=) `REC`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `C:num->num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) p` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`c':int list`; `n':num`] o
        check (fun th -> can (find_term ((=) `Q:int list->num->bool`))
                             (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC;
      EXISTS_TAC `cnt:num` THEN
      ASM_REWRITE_TAC[ARITH_RULE `cnt < cnt + 1`]]]);;

let OUTSIDE = new_definition
 `OUTSIDE A B <=>
    !p. ~(p = 100600) /\ ~(2000000 <= p /\ p < 5000000) /\
        ~(10000000 <= p /\ p < 35000000) ==> B p = (A:num->num) p`;;

let MATCHED = new_definition
 `MATCHED A k (I0:num->num) (J:num->num) <=>
    !h. h < k ==> A (100900 + h) = IW (&3 pow (I0 h)) /\
                  A (101000 + h) = IW (&3 pow (J h))`;;

let CODESET = new_definition
 `CODESET r on k I0 J S = CODES (COL r on I0 J S k) (CHI on I0 J S) (k - 1)`;;

let MATCHED_EXT = prove
 (`!A B k I0 J. MATCHED A k I0 J /\ k <= 7 /\
     (!p. 100900 <= p /\ p < 101100 ==> B p = A p) ==> MATCHED B k I0 J`,
  REWRITE_TAC[MATCHED] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `(B:num->num) (100900 + h) = A (100900 + h)`
      (fun th -> ASM_SIMP_TAC[th]);
    SUBGOAL_THEN `(B:num->num) (101000 + h) = A (101000 + h)`
      (fun th -> ASM_SIMP_TAC[th])] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* one record, once its words are there *)

let RECAT_CODES = prove
 (`!B r on k I0 J S e.
     10000000 <= e /\ e <= 34999900 /\ k <= 7 /\
     ALL CODE_OK (CODESET r on k I0 J S) /\
     B e = k + 16 * (if on then 1 else 0) /\
     B (e + 1) = IW (COL r on I0 J S k) /\
     (!h. h < k ==> B (e + h + 2) = IW (CH on I0 J S h))
     ==> RECAT B (e + k + 2) e (CODESET r on k I0 J S)
                 (if on then 1 else 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CODESET] THEN STRIP_TAC THEN
  REWRITE_TAC[RECAT; REC] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `C:num->num` THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`COL r on I0 J S k`; `CHI on I0 J S`; `k:num`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [COND_CASES_TAC THEN ARITH_TAC;
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) e` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) (e + 1)` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_REWRITE_TAC[]];
    X_GEN_TAC `h:num` THEN STRIP_TAC THEN REWRITE_TAC[CHI] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(B:num->num) (e + (h - 2) + 2)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `h - 2 + 2 = h` SUBST1_TAC THENL
       [ASM_ARITH_TAC; USE_ARITH_TAC];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let EMIT_27 = prove
 (`!A0 A r k on I0 J s cnt e L m Q.
     OUTSIDE A0 A /\ GEN A cnt e L m Q /\ MATCHED A0 k I0 J /\
     cnt < 2999999 /\ e <= 34999900 /\ k <= 7 /\ s < 128 /\
     ALL CODE_OK (CODESET r on k I0 J (SGN s))
     ==> WP (\y. ?B. y = INL (B,r,cnt + 1,e + k + 2,s + 1) /\
                     OUTSIDE A0 B /\
                     ?L m. GEN B (cnt + 1) (e + k + 2) L m
                       (\c n. Q c n \/ c = CODESET r on k I0 J (SGN s) /\
                                       n = if on then 1 else 0))
            (emit_27 A r k (if on then 1 else 0) cnt
               (IW (COL r on I0 J (SGN s) 0)) e s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `10000000 <= e` ASSUME_TAC THENL
   [ASM_MESON_TAC[GEN_DEF]; ALL_TAC] THEN
  REWRITE_TAC[sdef emit_defs "emit_27"; WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `on:bool`; `I0:num->num`; `J:num->num`;
    `SGN s`; `s:num`; `e:num`; `k:num`; `r:num`] EMIT_68) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM MATCHED] THEN MATCH_MP_TAC MATCHED_EXT THEN
    EXISTS_TAC `A0:num->num` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[OUTSIDE]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `x:num`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN RUN_TAC THEN
  REWRITE_TAC[ARITH_RULE `x * 16 + k = k + 16 * x`] THEN
  ABBREV_TAC `B = UPD (UPD (UPD C e (k + 16 * (if on then 1 else 0)))
      (e + 1) (IW (COL r on I0 J (SGN s) k))) (cnt + 2000000) e` THEN
  SUBGOAL_THEN
   `(B:num->num) (2000000 + cnt) = e /\
    B e = k + 16 * (if on then 1 else 0) /\
    B (e + 1) = IW (COL r on I0 J (SGN s) k) /\
    (!h. h < k ==> B (e + h + 2) = IW (CH on I0 J (SGN s) h)) /\
    (!p. ~(p = 2000000 + cnt) /\ ~(e <= p /\ p < e + k + 2)
         ==> B p = (A:num->num) p)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[UPD] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ADD_SYM];
      REWRITE_TAC[ARITH_RULE `~(e = e + 1)`] THEN COND_CASES_TAC THEN
      REWRITE_TAC[] THEN NARITH_TAC;
      COND_CASES_TAC THEN REWRITE_TAC[] THEN NARITH_TAC;
      X_GEN_TAC `h:num` THEN DISCH_TAC THEN
      REPEAT(COND_CASES_TAC THENL [NARITH_TAC; ALL_TAC]) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
      USE_ARITH_TAC]; ALL_TAC] THEN
  EXISTS_TAC `B:num->num` THEN
  REWRITE_TAC[GSYM ADD_ASSOC] THEN CONJ_TAC THENL
   [REWRITE_TAC[OUTSIDE] THEN X_GEN_TAC `p:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) p` THEN CONJ_TAC THENL
     [USE_ARITH_TAC; ASM_MESON_TAC[OUTSIDE]]; ALL_TAC] THEN
  EXISTS_TAC
   `\x. if x = e then CODESET r on k I0 J (SGN s)
        else (L:num->int list) x` THEN
  EXISTS_TAC
   `\x. if x = e then if on then 1 else 0 else (m:num->num) x` THEN
  MATCH_MP_TAC GEN_ADD THEN EXISTS_TAC `A:num->num` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ARITH_TAC; NARITH_TAC;
    MATCH_MP_TAC RECAT_CODES THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN USE_ARITH_TAC]);;

(* all choices of the signs *)

let ONES_IW = prove
 (`!r. r <= 14 ==> WSUB (3 EXP r) 1 DIV 2 = IW (VAL r (\i. &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `VAL r (\i. &1) = &((3 EXP r - 1) DIV 2)` SUBST1_TAC THENL
   [MP_TAC(SPEC `r:num` VAL_ONES) THEN
    SUBGOAL_THEN `?m. 3 EXP r = 2 * m + 1` (X_CHOOSE_TAC `m:num`) THENL
     [REWRITE_TAC[GSYM ADD1; GSYM ODD_EXISTS; ODD_EXP; ARITH]; ALL_TAC] THEN
    ASM_REWRITE_TAC[INT_OF_NUM_POW; ADD_SUB; GSYM INT_OF_NUM_ADD;
                    GSYM INT_OF_NUM_MUL] THEN
    SIMP_TAC[DIV_MULT; ARITH_EQ] THEN INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `3 EXP r <= 3 EXP 14 /\ 0 < 3 EXP r` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP; EXP_LT_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  SUBGOAL_THEN `(3 EXP r - 1) DIV 2 < 4782969` ASSUME_TAC THENL
   [UNDISCH_TAC `3 EXP r <= 4782969` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `IW (&((3 EXP r - 1) DIV 2)) = (3 EXP r - 1) DIV 2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC IW_NUM THEN NARITH_TAC; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN CONV_ASM W_CONV THEN REWRITE_TAC[]);;

let EMITTED = new_definition
 `EMITTED A0 B cnt Q <=>
    OUTSIDE A0 B /\ cnt <= 2999999 /\
    (cnt = 2999999 \/ ?L m. GEN B cnt (B 100600) L m Q)`;;

let EMIT = prove
 (`!A r k on I0 J cnt Q.
     EMITTED A A cnt Q /\ MATCHED A k I0 J /\ POWERS A /\
     0 < r /\ r <= 14 /\ k <= 7 /\
     (!S. ALL CODE_OK (CODESET r on k I0 J S))
     ==> WP (\(B,c). EMITTED A B c
               (\c n. Q c n \/ ?s. s < 2 EXP k /\
                                   c = CODESET r on k I0 J (SGN s) /\
                                   n = if on then 1 else 0))
            (emit A r k (if on then 1 else 0) cnt)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EMITTED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `2 EXP k <= 2 EXP 7` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP] THEN ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `WSHL 1 k = 2 EXP k` ASSUME_TAC THENL
   [REWRITE_TAC[WSHL; MULT_CLAUSES] THEN
    SUBGOAL_THEN `k MOD 64 = k` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN NARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MOD_LT THEN NARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `R = \s c n. Q c n \/
     ?s'. s' < s /\ c = CODESET r on k I0 J (SGN s') /\
          n = if on then 1 else 0` THEN
  REWRITE_TAC[sdef emit_defs "emit"; WP_OBIND] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[sdef emit_defs "emit_86"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,r':num,c,e,s). r' = r /\ s <= 2 EXP k /\
       OUTSIDE A B /\ c <= 2999999 /\
       (c = 2999999 \/ ?L m. GEN B c e L m (R (s:num)))`;
    `\(B:num->num,r':num,c:num,e:num,s). 2 EXP k - s`;
    `SUMP (\(B:num->num,c,e). OUTSIDE A B /\ c <= 2999999 /\
             (c = 2999999 \/ ?L m. GEN B c e L m (R (2 EXP k))))
          (\B. OUTSIDE A B)`;
    `emit_86_body k (if on then 1 else 0) (2 EXP k)`] ITER_WP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
    MAP_EVERY X_GEN_TAC
     [`B:num->num`; `r':num`; `c:num`; `e:num`; `s:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THENL
     [REWRITE_TAC[sdef emit_defs "emit_86_body"] THEN
      COND_CASES_TAC THEN
      ASM_REWRITE_TAC[LE_REFL; WP; SUMP] THEN BETAS_TAC THEN
      ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
    REWRITE_TAC[sdef emit_defs "emit_86_body"] THEN
    ASM_CASES_TAC `s < 2 EXP k` THENL
     [ALL_TAC;
      SUBGOAL_THEN `s = 2 EXP k` SUBST_ALL_TAC THENL
       [NARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[LT_REFL; WP; SUMP] THEN BETAS_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]] THEN
    ASM_CASES_TAC `2999999 <= c` THENL
     [ASM_REWRITE_TAC[WP; SUMP]; ALL_TAC] THEN
    ASM_CASES_TAC `e < 34999901` THENL
     [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP]] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(if (if on then 1 else 0) = 0
       then emit_27 B r k (if on then 1 else 0) c 0 e s
       else if WADD r 100500 < 35065536
            then emit_27 B r k (if on then 1 else 0) c
                   (WSUB (B (WADD r 100500)) 1 DIV 2) e s
            else NONE) =
      emit_27 B r k (if on then 1 else 0) c
        (IW (COL r on I0 J (SGN s) 0)) e s`
    SUBST1_TAC THENL
     [REWRITE_TAC[COL] THEN BOOL_CASES_TAC `on:bool` THEN
      REWRITE_TAC[ARITH_EQ; IW_0] THEN
      SUBGOAL_THEN `(B:num->num) (r + 100500) = 3 EXP r` ASSUME_TAC THENL
       [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (r + 100500)` THEN
        CONJ_TAC THENL
         [RULE_ASSUM_TAC(REWRITE_RULE[OUTSIDE]) THEN USE_ARITH_TAC;
          RULE_ASSUM_TAC(REWRITE_RULE[POWERS]) THEN
          ONCE_REWRITE_TAC[ADD_SYM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          NARITH_TAC]; ALL_TAC] THEN
      SUBGOAL_THEN `WADD r 100500 = r + 100500 /\ r + 100500 < 35065536`
        (fun th -> ASM_REWRITE_TAC[th]) THENL
       [CONV_ASM W_CONV THEN NARITH_TAC; ALL_TAC] THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[ONES_IW]; ALL_TAC] THEN
    MP_TAC(SPECL [`A:num->num`; `B:num->num`; `r:num`; `k:num`; `on:bool`;
      `I0:num->num`; `J:num->num`; `s:num`; `c:num`; `e:num`;
      `L:num->int list`; `m:num->num`; `(R:num->int list->num->bool) s`]
      EMIT_27) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN NARITH_TAC; ALL_TAC] THEN
    DISCH_THEN WP_USE_TAC THEN
    GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `C:num->num`
      (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
    REWRITE_TAC[SUMP] THEN BETAS_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\c' n. R s c' n \/ c' = CODESET r on k I0 J (SGN s) /\
                                      n = (if on then 1 else 0)) =
                  (R:num->int list->num->bool) (s + 1)`
    SUBST_ALL_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[FUN_EQ_THM] THEN
      REWRITE_TAC[ARITH_RULE `x < s + 1 <=> x < s \/ x = s`] THEN
      MESON_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [NARITH_TAC; NARITH_TAC; DISJ2_TAC THEN ASM_MESON_TAC[]; NARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `A:num->num,r:num,cnt:num,A 100600:num,0`) THEN
  BETAS_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_0] THEN
    SUBGOAL_THEN `(R:num->int list->num->bool) 0 = Q` SUBST1_TAC THENL
     [EXPAND_TAC "R" THEN REWRITE_TAC[LT; FUN_EQ_THM];
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM; SUMP; SUMCASE;
    WP] THEN BETAS_TAC THEN CONJ_TAC THENL
   [ALL_TAC; SIMP_TAC[WP; LE_REFL]] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `c:num`; `e:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[WP] THEN BETAS_TAC THEN
  (CONJ_TAC THENL
    [UNDISCH_TAC `OUTSIDE A B` THEN REWRITE_TAC[OUTSIDE; UPD] THEN
     MESON_TAC[];
     ASM_REWRITE_TAC[LE_REFL; UPD]]) THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`L:num->int list`; `m:num->num`] THEN
  MATCH_MP_TAC GEN_EXT THEN MAP_EVERY EXISTS_TAC
   [`B:num->num`; `(R:num->int list->num->bool) (2 EXP k)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [NARITH_TAC;
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
    EXPAND_TAC "R" THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* matchings: the scan of one word, and all words.                           *)
(* ------------------------------------------------------------------------- *)

let SCAN_NONE = prove
 (`!f i n. SCAN f i = NONE ==> SCAN f (i + n) = NONE`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[ADD_CLAUSES; SCAN; OBIND]);;

let MOD3_WORD = prove
 (`!x. x < 9223372036854775808 ==> WSUB x (WMUL (x DIV 3) 3) = x MOD 3`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:num`; `3`] DIVISION) THEN REWRITE_TAC[ARITH_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> LABEL_TAC "d" th) ASSUME_TAC) THEN
  SUBGOAL_THEN `x DIV 3 * 3 <= x` ASSUME_TAC THENL
   [REMOVE_THEN "d" MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  CONV_ASM W_CONV THEN REMOVE_THEN "d" MP_TAC THEN ARITH_TAC);;

let STACKED = new_definition
 `STACKED (A:num->num) sp ST <=> !h. h < sp ==> A (100800 + h) = ST h`;;

let POWER_AT = prove
 (`!A i. POWERS A /\ i < 15 ==> A (i + 100500) = IW (&3 pow i) /\
                                 A (i + 100500) = 3 EXP i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POWERS] THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[INT_OF_NUM_POW] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC IW_NUM THEN
  SUBGOAL_THEN `3 EXP i <= 3 EXP 14` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN ARITH_TAC);;

let POWER_IW = prove
 (`!A i. POWERS A /\ i < 15 ==> A (i + 100500) = IW (&3 pow i)`,
  MESON_TAC[POWER_AT]);;

let SCRATCHED = new_definition
 `SCRATCHED A B <=>
    !p. ~(100800 <= p /\ p < 101100) ==> B p = (A:num->num) p`;;

let SCRATCHED_UPD = prove
 (`!A B q v. SCRATCHED A B /\ 100800 <= q /\ q < 101100
             ==> SCRATCHED A (UPD B q v)`,
  REWRITE_TAC[SCRATCHED; UPD] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let POWERS_SCR = prove
 (`!A B. POWERS A /\ SCRATCHED A B ==> POWERS B`,
  REWRITE_TAC[POWERS; SCRATCHED] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) (100500 + i) = A (100500 + i)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_SIMP_TAC[]]);;

let SCANS = new_definition
 `SCANS A w i sp k <=>
    ?ST I0 J. SCAN (DIG w) i = SOME (sp,ST,k,I0,J) /\
              STACKED A sp ST /\ MATCHED A k I0 J`;;

let MATCHED_ADD = prove
 (`!A B k I0 J i j.
     MATCHED A k I0 J /\ k < 7 /\
     B (100900 + k) = IW (&3 pow i) /\ B (101000 + k) = IW (&3 pow j) /\
     (!p. 100900 <= p /\ p < 101100 /\ ~(p = 100900 + k) /\
          ~(p = 101000 + k) ==> B p = A p)
     ==> MATCHED B (k + 1) (UPD I0 k i) (UPD J k j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MATCHED; UPD] THEN STRIP_TAC THEN
  X_GEN_TAC `h:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `h:num = k` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `h < k:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (100900 + h) = A (100900 + h) /\
                B (101000 + h) = A (101000 + h)`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let SCAN_WORD = prove
 (`!A r w. POWERS A /\ r <= 14 /\ w < 4782969
     ==> WP (\(B,sp,i,k). SCRATCHED A B /\ i <= r /\
               (if i = r then SCANS B w r sp k else SCAN (DIG w) r = NONE))
            (matchings_56 r (A,0,0,0,w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef matchings_defs "matchings_56"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,sp,i,k,x). SCRATCHED A B /\ i <= r /\
        x = w DIV 3 EXP i /\ SCANS B w i sp k`;
    `\(B:num->num,sp:num,i,k:num,x:num). r - i:num`;
    `\(B,sp,i,k). SCRATCHED A B /\ i <= r /\
        (if i = r then SCANS B w r sp k else SCAN (DIG w) r = NONE)`;
    `matchings_56_body r`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN
    REWRITE_TAC[LE_0; EXP; DIV_1; SCRATCHED; SCANS; SCAN; STACKED;
                MATCHED] THEN
    MAP_EVERY EXISTS_TAC [`\h:num. 0`; `\h:num. 0`; `\h:num. 0`] THEN
    REWRITE_TAC[LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC
   [`B:num->num`; `sp:num`; `i:num`; `k:num`; `x:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "x") MP_TAC))) THEN
  ASM_CASES_TAC `i:num = r` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[sdef matchings_defs "matchings_56_body"] THEN
    ASM_REWRITE_TAC[LT_REFL; WP; SUMP]; ALL_TAC] THEN
  SUBGOAL_THEN `i < r:num` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SCANS; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`ST:num->num`; `I0:num->num`; `J:num->num`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `SCANOK (DIG w) i (sp,ST,k,I0,J)` MP_TAC THENL
   [MATCH_MP_TAC SCAN_OK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SCANOK] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x < 4782969` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LET_TRANS THEN EXISTS_TAC `w:num` THEN
    ASM_REWRITE_TAC[DIV_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `x MOD 3 = DIG w i /\ x DIV 3 = w DIV 3 EXP (i + 1)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIG; DIV_DIV; EXP_ADD; EXP_1]; ALL_TAC] THEN
  REMOVE_THEN "x" (K ALL_TAC) THEN
  MP_TAC(SPEC `x:num` MOD3_WORD) THEN ANTS_TAC THENL
   [NARITH_TAC; DISCH_TAC] THEN
  REWRITE_TAC[sdef matchings_defs "matchings_56_body"] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `SCAN (DIG w) (i + 1) =
     if DIG w i = 1 then SOME (sp + 1,UPD ST sp i,k,I0,J)
     else if DIG w i = 2
     then if sp = 0 then NONE
          else SOME (sp - 1,ST,k + 1,UPD I0 k i,UPD J k (ST (sp - 1)))
     else SOME (sp,ST,k,I0,J)` MP_TAC THENL
   [ASM_REWRITE_TAC[GSYM ADD1; SCAN; OBIND]; ALL_TAC] THEN
  ASM_CASES_TAC `DIG w i = 1` THENL
   [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN RUN_TAC THEN
    REWRITE_TAC[SCANS] THEN CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SCRATCHED_UPD THEN ASM_REWRITE_TAC[] THEN NARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [NARITH_TAC; REWRITE_TAC[]] THEN
    MAP_EVERY EXISTS_TAC [`UPD ST sp i`; `I0:num->num`; `J:num->num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `STACKED B sp ST` THEN REWRITE_TAC[STACKED; UPD] THEN
      REWRITE_TAC[ARITH_RULE `100800 + h = sp + 100800 <=> h = sp`] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_ARITH_TAC;
      MATCH_MP_TAC MATCHED_EXT THEN EXISTS_TAC `B:num->num` THEN
      ASM_REWRITE_TAC[UPD] THEN CONJ_TAC THENL [NARITH_TAC; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      NARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `DIG w i = 2` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN RUN_TAC THEN
    ASM_REWRITE_TAC[SCANS] THEN
    CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
    CONJ_TAC THENL [NARITH_TAC; ASM_MESON_TAC[]]] THEN
  ASM_CASES_TAC `sp = 0` THENL
   [ASM_REWRITE_TAC[WP; SUMP] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`DIG w`; `i + 1`; `r - (i + 1)`] SCAN_NONE) THEN
    ASM_SIMP_TAC[ARITH_RULE `i < r ==> (i + 1) + r - (i + 1) = r`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `POWERS B` ASSUME_TAC THENL
   [ASM_MESON_TAC[POWERS_SCR]; ALL_TAC] THEN
  SUBGOAL_THEN `B (i + 100500) = IW (&3 pow i)` ASSUME_TAC THENL
   [MATCH_MP_TAC POWER_IW THEN ASM_REWRITE_TAC[] THEN NARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `j = (ST:num->num) (sp - 1)` THEN
  SUBGOAL_THEN `j < i:num` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sp - 1` o check (fun th ->
      can (find_term ((=) `(ST:num->num) h < i`)) (concl th))) THEN
    ANTS_TAC THENL [NARITH_TAC; SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `B (j + 100500) = IW (&3 pow j)` ASSUME_TAC THENL
   [MATCH_MP_TAC POWER_IW THEN ASM_REWRITE_TAC[] THEN NARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (sp + 100799) = j` ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN UNDISCH_TAC `STACKED B sp ST` THEN
    REWRITE_TAC[STACKED] THEN DISCH_THEN(MP_TAC o SPEC `sp - 1`) THEN
    ANTS_TAC THENL [NARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    AP_TERM_TAC THEN NARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `C = UPD B (k + 100900) (IW (&3 pow i))` THEN
  SUBGOAL_THEN `!p. ~(p = k + 100900) ==> C p = (B:num->num) p`
  ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `C (sp + 100799) = j /\ C (j + 100500) = IW (&3 pow j) /\
                C (k + 100900) = IW (&3 pow i)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) (sp + 100799)` THEN
      CONJ_TAC THENL [USE_ARITH_TAC; ASM_REWRITE_TAC[]];
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) (j + 100500)` THEN
      CONJ_TAC THENL [USE_ARITH_TAC; ASM_REWRITE_TAC[]];
      EXPAND_TAC "C" THEN REWRITE_TAC[UPD]]; ALL_TAC] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[] THEN RUN_TAC THEN ASM_REWRITE_TAC[] THEN
  RUN_TAC THEN
  REWRITE_TAC[SCANS] THEN CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SCRATCHED_UPD THEN CONJ_TAC THENL
     [EXPAND_TAC "C" THEN MATCH_MP_TAC SCRATCHED_UPD THEN
      ASM_REWRITE_TAC[] THEN NARITH_TAC; NARITH_TAC]; ALL_TAC] THEN
  CONJ_TAC THENL [NARITH_TAC; REWRITE_TAC[]] THEN
  MAP_EVERY EXISTS_TAC [`ST:num->num`; `UPD I0 k i`; `UPD J k j`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [UNDISCH_TAC `STACKED B sp ST` THEN REWRITE_TAC[STACKED; UPD] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) (100800 + h)` THEN
    CONJ_TAC THEN USE_ARITH_TAC;
    MATCH_MP_TAC MATCHED_ADD THEN EXISTS_TAC `B:num->num` THEN
    ASM_REWRITE_TAC[UPD] THEN REPEAT CONJ_TAC THENL
     [NARITH_TAC;
      COND_CASES_TAC THENL [NARITH_TAC; ALL_TAC] THEN
      ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[];
      COND_CASES_TAC THEN REWRITE_TAC[] THEN NARITH_TAC;
      REPEAT STRIP_TAC THEN COND_CASES_TAC THENL [NARITH_TAC; ALL_TAC] THEN
      USE_ARITH_TAC]]);;

let COL_EXT = prove
 (`!r on I0 J S S' k. (!h. h < k ==> (S h <=> S' h))
     ==> COL r on I0 J S k = COL r on I0 J S' k`,
  REPLICATE_TAC 6 GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[COL] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `COL r on I0 J S k = COL r on I0 J S' k /\
                (S (k:num) <=> S' k)`
   (fun th -> REWRITE_TAC[th; TT]) THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC;
                  ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let CODES_EXT = prove
 (`!col ch ch' n. (!i. 2 <= i /\ i < n + 2 ==> ch i = ch' i)
                  ==> CODES col ch n = CODES col ch' n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[CODES] THEN DISCH_TAC THEN
  SUBGOAL_THEN `CODES col ch n = CODES col ch' n /\
                (ch:num->int) (n + 2) = ch' (n + 2)`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC;
                  ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let CODESET_EXT = prove
 (`!r on k I0 J S S'. (!h. h < k ==> (S h <=> S' h))
     ==> CODESET r on k I0 J S = CODESET r on k I0 J S'`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CODESET] THEN
  MP_TAC(SPECL [`r:num`; `on:bool`; `I0:num->num`; `J:num->num`;
    `S:num->bool`; `S':num->bool`; `k:num`] COL_EXT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC CODES_EXT THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[CHI; CH; TT] THEN
  SUBGOAL_THEN `(S:num->bool) (i - 2) <=> S' (i - 2)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; REWRITE_TAC[]]);;

(* the records of all words below w *)

let WANTED = new_definition
 `WANTED r w c n <=>
    ?w' ST k I0 J S.
       0 < w' /\ w' < w /\ SCAN (DIG w') r = SOME (0,ST,k,I0,J) /\
       c = CODESET r (DIG w' (r - 1) = 2) k I0 J S /\
       n = if DIG w' (r - 1) = 2 then 1 else 0`;;

let WANTED_ONE = prove
 (`!r. WANTED r 1 = (\c n. F)`,
  REWRITE_TAC[FUN_EQ_THM; WANTED] THEN
  REWRITE_TAC[ARITH_RULE `~(0 < w /\ w < 1)`; GSYM CONJ_ASSOC] THEN
  MESON_TAC[ARITH_RULE `~(0 < w /\ w < 1)`]);;

let WANTED_NONE = prove
 (`!r w c n. (!ST k I0 J. ~(SCAN (DIG w) r = SOME (0,ST,k,I0,J)))
             ==> (WANTED r (w + 1) c n ==> WANTED r w c n)`,
  REWRITE_TAC[WANTED; ARITH_RULE `x < w + 1 <=> x < w \/ x = w`] THEN
  MESON_TAC[]);;

let WANTED_NEXT = prove
 (`!r w ST k I0 J on c n.
     SCAN (DIG w) r = SOME (0,ST,k,I0,J) /\ k <= 7 /\
     (DIG w (r - 1) = 2 <=> on)
     ==> (WANTED r (w + 1) c n
          ==> WANTED r w c n \/
              ?s. s < 2 EXP k /\ c = CODESET r on k I0 J (SGN s) /\
                  n = if on then 1 else 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[WANTED; ARITH_RULE `x < w + 1 <=> x < w \/ x = w`] THEN
  DISCH_THEN(X_CHOOSE_THEN `v:num` MP_TAC) THEN
  ASM_CASES_TAC `v:num = w` THENL
   [ALL_TAC; ASM_REWRITE_TAC[] THEN MESON_TAC[]] THEN
  ASM_REWRITE_TAC[LT_REFL; injectivity "option"; PAIR_EQ] THEN
  STRIP_TAC THEN DISJ2_TAC THEN
  MP_TAC(SPECL [`S:num->bool`; `k:num`] SGN_EXISTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `s:num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    can (find_term ((=) `k':num`)) (concl th) && is_eq (concl th) &&
    type_of (lhs (concl th)) = `:num` && is_var (lhs (concl th)))) THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th ->
    is_eq (concl th) && type_of (lhs (concl th)) = `:num->num` &&
    is_var (rhs (concl th))))) THEN
  MATCH_MP_TAC CODESET_EXT THEN ASM_SIMP_TAC[]);;

let MSIDE = new_definition
 `MSIDE A B <=>
    !p. ~(p = 100600) /\ ~(100800 <= p /\ p < 101100) /\
        ~(2000000 <= p /\ p < 5000000) /\
        ~(10000000 <= p /\ p < 35000000) /\ ~(p = 35065503)
        ==> B p = (A:num->num) p`;;

let OUTSIDE_REFL = prove
 (`!A. OUTSIDE A A`,
  REWRITE_TAC[OUTSIDE]);;

let EMITTED_MONO = prove
 (`!A B c Q Q'. EMITTED A B c Q /\ (!c n. Q' c n ==> Q c n)
                ==> EMITTED B B c Q'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EMITTED] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[OUTSIDE_REFL] THEN
  DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`L:num->int list`; `m:num->num`] THEN
  MATCH_MP_TAC GEN_EXT THEN
  MAP_EVERY EXISTS_TAC [`B:num->num`; `Q:int list->num->bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let MATCHINGS_58 = prove
 (`!B r w cnt sp i k.
     POWERS B /\ 0 < r /\ r <= 14 /\ 0 < w /\ w < 3 EXP r /\ i <= r /\
     (if i = r then SCANS B w r sp k else SCAN (DIG w) r = NONE) /\
     EMITTED B B cnt (WANTED r w)
     ==> WP (\y. ?C c. y = INL (C,c,w + 1) /\ OUTSIDE B C /\
                       EMITTED C C c (WANTED r (w + 1)))
            (matchings_58 B sp i k cnt r w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `3 EXP r <= 3 EXP 14` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  SUBGOAL_THEN `WADD w 1 = w + 1` ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[sdef matchings_defs "matchings_58"] THEN
  SUBGOAL_THEN
   `(!ST k I0 J. ~(SCAN (DIG w) r = SOME (0,ST,k,I0,J)))
    ==> WP (\y. ?C c. y = INL (C,c,w + 1) /\ OUTSIDE B C /\
                      EMITTED C C c (WANTED r (w + 1)))
           (SOME (INL (B,cnt,w + 1))
            :(((num->num)#num#num)+((num->num)#num))option)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[WP] THEN
    MAP_EVERY EXISTS_TAC [`B:num->num`; `cnt:num`] THEN
    REWRITE_TAC[OUTSIDE_REFL] THEN MATCH_MP_TAC EMITTED_MONO THEN
    MAP_EVERY EXISTS_TAC [`B:num->num`; `WANTED r w`] THEN
    ASM_SIMP_TAC[WANTED_NONE]; ALL_TAC] THEN
  ASM_CASES_TAC `i:num = r` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `SCANS`)) (concl th))) THEN
    ASM_SIMP_TAC[distinctness "option"]] THEN
  UNDISCH_THEN `i:num = r` SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `SCANS`)) (concl th))) THEN
  REWRITE_TAC[SCANS; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`ST:num->num`; `I0:num->num`; `J:num->num`] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `sp = 0` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ]] THEN
  UNDISCH_THEN `sp = 0` SUBST_ALL_TAC THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_imp o concl)) THEN
  ABBREV_TAC `on <=> DIG w (r - 1) = 2` THEN
  MP_TAC(SPECL [`DIG w`; `r:num`; `ST:num->num`; `k:num`; `I0:num->num`;
                `J:num->num`] SCAN_MATCH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `k <= 7` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`B:num->num`; `r - 1`] POWER_AT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r - 1 + 100500 = r + 100499` SUBST1_TAC THENL
   [NARITH_TAC; DISCH_THEN(ASSUME_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN `3 EXP (r - 1) <= 3 EXP 13` MP_TAC THENL
   [REWRITE_TAC[LE_EXP] THEN NARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  RUN_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`r:num`; `w:num`] DIG_TOP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> SUBGOAL_THEN `w < 3 EXP (r - 1) * 2 <=> ~on`
    SUBST1_TAC THENL [REWRITE_TAC[th] THEN ARITH_TAC; ALL_TAC]) THEN
  MP_TAC(SPECL [`B:num->num`; `r:num`; `k:num`; `on:bool`; `I0:num->num`;
    `J:num->num`; `cnt:num`; `WANTED r w`] EMIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN REWRITE_TAC[CODESET] THEN
    MATCH_MP_TAC CODES_OK THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!r (f:(num->num)#num->(((num->num)#num#num)+
                                       ((num->num)#num))option).
     (if ~on then OBIND (emit B r k 0 cnt) f
      else OBIND (emit B r k 1 cnt) f) =
     OBIND (emit B r k (if on then 1 else 0) cnt) f`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN BOOL_CASES_TAC `on:bool` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  FIRST_X_ASSUM WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `c:num`] THEN DISCH_TAC THEN
  REWRITE_TAC[WP] THEN
  MAP_EVERY EXISTS_TAC [`C:num->num`; `c:num`] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `C:num->num`)) (concl th))) THEN
    REWRITE_TAC[EMITTED] THEN SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC EMITTED_MONO THEN
  FIRST_X_ASSUM(fun th ->
    if not (can (find_term ((=) `C:num->num`)) (concl th))
    then failwith "other" else EXISTS_TAC `B:num->num` THEN
    EXISTS_TAC (rand (concl th)) THEN CONJ_TAC THENL
     [ACCEPT_TAC th; ALL_TAC]) THEN
  REWRITE_TAC[] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC WANTED_NEXT THEN
  EXISTS_TAC `ST:num->num` THEN ASM_REWRITE_TAC[]);;

let MSIDE_OUTSIDE = prove
 (`!A B C. MSIDE A B /\ OUTSIDE B C ==> MSIDE A C`,
  REWRITE_TAC[MSIDE; OUTSIDE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) p` THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MSIDE_SCRATCHED = prove
 (`!A B C. MSIDE A B /\ SCRATCHED B C ==> MSIDE A C`,
  REWRITE_TAC[MSIDE; SCRATCHED] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) p` THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let MSIDE_POWERS = prove
 (`!A B. MSIDE A B /\ POWERS A ==> POWERS B`,
  REWRITE_TAC[POWERS; MSIDE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) (100500 + i) = A (100500 + i)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_SIMP_TAC[]]);;

let EMITTED_SCRATCHED = prove
 (`!B C cnt Q. EMITTED B B cnt Q /\ SCRATCHED B C ==> EMITTED C C cnt Q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EMITTED; OUTSIDE_REFL; SCRATCHED] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
  SUBGOAL_THEN `(C:num->num) 100600 = B 100600` SUBST1_TAC THENL
   [USE_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`L:num->int list`; `m:num->num`] THEN
  MATCH_MP_TAC GEN_EXT THEN
  MAP_EVERY EXISTS_TAC [`B:num->num`; `Q:int list->num->bool`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let SAVED = prove
 (`!B C D. SCRATCHED B C /\ OUTSIDE C D ==> D 35065503 = B 35065503`,
  REWRITE_TAC[SCRATCHED; OUTSIDE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(C:num->num) 35065503` THEN
  CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let MATCHINGS = prove
 (`!A r x30.
     POWERS A /\ 0 < r /\ r <= 14
     ==> WP (\(B,c). MSIDE A B /\ EMITTED B B c (WANTED r (3 EXP r)))
            (matchings A r x30)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `3 EXP r <= 3 EXP 14 /\ 0 < 3 EXP r` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP; EXP_LT_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  REWRITE_TAC[sdef matchings_defs "matchings"] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `A1 = UPD (UPD A 35065503 x30) 100600 10000000` THEN
  SUBGOAL_THEN `MSIDE A A1 /\ A1 100600 = 10000000 /\ A1 35065503 = x30`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[MSIDE; UPD] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `A1 (r + 100500) = 3 EXP r` ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[POWER_AT] `POWERS A /\ i < 15
                                  ==> A (i + 100500) = 3 EXP i`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[MSIDE_POWERS]; NARITH_TAC]; ALL_TAC] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[WP_OBIND] THEN
  REWRITE_TAC[sdef matchings_defs "matchings_77"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,c:num,w). MSIDE A B /\ B 35065503 = x30 /\
        0 < w /\ w <= 3 EXP r /\ EMITTED B B c (WANTED r w)`;
    `\(B:num->num,c:num,w). 3 EXP r - w`;
    `\(B,c). MSIDE A B /\ B 35065503 = x30 /\
             EMITTED B B c (WANTED r (3 EXP r))`;
    `matchings_77_body r (3 EXP r)`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `A1:num->num,0,1`) THEN BETAS_TAC THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[WANTED_ONE; EMITTED; OUTSIDE_REFL; GEN_EMPTY] THEN
      NARITH_TAC; ALL_TAC] THEN
    DISCH_THEN WP_USE_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[WP]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `c:num`; `w:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef matchings_defs "matchings_77_body"] THEN
  ASM_CASES_TAC `w < 3 EXP r` THENL
   [ALL_TAC;
    SUBGOAL_THEN `w = 3 EXP r` SUBST_ALL_TAC THENL
     [NARITH_TAC; ASM_REWRITE_TAC[LT_REFL; WP; SUMP]]] THEN
  SUBGOAL_THEN `POWERS B` ASSUME_TAC THENL
   [ASM_MESON_TAC[MSIDE_POWERS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `r:num`; `w:num`] SCAN_WORD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN NARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `sp:num`; `i:num`; `k:num`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`C:num->num`; `r:num`; `w:num`; `c:num`; `sp:num`; `i:num`;
                `k:num`] MATCHINGS_58) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[POWERS_SCR]; ASM_MESON_TAC[EMITTED_SCRATCHED]];
    ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `D:num->num` (X_CHOOSE_THEN `c':num`
    (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC))) THEN
  REWRITE_TAC[SUMP] THEN BETAS_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[MSIDE_SCRATCHED; MSIDE_OUTSIDE];
    ASM_MESON_TAC[SAVED];
    ARITH_TAC; NARITH_TAC; NARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* The records support the indices of a consistent set K, with both signs.   *)
(* ------------------------------------------------------------------------- *)

let INDICES = new_definition
 `INDICES r K k <=> ?c. c IN K /\ IDX r c = k`;;

let INDICES_LT = prove
 (`!r K k. 0 < r /\ INDICES r K k ==> k < (3 EXP (r - 1) + 1) DIV 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INDICES] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `c:num->int`] IDX_LT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`3 EXP (r - 1)`,`x:num`) THEN ARITH_TAC);;

let PSET = new_definition
 `PSET r K = \z. CODE_OK z /\ INDICES r K (num_of_int (abs z))`;;

let KOKP_PSET = prove
 (`!r K. KOKP (PSET r K)`,
  REWRITE_TAC[KOKP; PSET] THEN SIMP_TAC[CODE_OK_NEG; INT_ABS_NEG]);;

let WANTED_FOR = prove
 (`!r Lv c on neg.
     RECORD_FOR r Lv c on neg
     ==> ?cs e. WANTED r (3 EXP r) cs (if on then 1 else 0) /\
                MEM e cs /\ num_of_int (abs e) = IDX r c /\
                (on ==> (e < &0 <=> neg)) /\
                !e'. MEM e' cs ==> Lv (num_of_int (abs e'))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RECORD_FOR; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`w:num`; `ST:num->num`; `k:num`; `I0:num->num`;
                       `J:num->num`; `S:num->bool`; `e:int`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`CODESET r on k I0 J S`; `e:int`] THEN
  ASM_REWRITE_TAC[CODESET] THEN REWRITE_TAC[WANTED] THEN
  MAP_EVERY EXISTS_TAC [`w:num`; `ST:num->num`; `k:num`; `I0:num->num`;
                        `J:num->num`; `S:num->bool`] THEN
  ASM_REWRITE_TAC[CODESET]);;

let ABS_NUM_EQ = prove
 (`!x y. num_of_int (abs x) = num_of_int (abs y) ==> abs x = abs y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `abs x` INT_OF_NUM_OF_INT) THEN
  MP_TAC(SPEC `abs y` INT_OF_NUM_OF_INT) THEN
  ASM_REWRITE_TAC[INT_ABS_POS] THEN MESON_TAC[]);;

let GEN_CODES = prove
 (`!A cnt e L on Q i.
     GEN A cnt e L on Q /\ i < cnt ==> ALL CODE_OK (L (A (2000000 + i)))`,
  REWRITE_TAC[GEN_DEF; RECAT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < cnt:num`)) THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `A:num->num`) THEN
  REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP REC_FACTS) THEN
  SIMP_TAC[]);;

let GEN_FOR = prove
 (`!A cnt e L on r K c on' neg.
     GEN A cnt e L on (WANTED r (3 EXP r)) /\
     RECORD_FOR r (INDICES r K) c on' neg
     ==> ?j d. j < cnt /\ ALL (PSET r K) (L (A (2000000 + j))) /\
               on (A (2000000 + j)) = (if on' then 1 else 0) /\
               MEM d (L (A (2000000 + j))) /\
               num_of_int (abs d) = IDX r c /\ (on' ==> (d < &0 <=> neg))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP WANTED_FOR) THEN
  DISCH_THEN(X_CHOOSE_THEN `cs:int list` (X_CHOOSE_THEN `d:int`
    STRIP_ASSUME_TAC)) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`cs:int list`; `if on' then 1 else 0`] o
    last o CONJUNCTS o GEN_REWRITE_RULE I [GEN_DEF]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`j:num`; `d:int`] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`A:num->num`; `cnt:num`; `e:num`; `L:num->int list`;
    `on:num->num`; `WANTED r (3 EXP r)`; `j:num`] GEN_CODES) THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM; PSET] THEN ASM_SIMP_TAC[]);;

let GEN_SUPP = prove
 (`!A cnt e L on r K.
     GEN A cnt e L on (WANTED r (3 EXP r)) /\ 0 < r /\ KOK r K
     ==> SUPP (PSET r K) (\i. A (2000000 + i)) L on cnt`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUPP] THEN X_GEN_TAC `z:int` THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [PSET] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [INDICES] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!c. c IN K ==> INDICES r K (IDX r c)` ASSUME_TAC THENL
   [REWRITE_TAC[INDICES] THEN MESON_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`r:num`; `K:(num->int)->bool`; `INDICES r K`;
      `c:num->int`; `z:int < &0`] MARK_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`z:int`; `&0:int`] ABS_NUM_EQ) THEN
      ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN INT_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(SPECL [`A:num->num`; `cnt:num`; `e:num`; `L:num->int list`;
      `on:num->num`; `r:num`; `K:(num->int)->bool`; `c:num->int`; `T`;
      `z:int < &0`] GEN_FOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`
      (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `d:int = z` SUBST_ALL_TAC THENL
     [MP_TAC(SPECL [`d:int`; `z:int`] ABS_NUM_EQ) THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `d:int < &0 <=> z < &0` THEN INT_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[ARITH_EQ];
    DISCH_TAC THEN
    MP_TAC(SPECL [`r:num`; `K:(num->int)->bool`; `INDICES r K`;
      `c:num->int`; `F`] MARK_OFF) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      MP_TAC(SPECL [`z:int`; `&0:int`] ABS_NUM_EQ) THEN
      ASM_REWRITE_TAC[INT_ABS_NUM; NUM_OF_INT_OF_NUM] THEN ASM_INT_ARITH_TAC;
      DISCH_TAC] THEN
    MP_TAC(SPECL [`A:num->num`; `cnt:num`; `e:num`; `L:num->int list`;
      `on:num->num`; `r:num`; `K:(num->int)->bool`; `c:num->int`; `F`;
      `F`] GEN_FOR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`
      (X_CHOOSE_THEN `d:int` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `d:int`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`d:int`; `z:int`] ABS_NUM_EQ) THEN ASM_REWRITE_TAC[] THEN
    ASM_INT_ARITH_TAC]);;

(* what a state speaks of: the table at the positions in P, the first n      *)
(* places of the list, and the records                                       *)

let STATE_SAME = prove
 (`!P A B L on n.
     STATE P A L on n /\ KOKP P /\
     (!z. P z ==> B (SLOT z) = A (SLOT z)) /\
     (!j. j < n ==> B (5000000 + j) = A (5000000 + j)) /\
     (!p. 10000000 <= p /\ p < 35000000 ==> B p = A p)
     ==> STATE P B L on n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j < n ==> WORK B j = WORK A j` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WORK]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `RECS A L on n` THEN REWRITE_TAC[RECS] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN
    DISCH_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC REC_EXT THEN
    EXISTS_TAC `A:num->num` THEN ASM_SIMP_TAC[];
    MP_TAC(SPECL [`WORK B`; `WORK A`; `L:num->int list`; `on:num->num`;
      `n:num`] SUMS_EXT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    UNDISCH_TAC `TABS P A (WORK A) L on n` THEN
    REWRITE_TAC[TABS] THEN DISCH_TAC THEN
    X_GEN_TAC `z:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `SUPP P (WORK A) L on n` THEN REWRITE_TAC[SUPP] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:int` THEN
    ASM_CASES_TAC `(P:int->bool) z` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[]]]);;

(* count and reduce, for all sets P at the same time                         *)

let COUNT_STATE = prove
 (`!A L on n nc P x30 c.
     RECS A L on n /\ KOKP P /\ nc <= 797162 /\
     SUPP P (WORK A) L on n /\ (!z. P z ==> num_of_int (abs z) < nc)
     ==> WP (\(B,v). STATE P B L on n /\ QUIET 0 35065504 A B)
            (count A n nc x30 c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:num->num`; `L:num->int list`; `on:num->num`; `n:num`;
    `nc:num`; `P:int->bool`; `x30:num`; `c:num`] COUNT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[STATE] THEN
  SUBGOAL_THEN `!j. j < n ==> WORK A j = WORK B j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP WORK_QUIET) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RECS]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LISTED_QUIET];
    MP_TAC(SPECL [`WORK A`; `WORK B`; `L:num->int list`; `on:num->num`;
      `n:num`] SUMS_EXT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    UNDISCH_TAC `TABS P B (WORK A) L on n` THEN
    REWRITE_TAC[TABS] THEN DISCH_TAC THEN
    X_GEN_TAC `z:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `SUPP P (WORK A) L on n` THEN REWRITE_TAC[SUPP] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:int` THEN
    ASM_CASES_TAC `(P:int->bool) z` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        can (find_term ((=) `WORK B`)) (concl th) &&
        is_forall (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        can (find_term ((=) `WORK B`)) (concl th) &&
        is_forall (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC) THEN
      ASM_REWRITE_TAC[]]]);;

let WP_ALL = prove
 (`!H q s (r:((num->num)#num)option).
     (?P:int->bool. H P) /\
     (!P. H P ==> WP (\(B,k). q P B k /\ s B k) r)
     ==> WP (\(B,k). (!P. H P ==> q P B k) /\ s B k) r`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `P0:int->bool`) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!P. WP (\(B,k). (H P ==> q (P:int->bool) B k) /\ s B k)
           (r:((num->num)#num)option)`
  MP_TAC THENL
   [X_GEN_TAC `P:int->bool` THEN
    ASM_CASES_TAC `(H:(int->bool)->bool) P` THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `P:int->bool`);
      FIRST_X_ASSUM(MP_TAC o SPEC `P0:int->bool`)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN SIMP_TAC[];
    DISCH_THEN(MP_TAC o MATCH_MP WP_FORALL) THEN
    DISCH_THEN WP_USE_TAC THEN MESON_TAC[]]);;

let COUNT_ALL = prove
 (`!H A L on n nc x30 c.
     (?P. H P) /\ RECS A L on n /\ nc <= 797162 /\
     (!P. H P ==> KOKP P /\ SUPP P (WORK A) L on n /\
                  !z. P z ==> num_of_int (abs z) < nc)
     ==> WP (\(B,v). (!P. H P ==> STATE P B L on n) /\ QUIET 0 35065504 A B)
            (count A n nc x30 c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(int->bool)->bool`;
    `\P (B:num->num) (v:num). STATE P B L on n`;
    `\(B:num->num) (v:num). QUIET 0 35065504 A B`;
    `count A n nc x30 c`] WP_ALL) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; REPEAT STRIP_TAC] THEN
  MATCH_MP_TAC COUNT_STATE THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME
    `(H:(int->bool)->bool) P'`)) THEN SIMP_TAC[]);;

let REDUCE_ALL = prove
 (`!H A L on n x30 c.
     (?P. H P) /\ (!P. H P ==> STATE P A L on n /\ KOKP P)
     ==> WP (\(B,k). (!P. H P ==> STATE P B L on k) /\
                     k <= n /\ QUIET n 35065504 A B)
            (reduce A n x30 c)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(int->bool)->bool`;
    `\P (B:num->num) (k:num). STATE P B L on k`;
    `\(B:num->num) (k:num). k <= n /\ QUIET n 35065504 A B`;
    `reduce A n x30 c`] WP_ALL) THEN
  BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; REPEAT STRIP_TAC] THEN
  MATCH_MP_TAC REDUCE THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* One configuration.  SAFE: what is not touched after the preparation for a *)
(* ring size.  READY: a memory with the saved table and list put back is in  *)
(* a good state, for every consistent set.                                   *)
(* ------------------------------------------------------------------------- *)

let SAFE = new_definition
 `SAFE A B <=>
    !p. p < 101500 \/ 2000000 <= p /\ p < 5000000 \/
        8000000 <= p /\ p < 9594323 \/ 10000000 <= p /\ p < 35000000
        ==> B p = (A:num->num) p`;;

let SAFE_TRANS = prove
 (`!A B C. SAFE A B /\ SAFE B C ==> SAFE A C`,
  REWRITE_TAC[SAFE] THEN MESON_TAC[]);;

let RESTORED = new_definition
 `RESTORED (A:num->num) B cnt <=>
    (!i. i < 1594323 ==> B (251415 + i) = A (8000000 + i)) /\
    (!i. i < cnt ==> B (5000000 + i) = A (2000000 + i)) /\
    (!p. 10000000 <= p /\ p < 35000000 ==> B p = A p)`;;

let READY = new_definition
 `READY A (D:num->num) r cnt <=>
    POWERS A /\ (!i. i < 100000 ==> A i = D i) /\ cnt < 2999999 /\
    ?L on. !K B. KOK r K /\ RESTORED A B cnt
                 ==> STATE (PSET r K) B L on cnt`;;

let READY_SAFE = prove
 (`!A B D r cnt. READY A D r cnt /\ SAFE A B ==> READY B D r cnt`,
  REPEAT GEN_TAC THEN REWRITE_TAC[READY; SAFE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `POWERS A` THEN REWRITE_TAC[POWERS] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (100500 + i)` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) i` THEN
    CONJ_TAC THENL [USE_ARITH_TAC; ASM_SIMP_TAC[]];
    MAP_EVERY EXISTS_TAC [`L:num->int list`; `on:num->num`] THEN
    MAP_EVERY X_GEN_TAC [`K:(num->int)->bool`; `C:num->num`] THEN
    REWRITE_TAC[RESTORED] THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[RESTORED] THEN
    ASM_SIMP_TAC[] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let HALF_POW = prove
 (`!A r. POWERS A /\ 0 < r /\ r <= 14
         ==> A (r + 100499) = 3 EXP (r - 1) /\
             0 < (3 EXP (r - 1) + 1) DIV 2 /\
             (3 EXP (r - 1) + 1) DIV 2 <= 797162 /\
             3 EXP (r - 1) <= 1594323`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:num->num`; `r - 1`] POWER_AT) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `r - 1 + 100500 = r + 100499` SUBST1_TAC THENL
   [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o CONJUNCT2)] THEN
  SUBGOAL_THEN `3 EXP (r - 1) <= 3 EXP 13 /\ 0 < 3 EXP (r - 1)` MP_TAC THENL
   [REWRITE_TAC[LE_EXP; EXP_LT_0] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SPEC_TAC(`3 EXP (r - 1)`,`x:num`) THEN
  ARITH_TAC);;

let VERDICT = new_definition
 `VERDICT r KI T2 m2 <=>
    (!k:num. ~KI k) \/
    ~(m2 = 0) /\ !d. VALIDCOL T2 m2 d ==> ~KI (IDX r (RCOL r d))`;;

let TABLE_AT = new_definition
 `TABLE_AT D t r m <=> TABOK (\i. D (t + i)) m /\ r <= m /\
                       t + m <= 100000`;;

(* the number of live colourings *)

let MAIN_140 = prove
 (`!A nc. nc <= 797162
          ==> WP (\x. x = 0 ==> !i. i < nc ==> A (1048576 + i) = 0)
                 (main_140 A nc (0,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef main_defs "main_140"] THEN
  MP_TAC(ISPECL
   [`\(k,x). k <= nc /\ x <= k /\
             (x = 0 ==> !i. i < k ==> (A:num->num) (1048576 + i) = 0)`;
    `\(k:num,x:num). nc - k`;
    `\x. x = 0 ==> !i. i < nc ==> (A:num->num) (1048576 + i) = 0`;
    `main_140_body A nc`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN REWRITE_TAC[LE_0; LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `x:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef main_defs "main_140_body"] THEN
  ASM_CASES_TAC `k:num = nc` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[LT_REFL; WP; SUMP];
    ALL_TAC] THEN
  SUBGOAL_THEN `k < nc:num` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `WADD k 1048576 = 1048576 + k /\ WADD k 1 = k + 1 /\
                WADD x 1 = x + 1 /\ 1048576 + k < 35065536`
   (fun th -> ASM_REWRITE_TAC[th]) THENL
   [REWRITE_TAC[ARITH_RULE `1048576 + k = k + 1048576`] THEN
    REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC WADD_SMALL) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN
  REPEAT CONJ_TAC THEN TRY NARITH_TAC THEN
  REWRITE_TAC[ARITH_RULE `i < k + 1 <=> i < k \/ i = k`;
              ARITH_RULE `~(x + 1 = 0)`] THEN
  ASM_MESON_TAC[]);;

(* the memory after the copies, the marks of the table and the sweeps        *)

let RESTORE = prove
 (`!A B1 B2 cnt.
     cnt < 2999999 /\
     (!i. i < 1594323 ==> B1 (251415 + i) = A (8000000 + i)) /\
     (!i. i < 251415 \/ 251415 + 1594323 <= i ==> B1 i = A i) /\
     (!i. i < cnt ==> B2 (5000000 + i) = B1 (2000000 + i)) /\
     (!i. i < 5000000 \/ 5000000 + cnt <= i ==> B2 i = B1 i)
     ==> SAFE A B2 /\ RESTORED A B2 cnt`,
  REPEAT GEN_TAC THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN REWRITE_TAC[SAFE; RESTORED] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B1:num->num) p` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B1:num->num) (251415 + i)` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B1:num->num) (2000000 + i)` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B1:num->num) p` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let QUIET_SAFE = prove
 (`!n k A B. QUIET n k A B /\ n <= 2999999 /\ k <= 35065536 ==> SAFE A B`,
  REWRITE_TAC[QUIET; SAFE] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* the registers saved in the frame of main *)

let SAVE5 = new_definition
 `SAVE5 (A:num->num) w0 w1 w2 w3 w4 <=>
    A 35065531 = w0 /\ A 35065532 = w1 /\ A 35065533 = w2 /\
    A 35065534 = w3 /\ A 35065535 = w4`;;

let SAVES_SAFE = prove
 (`!A q v. 35065504 <= q /\ q < 35065536 ==> SAFE A (UPD A q v)`,
  REWRITE_TAC[SAFE; UPD] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let PSET_LIVE = prove
 (`!r K A L on n z. STATE (PSET r K) A L on n /\ PSET r K z
                    ==> ~(A (SLOT z) = 0)`,
  REWRITE_TAC[STATE; TABS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `PSET r K z`)) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[W63_POS]);;

let INDEX_POS = prove
 (`!r K k. 0 < r /\ r <= 14 /\ INDICES r K k
           ==> PSET r K (&k) /\ SLOT (&k) = 1048576 + k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `k < 797162` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[INDICES]) THEN ASM_MESON_TAC[IDX_BOUND];
    ASM_SIMP_TAC[SLOT_NUM; PSET; INT_ABS_NUM; NUM_OF_INT_OF_NUM]]);;

let KOK_EMPTY = prove
 (`!r. KOK r {}`,
  REWRITE_TAC[KOK; CONSISTENT; NOT_IN_EMPTY; EMPTY_SUBSET]);;

let INDICES_EMPTY = prove
 (`!r k. ~INDICES r {} k`,
  REWRITE_TAC[INDICES; NOT_IN_EMPTY]);;

(* the marks of a table: they leave the positions of K alone *)

let POST_STATE = prove
 (`!A B T0 m r K L on n v.
     STATE (PSET r K) A L on n /\ POST A T0 m r 0 (B,v) /\
     (!d. VALIDCOL T0 m d ==> ~INDICES r K (IDX r (RCOL r d)))
     ==> v = 0 /\ STATE (PSET r K) B L on n /\ SAFE A B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[POST] THEN STRIP_TAC THEN
  UNDISCH_THEN `v = 0` SUBST_ALL_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC STATE_SAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[KOKP_PSET] THEN
    SUBGOAL_THEN `n <= 2999999` ASSUME_TAC THENL
     [ASM_MESON_TAC[STATE; RECS]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `z:int` THEN DISCH_TAC THEN
      FIRST_ASSUM(MP_TAC o REWRITE_RULE[PSET]) THEN STRIP_TAC THEN
      ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    REWRITE_TAC[SAFE] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* what comes after the sweeps: the live colourings against the contract     *)

let AFTER = prove
 (`!A B D r cnt k t m m2 K L on x12.
     READY A D r cnt /\ SAFE A B /\ 0 < r /\ r <= 14 /\ KOK r K /\
     STATE (PSET r K) B L on k /\
     D (t + m) = m2 /\ t + m + 1 + m2 <= 100000 /\
     (~(m2 = 0) ==> TABLE_AT D (t + m + 1) r m2) /\
     (x12 = 0
      ==> !i. i < (3 EXP (r - 1) + 1) DIV 2 ==> B (1048576 + i) = 0)
     ==> WP (SUMP (\(C,r',x,cnt'). r' = r /\ cnt' = cnt /\
                     x = t + m + 1 + m2 /\ READY C D r cnt /\
                     VERDICT r (INDICES r K) (\i. D (t + m + 1 + i)) m2)
                  (\(C:num->num,v). ~(v = 0)))
         (if t + m < 35065536
          then let x24 = B (t + m) in
               if x12 = 0
               then SOME (INL (B,r,WADD (WADD (t + m) 1) x24,cnt))
               else if x24 = 0 then SOME (INR (B,1))
               else OBIND (colourings B (WADD (t + m) 1) x24 r 1)
                    (\(A,x0). if x0 = 0
                              then SOME (INL (A,r,
                                     WADD (WADD (t + m) 1) x24,cnt))
                              else SOME (INR (A,2)))
          else NONE)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `READY B D r cnt` ASSUME_TAC THENL
   [ASM_MESON_TAC[READY_SAFE]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (t + m) = m2 /\
                (!i. i < 100000 ==> B i = D i) /\ POWERS B`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[READY]) THEN
    MP_TAC(ARITH_RULE `t + m + 1 + m2 <= 100000 ==> t + m < 100000`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `t + m < 35065536 /\ WADD (t + m) 1 = t + m + 1 /\
                WADD (t + m + 1) m2 = t + m + 1 + m2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    CONV_ASM W_CONV THEN REWRITE_TAC[GSYM ADD_ASSOC]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN ASM_REWRITE_TAC[VERDICT] THEN
    DISJ1_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`r:num`; `K:(num->int)->bool`; `j:num`] INDEX_POS) THEN
    MP_TAC(SPECL [`r:num`; `K:(num->int)->bool`; `j:num`] INDICES_LT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r:num`; `K:(num->int)->bool`; `B:num->num`;
      `L:num->int list`; `on:num->num`; `k:num`; `&j:int`] PSET_LIVE) THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp (concl th) &&
    can (find_term ((=) `TABLE_AT`)) (concl th))) THEN
  ASM_REWRITE_TAC[TABLE_AT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:num->num`; `\i. (D:num->num) ((t + m + 1) + i)`;
                `m2:num`; `r:num`; `t + m + 1`; `1`] COLOURINGS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN BETAS_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
    DISCH_THEN WP_USE_TAC] THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `v:num`] THEN
  REWRITE_TAC[POST; ARITH_EQ] THEN STRIP_TAC THEN
  ASM_CASES_TAC `v = 0` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN REWRITE_TAC[ARITH_EQ]] THEN
  UNDISCH_THEN `v = 0` SUBST_ALL_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC o check (is_conj o concl)) THEN
  REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC READY_SAFE THEN EXISTS_TAC `B:num->num` THEN
    ASM_REWRITE_TAC[SAFE] THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[VERDICT] THEN DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `d:num->num` THEN DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ZEROAT B r d` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM ADD_ASSOC];
      REWRITE_TAC[ZEROAT]] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:int` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`r:num`; `K:(num->int)->bool`; `B:num->num`;
      `L:num->int list`; `on:num->num`; `k:num`; `e:int`] PSET_LIVE) THEN
    ASM_REWRITE_TAC[PSET]]);;

let SAVED_TAC =
  REPEAT(W(fun (_,w) -> MATCH_MP_TAC SAFE_TRANS THEN
    EXISTS_TAC (rand(rator(rator(rand w)))) THEN
    CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC SAVES_SAFE THEN ARITH_TAC])) THEN
  REWRITE_TAC[SAFE];;

let MAIN_99 = prove
 (`!A D r cnt t m m2 b c K.
     READY A D r cnt /\ 0 < r /\ r <= 14 /\ TABLE_AT D t r m /\
     KOK r K /\
     (!d. VALIDCOL (\i. D (t + i)) m d
          ==> ~INDICES r K (IDX r (RCOL r d))) /\
     D (t + m) = m2 /\ t + m + 1 + m2 <= 100000 /\
     (~(m2 = 0) ==> TABLE_AT D (t + m + 1) r m2)
     ==> WP (SUMP (\(B,r',x,cnt'). r' = r /\ cnt' = cnt /\
                     x = t + m + 1 + m2 /\ READY B D r cnt /\
                     VERDICT r (INDICES r K) (\i. D (t + m + 1 + i)) m2)
                  (\(B:num->num,v). ~(v = 0)))
            (main_99 A b c r m r t ((3 EXP (r - 1) + 1) DIV 2) cnt)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[TABLE_AT] (ASSUME `TABLE_AT D t r m`)) THEN
  STRIP_TAC THEN
  MP_TAC(REWRITE_RULE[READY] (ASSUME `READY A D r cnt`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `L:num->int list`
      (X_CHOOSE_TAC `on:num->num`))))) THEN
  MP_TAC(SPECL [`A:num->num`; `r:num`] HALF_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef main_defs "main_99"; WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `251415`; `8000000`; `1594323`] COPY) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `B1:num->num` THEN STRIP_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B1:num->num`; `5000000`; `2000000`; `cnt:num`] COPY) THEN
  ANTS_TAC THENL [NARITH_TAC; DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `B2:num->num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:num->num`; `B1:num->num`; `B2:num->num`; `cnt:num`]
    RESTORE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `STATE (PSET r K) B2 L on cnt` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `READY B2 D r cnt` ASSUME_TAC THENL
   [ASM_MESON_TAC[READY_SAFE]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B2:num->num`; `\i. (D:num->num) (t + i)`; `m:num`; `r:num`;
                `t:num`; `0`] COLOURINGS) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `READY B2 D r cnt` THEN REWRITE_TAC[READY] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN BETAS_TAC THEN
    REPEAT STRIP_TAC THEN USE_ARITH_TAC;
    DISCH_THEN WP_USE_TAC] THEN
  MAP_EVERY X_GEN_TAC [`B3:num->num`; `v:num`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`B2:num->num`; `B3:num->num`; `\i. (D:num->num) (t + i)`;
    `m:num`; `r:num`; `K:(num->int)->bool`; `L:num->int list`;
    `on:num->num`; `cnt:num`; `v:num`] POST_STATE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `B4 = UPD (UPD (UPD (UPD B3 35065531 (WADD b 786432))
     35065532 r) 35065533 (WADD b 8388608)) 35065534 r` THEN
  SUBGOAL_THEN
   `SAFE B3 B4 /\ STATE (PSET r K) B4 L on cnt /\
    B4 35065531 = WADD b 786432 /\ B4 35065532 = r /\
    B4 35065533 = WADD b 8388608 /\ B4 35065534 = r`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B4" THEN REPEAT CONJ_TAC THENL
     [SAVED_TAC;
      REPEAT(MATCH_MP_TAC STATE_SAVE THEN REWRITE_TAC[KOKP_PSET; ARITH]) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[UPD; ARITH_EQ]; REWRITE_TAC[UPD; ARITH_EQ];
      REWRITE_TAC[UPD; ARITH_EQ]; REWRITE_TAC[UPD; ARITH_EQ]]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`PSET r K`; `B4:num->num`; `L:num->int list`; `on:num->num`;
    `cnt:num`; `c + 4 * 741`; `c:num`] REDUCE) THEN
  ASM_REWRITE_TAC[KOKP_PSET] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B5:num->num`; `k:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. 35065504 <= p ==> (B5:num->num) p = B4 p` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QUIET_AT THEN
    MAP_EVERY EXISTS_TAC [`cnt:num`; `35065504`] THEN ASM_REWRITE_TAC[] THEN
    NARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN
  SUBGOAL_THEN `SAFE A B5` ASSUME_TAC THENL
   [SUBGOAL_THEN `SAFE B4 B5` ASSUME_TAC THENL
     [MATCH_MP_TAC QUIET_SAFE THEN
      MAP_EVERY EXISTS_TAC [`cnt:num`; `35065504`] THEN
      ASM_REWRITE_TAC[] THEN NARITH_TAC; ASM_MESON_TAC[SAFE_TRANS]];
    ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B5:num->num`; `(3 EXP (r - 1) + 1) DIV 2`] MAIN_140) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `x12:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `WADD t m = t + m` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC AFTER THEN
  MAP_EVERY EXISTS_TAC [`A:num->num`; `k:num`; `L:num->int list`;
    `on:num->num`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* All configurations.  The address of a configuration in the data: r, m,    *)
(* the table of m rows, m2 and the table with the contract of m2 rows.       *)
(* ------------------------------------------------------------------------- *)

let NEXTCF = new_definition
 `NEXTCF (D:num->num) x = x + D (x + 1) + 3 + D (x + D (x + 1) + 2)`;;

let CONFAT = new_definition
 `CONFAT (D:num->num) x <=>
    0 < D x /\ D x <= 14 /\ TABLE_AT D (x + 2) (D x) (D (x + 1)) /\
    NEXTCF D x < 100000 /\
    (~(D (x + D (x + 1) + 2) = 0)
     ==> TABLE_AT D (x + D (x + 1) + 3) (D x) (D (x + D (x + 1) + 2)))`;;

let CHAIN = define
 `(CHAIN D x [] <=> D x = 0) /\
  (CHAIN D x (CONS y l) <=> y = x /\ CONFAT D x /\ CHAIN D (NEXTCF D x) l)`;;

let CHECKED = new_definition
 `CHECKED D x <=>
    !K. KOK (D x) K /\
        (!d. VALIDCOL (\i. D ((x + 2) + i)) (D (x + 1)) d
             ==> ~INDICES (D x) K (IDX (D x) (RCOL (D x) d)))
        ==> VERDICT (D x) (INDICES (D x) K)
              (\i. D ((x + 2) + D (x + 1) + 1 + i)) (D (x + D (x + 1) + 2))`;;

let MAIN_99_ALL = prove
 (`!A D x cnt b c.
     READY A D (D x) cnt /\ CONFAT D x
     ==> WP (SUMP (\(B,r',x',cnt'). r' = D x /\ cnt' = cnt /\
                     x' = NEXTCF D x /\ READY B D (D x) cnt /\
                     CHECKED D x)
                  (\(B:num->num,v). ~(v = 0)))
            (main_99 A b c (D x) (D (x + 1)) (D x) (x + 2)
               ((3 EXP (D x - 1) + 1) DIV 2) cnt)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONFAT; NEXTCF] THEN STRIP_TAC THEN
  ABBREV_TAC `r = (D:num->num) x` THEN
  ABBREV_TAC `m = (D:num->num) (x + 1)` THEN
  ABBREV_TAC `m2 = (D:num->num) (x + m + 2)` THEN
  ABBREV_TAC `HYP = \K. KOK r K /\
      !d. VALIDCOL (\i. D ((x + 2) + i)) m d
          ==> ~INDICES r K (IDX r (RCOL r d))` THEN
  SUBGOAL_THEN
   `!K. WP (SUMP (\(B,r',x',cnt'). (r' = r /\ cnt' = cnt /\
                     x' = x + m + 3 + m2 /\ READY B D r cnt) /\
                     ((HYP:((num->int)->bool)->bool) K ==>
                      VERDICT r (INDICES r K)
                                  (\i. D ((x + 2) + m + 1 + i)) m2))
                  (\(B:num->num,v). ~(v = 0)))
            (main_99 A b c r m r (x + 2) ((3 EXP (r - 1) + 1) DIV 2) cnt)`
  MP_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN
     `?K'. (HYP:((num->int)->bool)->bool) K' /\ (HYP K ==> K' = K)`
    STRIP_ASSUME_TAC THENL
     [ASM_CASES_TAC `(HYP:((num->int)->bool)->bool) K` THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      EXISTS_TAC `{}:(num->int)->bool` THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "HYP" THEN REWRITE_TAC[KOK_EMPTY; INDICES_EMPTY];
      ALL_TAC] THEN
    UNDISCH_TAC `(HYP:((num->int)->bool)->bool) K'` THEN
    FIRST_ASSUM(fun th ->
      GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV) [SYM th]) THEN
    BETA_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`A:num->num`; `D:num->num`; `r:num`; `cnt:num`; `x + 2`;
      `m:num`; `m2:num`; `b:num`; `c:num`; `K':(num->int)->bool`]
      MAIN_99) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `(x + 2) + m = x + m + 2`;
                  ARITH_RULE `(x + 2) + m + 1 = x + m + 3`] THEN
      ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `x + m + 3 + m2 < 100000` THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ; RIGHT_IMP_FORALL_THM] (MESON[WP_MONO]
      `(!x. p x ==> q x) ==> WP (p:V->bool) r ==> WP q r`)) THEN
    MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM; SUMP] THEN
    BETAS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `K':(num->int)->bool = K` (SUBST1_TAC o SYM) THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP WP_FORALL) THEN
  MATCH_MP_TAC(MESON[WP_MONO]
    `(!x. p x ==> q x) ==> WP (p:V->bool) r ==> WP q r`) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM; SUMP] THEN
  BETAS_TAC THEN REWRITE_TAC[FORALL_AND_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[CHECKED] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXPAND_TAC "HYP" THEN ASM_REWRITE_TAC[]);;

let MAIN_BASE = new_definition
 `MAIN_BASE A D r cnt <=>
    POWERS A /\ (!i. i < 100000 ==> A i = (D:num->num) i) /\
    (~(r = 0) ==> READY A D r cnt)`;;

let MEMBASE = new_definition
 `MEMBASE A D <=> POWERS A /\ !i. i < 100000 ==> A i = (D:num->num) i`;;

let MEMBASE_SAME = prove
 (`!A B D. MEMBASE A D /\ (!p. p < 100515 ==> B p = A p) ==> MEMBASE B D`,
  REWRITE_TAC[MEMBASE; POWERS] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `(B:num->num) (100500 + i) = A (100500 + i)`
      (fun th -> ASM_SIMP_TAC[th]);
    SUBGOAL_THEN `(B:num->num) i = A i` (fun th -> ASM_SIMP_TAC[th])] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* the records are a list for the sets PSET r K *)

let GEN_LISTED = prove
 (`!A B cnt e L on Q.
     GEN A cnt e L on Q /\ cnt <= 2999999 /\
     (!i. i < cnt ==> B (5000000 + i) = A (2000000 + i)) /\
     (!p. 10000000 <= p /\ p < 35000000 ==> B p = A p)
     ==> RECS B L on cnt`,
  REWRITE_TAC[GEN_DEF; RECAT; RECS] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `j < cnt:num`) o
    check (fun th -> can (find_term ((=) `REC`)) (concl th))) THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let GEN_SETS = prove
 (`!A B cnt e L on r.
     GEN A cnt e L on (WANTED r (3 EXP r)) /\ 0 < r /\ r <= 14 /\
     (!i. i < cnt ==> B (5000000 + i) = A (2000000 + i))
     ==> !P. (?K. KOK r K /\ P = PSET r K)
             ==> KOKP P /\ SUPP P (WORK B) L on cnt /\
                 !z. P z ==> num_of_int (abs z) <
                             (3 EXP (r - 1) + 1) DIV 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `K:(num->int)->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  REWRITE_TAC[KOKP_PSET] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`A:num->num`; `cnt:num`; `e:num`; `L:num->int list`;
      `on:num->num`; `r:num`; `K:(num->int)->bool`] GEN_SUPP) THEN
    ASM_REWRITE_TAC[SUPP] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:int` THEN
    ASM_CASES_TAC `PSET r K z` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[WORK] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
      ASM_SIMP_TAC[WORK] THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[PSET] THEN ASM_MESON_TAC[INDICES_LT]]);;

let ONLY_UP = new_definition
 `ONLY_UP (A:num->num) B <=> !p. p < 35065531 ==> B p = A p`;;

let SAVED_UP = prove
 (`!A q v. 35065531 <= q ==> ONLY_UP A (UPD A q v)`,
  REWRITE_TAC[ONLY_UP; UPD] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let UP_TRANS = prove
 (`!A B C. ONLY_UP A B /\ ONLY_UP B C ==> ONLY_UP A C`,
  REWRITE_TAC[ONLY_UP] THEN MESON_TAC[]);;

let ONLY_UP_TAC =
  REPEAT(W(fun (_,w) -> MATCH_MP_TAC UP_TRANS THEN
    EXISTS_TAC (rand(rator(rator(rand w)))) THEN
    CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC SAVED_UP THEN ARITH_TAC])) THEN
  REWRITE_TAC[ONLY_UP];;

(* after the matchings: the list copied, two registers saved *)

let NEW_START = prove
 (`!A B C C1 D r n.
     MEMBASE A D /\ MSIDE A B /\ 0 < r /\ r <= 14 /\ n < 2999999 /\
     EMITTED B B n (WANTED r (3 EXP r)) /\
     (!i. i < n ==> C (5000000 + i) = B (2000000 + i)) /\
     (!i. i < 5000000 \/ 5000000 + n <= i ==> C i = B i) /\
     ONLY_UP C C1
     ==> MEMBASE C1 D /\
         ?L on. RECS C1 L on n /\
                !P. (?K. KOK r K /\ P = PSET r K)
                    ==> KOKP P /\ SUPP P (WORK C1) L on n /\
                        !z. P z ==> num_of_int (abs z) <
                                    (3 EXP (r - 1) + 1) DIV 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ONLY_UP]) THEN CONJ_TAC THENL
   [MATCH_MP_TAC MEMBASE_SAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(C:num->num) p` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) p` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `MSIDE A B` THEN REWRITE_TAC[MSIDE] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [EMITTED]) THEN
  ASM_SIMP_TAC[ARITH_RULE `n < 2999999 ==> ~(n = 2999999)`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `L:num->int list` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `on:num->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(!i. i < n ==> (C1:num->num) (5000000 + i) = B (2000000 + i)) /\
    (!p. 10000000 <= p /\ p < 35000000 ==> C1 p = B p)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(C:num->num) (5000000 + i)`;
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(C:num->num) p`] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC GEN_LISTED THEN
    MAP_EVERY EXISTS_TAC
     [`B:num->num`; `(B:num->num) 100600`; `WANTED r (3 EXP r)`] THEN
    ASM_SIMP_TAC[LT_IMP_LE];
    MATCH_MP_TAC GEN_SETS THEN
    MAP_EVERY EXISTS_TAC [`B:num->num`; `(B:num->num) 100600`] THEN
    ASM_REWRITE_TAC[]]);;

(* the table and the list saved *)

let NEW_READY = prove
 (`!E F1 G D L on r n k.
     MEMBASE E D /\ k <= n /\ n < 2999999 /\
     (!P. (?K. KOK r K /\ P = PSET r K) ==> STATE P E L on k) /\
     (!i. i < k ==> F1 (2000000 + i) = E (5000000 + i)) /\
     (!i. i < 2000000 \/ 2000000 + k <= i ==> F1 i = E i) /\
     (!i. i < 1594323 ==> G (8000000 + i) = F1 (251415 + i)) /\
     (!i. i < 8000000 \/ 8000000 + 1594323 <= i ==> G i = F1 i)
     ==> READY G D r k`,
  REPEAT GEN_TAC THEN CONV_TAC(ONCE_DEPTH_CONV NUM_ADD_CONV) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `MEMBASE G D` MP_TAC THENL
   [MATCH_MP_TAC MEMBASE_SAME THEN EXISTS_TAC `E:num->num` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(F1:num->num) p` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REWRITE_TAC[MEMBASE; READY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`L:num->int list`; `on:num->num`] THEN
  MAP_EVERY X_GEN_TAC [`K:(num->int)->bool`; `Z:num->num`] THEN
  REWRITE_TAC[RESTORED] THEN STRIP_TAC THEN
  MATCH_MP_TAC STATE_SAME THEN EXISTS_TAC `E:num->num` THEN
  REWRITE_TAC[KOKP_PSET] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    X_GEN_TAC `z:int` THEN REWRITE_TAC[PSET] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    DISCH_THEN(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN
    REWRITE_TAC[LE_EXISTS] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` ASSUME_TAC)
      ASSUME_TAC) THEN
    SUBGOAL_THEN `i < 1594323` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(F1:num->num) (2000000 + j)` THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
                    ASM_SIMP_TAC[]];
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(F1:num->num) p` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let QUIET_BASE = prove
 (`!n k A B D. MEMBASE A D /\ QUIET n k A B ==> MEMBASE B D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEMBASE_SAME THEN
  EXISTS_TAC `A:num->num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  UNDISCH_TAC `QUIET n k A B` THEN REWRITE_TAC[QUIET] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let UP_BASE = prove
 (`!A B D. MEMBASE A D /\ ONLY_UP A B ==> MEMBASE B D`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEMBASE_SAME THEN
  EXISTS_TAC `A:num->num` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ONLY_UP]) THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let MAIN_BODY = prove
 (`!A D r cnt x b c.
     MAIN_BASE A D r cnt /\ CONFAT D x
     ==> WP (SUMP (\(B,r',x',cnt'). MAIN_BASE B D r' cnt' /\
                     x' = NEXTCF D x /\ CHECKED D x)
                  (\(B:num->num,v). ~(v = 0)))
            (main_161_body b c (A,r,x,cnt))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAIN_BASE] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONFAT]) THEN
  REWRITE_TAC[NEXTCF] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x < 100000 /\ x + 1 < 100000` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x + D (x + 1) + 3 + D (x + D (x + 1) + 2) < 100000` THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(A:num->num) x = D x /\ A (x + 1) = D (x + 1)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`A:num->num`; `(D:num->num) x`] HALF_POW) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `WADD x 1 = x + 1 /\ WADD x 2 = x + 2 /\ x < 35065536 /\
                x + 1 < 35065536 /\ ~(D x = 0) /\
                WADD (D x) 100499 = D x + 100499 /\ D x + 100499 < 35065536 /\
                WADD (3 EXP (D x - 1)) 1 = 3 EXP (D x - 1) + 1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC WADD_SMALL) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[sdef main_defs "main_161_body"] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!B cnt. READY B D (D x) cnt
      ==> WP (SUMP (\(B,r',x',cnt'). (POWERS B /\
                       (!i. i < 100000 ==> B i = D i) /\
                       (~(r' = 0) ==> READY B D r' cnt')) /\
                     x' = x + D (x + 1) + 3 + D (x + D (x + 1) + 2) /\
                     CHECKED D x)
                  (\(B:num->num,v). ~(v = 0)))
             (main_99 B b c (D x) (D (x + 1)) (D x) (x + 2)
                ((3 EXP (D x - 1) + 1) DIV 2) cnt)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`B:num->num`; `D:num->num`; `x:num`; `cnt':num`; `b:num`;
                  `c:num`] MAIN_99_ALL) THEN
    ASM_REWRITE_TAC[NEXTCF] THEN
    MATCH_MP_TAC(MESON[WP_MONO]
      `(!x. p x ==> q x) ==> WP (p:V->bool) r ==> WP q r`) THEN
    MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM; SUMP] THEN
    BETAS_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[READY]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_imp (concl th) &&
    can (find_term ((=) `READY`)) (concl th))) THEN
  REWRITE_TAC[WP_OBIND] THEN
  ABBREV_TAC `r1 = (D:num->num) x` THEN
  ABBREV_TAC `nc = (3 EXP (r1 - 1) + 1) DIV 2` THEN
  ABBREV_TAC `A1 = UPD (UPD A 35065531 (WADD b 786432)) 35065532 r1` THEN
  SUBGOAL_THEN `ONLY_UP A A1 /\ (A1:num->num) 35065531 = WADD b 786432 /\
                A1 35065532 = r1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN CONJ_TAC THENL
     [ONLY_UP_TAC; REWRITE_TAC[UPD; ARITH_EQ]]; ALL_TAC] THEN
  SUBGOAL_THEN `MEMBASE A1 D` ASSUME_TAC THENL
   [MATCH_MP_TAC UP_BASE THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[MEMBASE]; ALL_TAC] THEN
  MP_TAC(SPECL [`A1:num->num`; `r1:num`; `c + 4 * 659`] MATCHINGS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `MEMBASE A1 D` THEN SIMP_TAC[MEMBASE];
    DISCH_THEN WP_USE_TAC] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `n:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) 35065531 = A1 35065531 /\
                B 35065532 = A1 35065532` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `MSIDE A1 B` THEN REWRITE_TAC[MSIDE] THEN
    DISCH_THEN(fun th -> CONJ_TAC THEN MATCH_MP_TAC th) THEN ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `n = 2999999` THENL
   [ASM_REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN REWRITE_TAC[ARITH_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `n < 2999999` ASSUME_TAC THENL
   [UNDISCH_TAC `EMITTED B B n (WANTED r1 (3 EXP r1))` THEN
    REWRITE_TAC[EMITTED] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `5000000`; `2000000`; `n:num`] COPY) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `C:num->num` THEN STRIP_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  ABBREV_TAC `C1 = UPD (UPD C 35065531 (WADD b 786432)) 35065532 r1` THEN
  SUBGOAL_THEN `ONLY_UP C C1 /\ (C1:num->num) 35065531 = WADD b 786432 /\
                C1 35065532 = r1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "C1" THEN CONJ_TAC THENL
     [ONLY_UP_TAC; REWRITE_TAC[UPD; ARITH_EQ]]; ALL_TAC] THEN
  MP_TAC(SPECL [`A1:num->num`; `B:num->num`; `C:num->num`; `C1:num->num`;
    `D:num->num`; `r1:num`; `n:num`] NEW_START) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ASSUME `(3 EXP (r1 - 1) + 1) DIV 2 = nc`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `L:num->int list`
    (X_CHOOSE_THEN `on:num->num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `?P. ?K. KOK r1 K /\ P = PSET r1 K` ASSUME_TAC THENL
   [MESON_TAC[KOK_EMPTY]; ALL_TAC] THEN
  MP_TAC(SPECL [`\P. ?K. KOK r1 K /\ P = PSET r1 K`; `C1:num->num`;
    `L:num->int list`; `on:num->num`; `n:num`; `nc:num`; `c + 4 * 681`;
    `c:num`] COUNT_ALL) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `D1:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(D1:num->num) 35065531 = C1 35065531 /\
                D1 35065532 = C1 35065532` (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC QUIET_AT THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065504`] THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `MEMBASE D1 D` ASSUME_TAC THENL
   [MATCH_MP_TAC QUIET_BASE THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065504`; `C1:num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  ABBREV_TAC `D2 = UPD (UPD (UPD (UPD (UPD D1 35065531 (WADD b 786432))
    35065532 r1) 35065533 (WADD b 8388608)) 35065534 (D (x + 1)))
    35065535 r1` THEN
  SUBGOAL_THEN
   `ONLY_UP D1 D2 /\ (D2:num->num) 35065531 = WADD b 786432 /\
    D2 35065532 = r1 /\ D2 35065533 = WADD b 8388608 /\
    D2 35065534 = D (x + 1) /\ D2 35065535 = r1 /\
    !P. (?K. KOK r1 K /\ P = PSET r1 K) ==> STATE P D2 L on n /\ KOKP P`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D2" THEN CONJ_TAC THENL [ONLY_UP_TAC; ALL_TAC] THEN
    REPEAT(CONJ_TAC THENL [REWRITE_TAC[UPD; ARITH_EQ]; ALL_TAC]) THEN
    X_GEN_TAC `P:int->bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `?K. KOK r1 K /\ P = PSET r1 K` THEN
      ASM_SIMP_TAC[];
      DISCH_TAC] THEN
    REPEAT(MATCH_MP_TAC STATE_SAVE THEN ASM_REWRITE_TAC[ARITH]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `MEMBASE D2 D` ASSUME_TAC THENL
   [MATCH_MP_TAC UP_BASE THEN EXISTS_TAC `D1:num->num` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`\P. ?K. KOK r1 K /\ P = PSET r1 K`; `D2:num->num`;
    `L:num->int list`; `on:num->num`; `n:num`; `c + 4 * 691`;
    `c:num`] REDUCE_ALL) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISCH_THEN WP_USE_TAC] THEN
  MAP_EVERY X_GEN_TAC [`E:num->num`; `k:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. 35065504 <= p ==> (E:num->num) p = D2 p` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC QUIET_AT THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `35065504`] THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN
  SUBGOAL_THEN `MEMBASE E D` ASSUME_TAC THENL
   [MATCH_MP_TAC QUIET_BASE THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `35065504`; `D2:num->num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`E:num->num`; `2000000`; `5000000`; `k:num`] COPY) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `F1:num->num` THEN STRIP_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`F1:num->num`; `8000000`; `251415`; `1594323`] COPY) THEN
  ANTS_TAC THENL [ARITH_TAC; DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `G:num->num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NEW_READY THEN
  MAP_EVERY EXISTS_TAC [`E:num->num`; `F1:num->num`; `L:num->int list`;
    `on:num->num`; `n:num`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let MAIN_161 = prove
 (`!A D l b c.
     MAIN_BASE A D 0 0 /\ CHAIN D 0 l
     ==> WP (\(B:num->num,v). v = 0 ==> !x. MEM x l ==> CHECKED D x)
            (main_161 b c (A,0,0,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef main_defs "main_161"] THEN
  MP_TAC(ISPECL
   [`\(B,r,x,cnt). MAIN_BASE B D r cnt /\ x < 100000 /\
        ?l1 l2. l = APPEND l1 l2 /\ CHAIN D x l2 /\
                !y. MEM y l1 ==> CHECKED D y`;
    `\(B:num->num,r:num,x,cnt:num). 100000 - x`;
    `\(B:num->num,v). v = 0 ==> !x. MEM x l ==> CHECKED D x`;
    `main_161_body b c`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`[]:num list`; `l:num list`] THEN
    ASM_REWRITE_TAC[APPEND; MEM]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `r:num`; `x:num`; `cnt:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `l1:num list` (X_CHOOSE_THEN `l2:num list`
      STRIP_ASSUME_TAC)))) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `y:num` (X_CHOOSE_THEN `l3:num list` SUBST_ALL_TAC))
    (ISPEC `l2:num list` list_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CHAIN]) THEN
    SUBGOAL_THEN `(B:num->num) x = 0 /\ x < 35065536` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MAIN_BASE]) THEN ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `x < 100000` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[sdef main_defs "main_161_body"] THEN
    ASM_REWRITE_TAC[WP; SUMP; APPEND_NIL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CHAIN]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST_ALL_TAC STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`B:num->num`; `D:num->num`; `r:num`; `cnt:num`; `x:num`;
                `b:num`; `c:num`] MAIN_BODY) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(MESON[WP_MONO]
    `(!x. p x ==> q x) ==> WP (p:V->bool) r ==> WP q r`) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[FORALL_PAIR_THM; SUMP] THEN
  BETAS_TAC THEN SIMP_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o el 3 o CONJUNCTS o GEN_REWRITE_RULE I [CONFAT]) THEN
  DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[NEXTCF] THEN ASM_ARITH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`APPEND l1 [x:num]`; `l3:num list`] THEN
  ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND; MEM_APPEND; MEM] THEN
  ASM_MESON_TAC[]);;

let MAIN = prove
 (`!A D l x30 b c.
     (!i. i < 100000 ==> A i = (D:num->num) i) /\ CHAIN D 0 l
     ==> WP (\(B:num->num,v). v = 0 ==> !x. MEM x l ==> CHECKED D x)
            (main A x30 b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef main_defs "main"] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[WP] THEN BETAS_TAC THEN REWRITE_TAC[ARITH_EQ]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPEC `UPD (UPD A 35065517 x30) 100500 1` MAIN_24) THEN
  ANTS_TAC THENL [REWRITE_TAC[UPD]; DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `D:num->num`; `l:num list`; `b:num`; `c:num`]
    MAIN_161) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MAIN_BASE] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `UPD (UPD A 35065517 x30) 100500 1 i` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; REWRITE_TAC[UPD]] THEN
    REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN WP_USE_TAC] THEN
  SIMP_TAC[WP]);;
