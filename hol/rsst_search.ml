(* ========================================================================= *)
(* The search of the program for (4.4): skeleton makes a table of triangles  *)
(* from the degrees K (TABLE_FOR), match compares a configuration with the   *)
(* table, and search tries all configurations.  If it finds one (HIT), a     *)
(* good configuration is near the hub of every wheel with these degrees      *)
(* (HIT_NEARBY).                                                             *)
(* ========================================================================= *)

needs "verify.ml";;
needs "cartprog.ml";;
needs "rsst_entry.ml";;

type_invention_error := true;;

prioritize_num();;

let TAB = new_definition `TAB (A:num->num) x y = A (200000 + 64 * x + y)`;;

(* triangle x y z *)

let ADDTRI = new_definition
 `ADDTRI (A:num->num) x y z =
    UPD (UPD (UPD A (200000 + 64 * y + x) (z + 1))
             (200000 + 64 * z + y) (x + 1))
        (200000 + 64 * x + z) (y + 1)`;;

let TRIANGLE_WP = prove
 (`!A x y z. x < 64 /\ y < 64 /\ z < 64
     ==> cw_triangle A x y z = SOME (ADDTRI A x y z,0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `WP (\r. r = (ADDTRI A x y z,0)) (cw_triangle A x y z)`
  MP_TAC THENL
   [REWRITE_TAC[sdef triangle_defs "cw_triangle"] THEN RUN_TAC THEN
    REWRITE_TAC[PAIR_EQ; ADDTRI] THEN
    REWRITE_TAC[ARITH_RULE `(x * 64 + y) + 200000 = 200000 + 64 * x + y`];
    REWRITE_TAC[WP_CASES] THEN MESON_TAC[]]);;

let TAB_INJ = prove
 (`!x y x' y'. y < 64 /\ y' < 64
     ==> (200000 + 64 * x + y = 200000 + 64 * x' + y' <=> x = x' /\ y = y')`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL [DISCH_TAC; SIMP_TAC[]] THEN
  SUBGOAL_THEN `~(x < x') /\ ~(x' < x:num)` MP_TAC THENL
   [CONJ_TAC THEN DISCH_TAC THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

(* vl x y z: allowed as triangle; ed x y: the pairs that must have an entry *)

let TABLE_OK = new_definition
 `TABLE_OK A vl ed <=>
    (!x y. x < 64 /\ y < 64
           ==> TAB A y x = 0 \/ TAB A y x = 255 \/
               ?z. z < 64 /\ TAB A y x = z + 1 /\ vl x y z) /\
    (!x y. ed x y ==> x < 64 /\ y < 64 /\
                      (~(TAB A x y = 0) \/ ~(TAB A y x = 0)))`;;

let ADDTRI_OK = prove
 (`!A vl ed x y z.
     TABLE_OK A vl ed /\ vl x y z /\ vl y z x /\ vl z x y /\
     x < 64 /\ y < 64 /\ z < 64
     ==> TABLE_OK (ADDTRI A x y z) vl
           (\p q. ed p q \/ p = x /\ q = y \/ p = y /\ q = x \/
                  p = y /\ q = z \/ p = x /\ q = z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p q. p < 64 /\ q < 64
          ==> TAB (ADDTRI A x y z) p q =
              if p = x /\ q = z then y + 1 else
              if p = z /\ q = y then x + 1 else
              if p = y /\ q = x then z + 1 else TAB A p q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[TAB; ADDTRI; UPD] THEN
    ASM_SIMP_TAC[TAB_INJ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TABLE_OK]) THEN STRIP_TAC THEN
  REWRITE_TAC[TABLE_OK] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REPEAT(COND_CASES_TAC THENL
     [DISJ2_TAC THEN DISJ2_TAC THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
    ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `x' < 64 /\ y' < 64` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]] THEN
    REPEAT(COND_CASES_TAC THENL
     [REWRITE_TAC[ADD_EQ_0; ARITH]; ALL_TAC]) THEN
    ASM_MESON_TAC[]]);;

(* only the table changes *)

let IN_TAB = new_definition
 `IN_TAB (A:num->num) B <=> !i. i < 200000 \/ 204096 <= i ==> B i = A i`;;

let ADDTRI_IN = prove
 (`!A x y z. x < 64 /\ y < 64 /\ z < 64 ==> IN_TAB A (ADDTRI A x y z)`,
  REWRITE_TAC[IN_TAB; ADDTRI; UPD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN
  REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN REWRITE_TAC[]);;

let IN_TAB_TRANS = prove
 (`!A B C. IN_TAB A B /\ IN_TAB B C ==> IN_TAB A C`,
  REWRITE_TAC[IN_TAB] THEN MESON_TAC[]);;

let IN_TAB_REFL = prove
 (`!A. IN_TAB A A`,REWRITE_TAC[IN_TAB]);;

let CLEAR_WP = prove
 (`!A. WP (\B. IN_TAB A B /\ !x y. x < 64 /\ y < 64 ==> TAB B x y = 0)
          (cw_skeleton_19 (A,0))`,
  GEN_TAC THEN REWRITE_TAC[sdef skeleton_defs "cw_skeleton_19"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,k). k <= 4096 /\ IN_TAB A B /\
                      !i. i < k ==> B (200000 + i) = 0`;
    `\(B:num->num,k). 4096 - k`;
    `\B. IN_TAB A B /\ !x y. x < 64 /\ y < 64 ==> TAB B x y = 0`;
    `cw_skeleton_19_body`] ITER_WP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    REWRITE_TAC[sdef skeleton_defs "cw_skeleton_19_body"] THEN
    ASM_CASES_TAC `p2 < 4096` THENL
     [RUN_TAC THEN REPEAT CONJ_TAC THENL
       [ASM_ARITH_TAC;
        UNDISCH_TAC `IN_TAB A p1` THEN REWRITE_TAC[IN_TAB; UPD] THEN
        DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
        COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
        REWRITE_TAC[UPD; ARITH_RULE `i < p + 1 <=> i < p \/ i = p`] THEN
        REPEAT STRIP_TAC THEN
        REWRITE_TAC[ARITH_RULE `200000 + i = p + 200000 <=> i = p`] THEN
        COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
        ASM_ARITH_TAC];
      RUN_TAC THEN ASM_REWRITE_TAC[TAB] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[] THEN
    REWRITE_TAC[LE_0; IN_TAB_REFL; CONJUNCT1 LT]]);;

(* the triangles of the spoke i, in one of their forms, and all of them *)

let FANNED = new_definition
 `FANNED n K i x y z <=>
    x = 5 * n /\ y = i /\ z = BEFORE n i \/
    x = BEFORE n i /\ y = i /\ z = n + BEFORE n i \/
    ?j. 1 <= K i /\ K i <= 4 /\ 1 <= j /\ j <= K i /\
        x = OVER n (K i) i j /\ y = i /\ z = OVER n (K i) i (j + 1)`;;

let LISTED = new_definition
 `LISTED n K x y z <=>
    ?i. SPAN n i /\
        (FANNED n K i x y z \/ FANNED n K i y z x \/ FANNED n K i z x y)`;;

(* the pairs that get an entry at the spoke i; j triangles of the fan are    *)
(* made                                                                      *)

let FANPAIR = new_definition
 `FANPAIR n K i m p q <=>
    p = 5 * n /\ (q = i \/ q = BEFORE n i) \/
    p = BEFORE n i /\ (q = i \/ q = n + BEFORE n i) \/
    p = i /\ q = n + BEFORE n i \/
    K i = 0 /\ p = n + BEFORE n i /\ q = n + i \/
    ?j. 1 <= K i /\ K i <= 4 /\ 1 <= j /\ j <= m /\
        (p = i /\ (q = OVER n (K i) i j \/ q = OVER n (K i) i (j + 1)) \/
         p = OVER n (K i) i j /\ q = OVER n (K i) i (j + 1))`;;

let OVER_LT = prove
 (`!n k i j. 5 <= n /\ n <= 12 /\ i < n /\ BEFORE n i < n /\ 1 <= j /\
             (j = 1 \/ 1 <= k /\ k <= 4 /\ j <= k + 1)
             ==> OVER n k i j < 5 * n /\ OVER n k i j < 64`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[OVER] THEN
  REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `j * n <= 4 * n` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC]);;

let TABLE_WEAK = prove
 (`!A vl ed ed'. TABLE_OK A vl ed /\ (!x y. ed' x y ==> ed x y)
                 ==> TABLE_OK A vl ed'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TABLE_OK] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; REPEAT GEN_TAC] THEN
  DISCH_THEN(fun h -> FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP th h))) THEN
  DISCH_THEN(fun h -> FIRST_ASSUM(fun th -> ACCEPT_TAC(MATCH_MP th h))));;

let FANPAIR_NEXT = prove
 (`!n K i j p q.
     FANPAIR n K i j p q /\ 1 <= j
     ==> FANPAIR n K i (j - 1) p q \/
         p = i /\ (q = OVER n (K i) i j \/ q = OVER n (K i) i (j + 1)) \/
         p = OVER n (K i) i j /\ q = OVER n (K i) i (j + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FANPAIR] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
    ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  (ASM_CASES_TAC `m:num = j` THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[];
     DISJ1_TAC THEN REPEAT DISJ2_TAC THEN EXISTS_TAC `m:num` THEN
     ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]));;

(* the fan, for a spoke with a known degree of at most 8 *)

let FAN_LOOP = prove
 (`!A n K i ed.
     5 <= n /\ n <= 12 /\ SPAN n i /\ 1 <= K i /\ K i <= 4 /\
     TABLE_OK A (LISTED n K) (\p q. ed p q \/ FANPAIR n K i 0 p q)
     ==> WP (\(B,x). IN_TAB A B /\ x = OVER n (K i) i (K i) /\
                     TABLE_OK B (LISTED n K)
                       (\p q. ed p q \/ FANPAIR n K i (K i - 1) p q))
            (cw_skeleton_81 i n (A,2 * n + i,K i,n + BEFORE n i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[sdef skeleton_defs "cw_skeleton_81"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,y,k,x).
       ?j. 1 <= j /\ j <= K i /\ k + j = K i + 1 /\
           y = (j + 1) * n + i /\ x = OVER n (K i) i j /\ IN_TAB A B /\
           TABLE_OK B (LISTED n K)
             (\p q. ed p q \/ FANPAIR n K i (j - 1) p q)`;
    `\(B:num->num,y:num,k:num,x:num). k`;
    `\(B:num->num,x). IN_TAB A B /\ x = OVER n (K i) i (K i) /\
        TABLE_OK B (LISTED n K)
          (\p q. ed p q \/ FANPAIR n K i (K i - 1) p q)`;
    `cw_skeleton_81_body i n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[] THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[LE_REFL; IN_TAB_REFL; OVER; SUB_REFL; ARITH]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `y:num`; `k:num`; `x:num`] THEN
  STRIP_TAC THEN REWRITE_TAC[sdef skeleton_defs "cw_skeleton_81_body"] THEN
  ASM_CASES_TAC `k = 1` THENL
   [SUBGOAL_THEN `j = K(i:num):num` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[WP; SUMP] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `j + 1 <= K(i:num)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(j + 1) * n + i = OVER n (K(i:num)) i (j + 1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[OVER] THEN
    REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `K(i:num):num`; `i:num`; `j + 1`] OVER_LT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`n:num`; `K(i:num):num`; `i:num`; `j:num`] OVER_LT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `i < 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `OVER n (K(i:num)) i (j + 1) + n = ((j + 1) + 1) * n + i`
  ASSUME_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      lhand(concl th) = `(j + 1) * n + i`)) THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[TRIANGLE_WP] THEN RUN_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  EXISTS_TAC `j + 1` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ARITH_TAC; ASM_ARITH_TAC;
    ASM_MESON_TAC[IN_TAB_TRANS; ADDTRI_IN];
    MATCH_MP_TAC TABLE_WEAK THEN
    EXISTS_TAC `\p q. (ed p q \/ FANPAIR n K i (j - 1) p q) \/
      p = OVER n (K i) i j /\ q = i \/ p = i /\ q = OVER n (K i) i j \/
      p = i /\ q = OVER n (K i) i (j + 1) \/
      p = OVER n (K i) i j /\ q = OVER n (K i) i (j + 1)` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`B:num->num`; `LISTED n K`;
        `\p q. ed p q \/ FANPAIR n K i (j - 1) p q`;
        `OVER n (K(i:num)) i j`; `i:num`; `OVER n (K(i:num)) i (j + 1)`]
        ADDTRI_OK) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[LISTED] THEN REPEAT CONJ_TAC THEN EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[] THENL
       [DISJ1_TAC; DISJ2_TAC THEN DISJ2_TAC; DISJ2_TAC THEN DISJ1_TAC] THEN
      REWRITE_TAC[FANNED] THEN DISJ2_TAC THEN DISJ2_TAC THEN
      EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REPEAT GEN_TAC THEN REWRITE_TAC[ADD_SUB] THEN
      DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`n:num`; `K:num->num`; `i:num`; `j:num`; `x':num`;
        `y':num`] FANPAIR_NEXT) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]]);;

let SET_255 = prove
 (`!A vl ed x y. TABLE_OK A vl ed /\ x < 64 /\ y < 64
     ==> TABLE_OK (UPD A (200000 + 64 * x + y) 255) vl
           (\p q. ed p q \/ p = x /\ q = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p q. p < 64 /\ q < 64
          ==> TAB (UPD A (200000 + 64 * x + y) 255) p q =
              if p = x /\ q = y then 255 else TAB A p q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[TAB; UPD] THEN
    ASM_SIMP_TAC[TAB_INJ]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TABLE_OK]) THEN STRIP_TAC THEN
  REWRITE_TAC[TABLE_OK] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `x' < 64 /\ y' < 64` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]] THEN
    REPEAT(COND_CASES_TAC THENL [REWRITE_TAC[ARITH]; ALL_TAC]) THEN
    ASM_MESON_TAC[]]);;

let SET_IN = prove
 (`!A x y v. x < 64 /\ y < 64
             ==> IN_TAB A (UPD A (200000 + 64 * x + y) v)`,
  REWRITE_TAC[IN_TAB; UPD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

(* the end of the code for a spoke *)

let SPOKE_65 = prove
 (`!A n K i ed.
     5 <= n /\ n <= 12 /\ SPAN n i /\
     TABLE_OK A (LISTED n K) (\p q. ed p q \/ FANPAIR n K i 0 p q)
     ==> WP (SUMP (\(B,k). k = i + 1 /\ IN_TAB A B /\
                     TABLE_OK B (LISTED n K)
                       (\p q. ed p q \/ FANPAIR n K i (K i) p q))
                  (\B. F))
            (cw_skeleton_65 A i (K i) n (BEFORE n i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[sdef skeleton_defs "cw_skeleton_65"] THEN
  SUBGOAL_THEN `~(1 <= K(i:num) /\ K i <= 4)
     ==> TABLE_OK A (LISTED n K)
           (\p q. ed p q \/ FANPAIR n K i (K i) p q)` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC TABLE_WEAK THEN
    EXISTS_TAC `\p q. ed p q \/ FANPAIR n K i 0 p q` THEN
    ASM_REWRITE_TAC[FANPAIR] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC(TAUT `(a ==> b) ==> e \/ a ==> e \/ b`) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `K(i:num) = 0` THENL
   [ASM_REWRITE_TAC[] THEN RUN_TAC THEN REWRITE_TAC[IN_TAB_REFL] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  ASM_CASES_TAC `5 <= K(i:num)` THENL
   [ASM_REWRITE_TAC[] THEN RUN_TAC THEN REWRITE_TAC[IN_TAB_REFL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= K(i:num) /\ K i <= 4` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`A:num->num`; `n:num`; `K:num->num`; `i:num`;
    `ed:num->num->bool`] FAN_LOOP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  RUN_TAC THEN REWRITE_TAC[ARITH_RULE `n * 2 + i = 2 * n + i`] THEN
  FIRST_X_ASSUM WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `x:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `OVER n (K(i:num)) i (K i + 1) = n + i` ASSUME_TAC THENL
   [REWRITE_TAC[OVER] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `K(i:num):num`; `i:num`; `K(i:num):num`] OVER_LT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `i < 64 /\ n + i < 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `x:num`)) THEN
  CONV_ASM W_CONV THEN ASM_SIMP_TAC[TRIANGLE_WP] THEN RUN_TAC THEN
  REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[IN_TAB_TRANS; ADDTRI_IN]; ALL_TAC] THEN
  MATCH_MP_TAC TABLE_WEAK THEN
  EXISTS_TAC `\p q. (ed p q \/ FANPAIR n K i (K i - 1) p q) \/
    p = OVER n (K i) i (K i) /\ q = i \/
    p = i /\ q = OVER n (K i) i (K i) \/
    p = i /\ q = n + i \/
    p = OVER n (K i) i (K i) /\ q = n + i` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`B:num->num`; `LISTED n K`;
      `\p q. ed p q \/ FANPAIR n K i (K i - 1) p q`;
      `OVER n (K(i:num)) i (K i)`; `i:num`; `n + i:num`] ADDTRI_OK) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LISTED] THEN REPEAT CONJ_TAC THEN EXISTS_TAC `i:num` THEN
    ASM_REWRITE_TAC[] THENL
     [DISJ1_TAC; DISJ2_TAC THEN DISJ2_TAC; DISJ2_TAC THEN DISJ1_TAC] THEN
    REWRITE_TAC[FANNED] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC `K(i:num):num` THEN ASM_REWRITE_TAC[LE_REFL];
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `K:num->num`; `i:num`; `K(i:num):num`; `x:num`;
      `y:num`] FANPAIR_NEXT) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* one spoke *)

let SPOKE_31 = prove
 (`!A n K i ed.
     5 <= n /\ n <= 12 /\ SPAN n i /\ A (204200 + i) = K i /\
     TABLE_OK A (LISTED n K) ed
     ==> WP (SUMP (\(B,k). k = i + 1 /\ IN_TAB A B /\
                     TABLE_OK B (LISTED n K)
                       (\p q. ed p q \/ FANPAIR n K i (K i) p q))
                  (\B. F))
            (cw_skeleton_31 A i n (BEFORE n i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[sdef skeleton_defs "cw_skeleton_31"] THEN
  ABBREV_TAC `h = BEFORE n i` THEN
  SUBGOAL_THEN `5 * n < 64 /\ i < 64 /\ h < 64 /\ n + h < 64 /\ n + i < 64`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_ASM W_CONV THEN REWRITE_TAC[ARITH_RULE `n + n * 4 = 5 * n`] THEN
  ASM_SIMP_TAC[TRIANGLE_WP] THEN RUN_TAC THEN
  ASM_SIMP_TAC[TRIANGLE_WP] THEN
  SUBGOAL_THEN
   `!B:num->num. IN_TAB A B ==> B (i + 204200) = K(i:num)` ASSUME_TAC THENL
   [REWRITE_TAC[IN_TAB] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (204200 + i)` THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    REWRITE_TAC[ADD_SYM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `A1 = ADDTRI A (5 * n) i h` THEN
  ABBREV_TAC `A2 = ADDTRI A1 h i (n + h)` THEN
  SUBGOAL_THEN `IN_TAB A A2` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_TAB_TRANS; ADDTRI_IN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `TABLE_OK A2 (LISTED n K)
      (\p q. ed p q \/
             p = 5 * n /\ (q = i \/ q = BEFORE n i) \/
             p = BEFORE n i /\ (q = i \/ q = n + BEFORE n i) \/
             p = i /\ q = n + BEFORE n i)` ASSUME_TAC THENL
   [MATCH_MP_TAC TABLE_WEAK THEN
    EXISTS_TAC `\p q. ((ed p q \/ p = 5 * n /\ q = i \/ p = i /\ q = 5 * n \/
                      p = i /\ q = h \/ p = 5 * n /\ q = h) \/
                 p = h /\ q = i \/ p = i /\ q = h \/
                 p = i /\ q = n + h \/ p = h /\ q = n + h:num)` THEN
    CONJ_TAC THENL
     [EXPAND_TAC "A2" THEN
      MP_TAC(SPECL [`A1:num->num`; `LISTED n K`;
        `\p q. ed p q \/ p = 5 * n /\ q = i \/ p = i /\ q = 5 * n \/
               p = i /\ q = h \/ p = 5 * n /\ q = h:num`;
        `h:num`; `i:num`; `n + h:num`] ADDTRI_OK) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [EXPAND_TAC "A1" THEN MATCH_MP_TAC ADDTRI_OK; ALL_TAC] THEN
      ASM_REWRITE_TAC[LISTED] THEN REPEAT CONJ_TAC THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[FANNED];
      ASM_REWRITE_TAC[] THEN MESON_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `(A2:num->num) (i + 204200) = K(i:num)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  RUN_TAC THEN ASM_CASES_TAC `K(i:num) = 0` THENL
   [ASM_REWRITE_TAC[] THEN RUN_TAC THEN CONV_ASM W_CONV THEN
    REWRITE_TAC[ARITH_RULE `(((n + h) * 64 + n) + i) + 200000 =
                            200000 + 64 * (n + h) + (n + i)`] THEN
    ABBREV_TAC `A3 = UPD A2 (200000 + 64 * (n + h) + n + i) 255` THEN
    ABBREV_TAC `A4 = UPD A3 (200000 + 64 * (n + i) + n + h) 255` THEN
    SUBGOAL_THEN `IN_TAB A A4` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_TAB_TRANS; SET_IN]; ALL_TAC] THEN
    MP_TAC(SPECL [`A4:num->num`; `n:num`; `K:num->num`; `i:num`;
      `ed:num->num->bool`] SPOKE_65) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TABLE_WEAK THEN
      EXISTS_TAC `\p q. ((ed p q \/
             p = 5 * n /\ (q = i \/ q = BEFORE n i) \/
             p = BEFORE n i /\ (q = i \/ q = n + BEFORE n i) \/
             p = i /\ q = n + BEFORE n i) \/
             p = n + h /\ q = n + i) \/ p = n + i /\ q = n + h:num` THEN
      CONJ_TAC THENL
       [EXPAND_TAC "A4" THEN
        MATCH_MP_TAC(REWRITE_RULE[] (SPECL [`A3:num->num`; `LISTED n K`;
          `\p q. (ed p q \/
             p = 5 * n /\ (q = i \/ q = BEFORE n i) \/
             p = BEFORE n i /\ (q = i \/ q = n + BEFORE n i) \/
             p = i /\ q = n + BEFORE n i) \/
             p = n + h /\ q = n + i:num`] SET_255)) THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
        EXPAND_TAC "A3" THEN
        MATCH_MP_TAC(REWRITE_RULE[] (SPECL [`A2:num->num`; `LISTED n K`;
          `\p q. ed p q \/
             p = 5 * n /\ (q = i \/ q = BEFORE n i) \/
             p = BEFORE n i /\ (q = i \/ q = n + BEFORE n i) \/
             p = i /\ q = n + BEFORE n i:num`] SET_255)) THEN
        ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o check (fun th ->
          can (find_term ((=) `TABLE_OK A2`)) (concl th))) THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[FANPAIR] THEN REPEAT GEN_TAC THEN
        CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN MESON_TAC[]];
      ASM_REWRITE_TAC[] THEN DISCH_TAC];
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`A2:num->num`; `n:num`; `K:num->num`; `i:num`;
      `ed:num->num->bool`] SPOKE_65) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TABLE_WEAK THEN
      FIRST_X_ASSUM(fun th -> if can (find_term ((=) `TABLE_OK A2`))
        (concl th) then EXISTS_TAC (rand(concl th)) THEN
        CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
      ASM_REWRITE_TAC[FANPAIR] THEN REPEAT GEN_TAC THEN
      MATCH_MP_TAC(TAUT `(a ==> b) ==> e \/ a ==> e \/ b`) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN DISCH_TAC]] THEN
  MATCH_MP_TAC WP_MONO THEN
  FIRST_X_ASSUM(fun th -> if can (find_term is_wp) (concl th)
    then EXISTS_TAC (rand(rator(concl th))) THEN
         CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[SUMP; FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[IN_TAB_TRANS]);;

(* the table is right for the degrees K *)

let TABLE_FOR = new_definition
 `TABLE_FOR A n K <=>
    TABLE_OK A (LISTED n K)
      (\p q. ?i. SPAN n i /\ FANPAIR n K i (K i) p q)`;;

let SPOKES_89 = prove
 (`!A n K. 5 <= n /\ n <= 12 /\ (!i. i < n ==> A (204200 + i) = K i) /\
           A 204501 = (if n = 12 then 2 else 0) /\
           A 204502 = (if n = 12 then 11 else n) /\
           (!x y. x < 64 /\ y < 64 ==> TAB A x y = 0)
           ==> WP (\B. IN_TAB A B /\ TABLE_FOR B n K)
                  (cw_skeleton_89 n (A,A 204501))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef skeleton_defs "cw_skeleton_89"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,m). (if n = 12 then 2 else 0) <= m /\
       m <= (if n = 12 then 11 else n) /\ IN_TAB A B /\
       TABLE_OK B (LISTED n K)
         (\p q. ?i. SPAN n i /\ i < m /\ FANPAIR n K i (K i) p q)`;
    `\(B:num->num,m). (if n = 12 then 11 else n) - m`;
    `\B. IN_TAB A B /\ TABLE_FOR B n K`;
    `cw_skeleton_89_body n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_TAB_REFL; LE_REFL] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[TABLE_OK] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[SPAN] THEN REPEAT GEN_TAC THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    ASM_ARITH_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `i:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef skeleton_defs "cw_skeleton_89_body"] THEN
  SUBGOAL_THEN `(B:num->num) 204502 = (if n = 12 then 11 else n)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `IN_TAB A B` THEN REWRITE_TAC[IN_TAB] THEN
    DISCH_THEN(MP_TAC o SPEC `204502`) THEN ASM_REWRITE_TAC[ARITH];
    ALL_TAC] THEN
  ASM_CASES_TAC `i < (if n = 12 then 11 else n)` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP; TABLE_FOR] THEN MATCH_MP_TAC TABLE_WEAK THEN
    EXISTS_TAC `\p q. ?j. SPAN n j /\ j < i /\ FANPAIR n K j (K j) p q` THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN
    REWRITE_TAC[SPAN] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `SPAN n i` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SPAN]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) (204200 + i) = K(i:num)` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (204200 + i)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    UNDISCH_TAC `IN_TAB A B` THEN REWRITE_TAC[IN_TAB] THEN
    DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(if i = 0 then cw_skeleton_31 B i n (WSUB n 1)
     else cw_skeleton_31 B i n (WSUB i 1)) =
    cw_skeleton_31 B i n (BEFORE n i)` SUBST1_TAC THENL
   [REWRITE_TAC[BEFORE] THEN COND_CASES_TAC THEN CONV_ASM W_CONV THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:num->num`; `n:num`; `K:num->num`; `i:num`;
    `\p q. ?j. SPAN n j /\ j < i /\ FANPAIR n K j (K j) p q`] SPOKE_31) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MATCH_MP_TAC WP_MONO THEN
  FIRST_X_ASSUM(fun th -> if can (find_term is_wp) (concl th)
    then EXISTS_TAC (rand(rator(concl th))) THEN
         CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[SUMP; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B':num->num`; `m:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_MESON_TAC[IN_TAB_TRANS]; ALL_TAC;
    ASM_ARITH_TAC] THEN
  MATCH_MP_TAC TABLE_WEAK THEN FIRST_X_ASSUM(fun th ->
    if can (find_term ((=) `TABLE_OK B'`)) (concl th) then
      EXISTS_TAC (rand(concl th)) THEN CONJ_TAC THENL
       [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  REWRITE_TAC[ARITH_RULE `j < i + 1 <=> j < i \/ j = i`] THEN
  MESON_TAC[]);;

let SKELETON_WP = prove
 (`!A x30 n K.
     A 204500 = n /\ 5 <= n /\ n <= 12 /\
     (!i. i < n ==> A (204200 + i) = K i) /\
     A 204501 = (if n = 12 then 2 else 0) /\
     A 204502 = (if n = 12 then 11 else n)
     ==> WP (\(B,r). r = 0 /\ TABLE_FOR B n K /\
                     !i. i < 200000 \/ 204096 <= i /\ ~(i = 345433)
                         ==> B i = A i)
            (cw_skeleton A x30)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef skeleton_defs "cw_skeleton"] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `A1 = UPD A 345433 x30` THEN
  SUBGOAL_THEN `!i. ~(i = 345433) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 345433 = x30` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN WP_USE_TAC (SPEC `A1:num->num` CLEAR_WP) THEN
  X_GEN_TAC `A2:num->num` THEN STRIP_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  SUBGOAL_THEN `!i. 204096 <= i ==> (A2:num->num) i = A1 i` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_TAB]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 204500 = n /\ A1 204501 = A2 204501`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  MP_TAC(SPECL [`A2:num->num`; `n:num`; `K:num->num`] SPOKES_89) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(A2:num->num) (204200 + i) = A (204200 + i)`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) (204200 + i)` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `IN_TAB A1 B` MP_TAC THENL
   [ASM_MESON_TAC[IN_TAB_TRANS]; REWRITE_TAC[IN_TAB] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `(B:num->num) 345433 = x30` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let WAND_31 = prove
 (`!x. WAND x 31 = x MOD 32`,
  GEN_TAC THEN REWRITE_TAC[WAND] THEN
  MP_TAC(SPECL [`5`; `64`; `x:num`] BITS_MASK) THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* one round of a loop *)

let ITER_NEXT = prove
 (`!f:V->(V+E)option. !v q.
     WP (SUMP (\w. WP q (RERUN f w)) q) (f v) ==> WP q (RERUN f v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WP_CASES] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V+E` MP_TAC) THEN
  DISJ_CASES_THEN2 (X_CHOOSE_THEN `w:V` SUBST1_TAC)
                   (X_CHOOSE_THEN `e:E` SUBST1_TAC)
    (ISPEC `x:V+E` (cases "sum")) THEN
  REWRITE_TAC[SUMP; WP_CASES] THEN MESON_TAC[ITER_STEP]);;

(* the slots *)

let IN_SLOTS = new_definition
 `IN_SLOTS (A:num->num) B <=> !i. i < 204100 \/ 204132 <= i ==> B i = A i`;;

let SLOTS_64 = new_definition
 `SLOTS_64 (A:num->num) <=> !s. s < 32 ==> A (204100 + s) < 64`;;

let IN_SLOTS_REFL = prove
 (`!A. IN_SLOTS A A`,REWRITE_TAC[IN_SLOTS]);;

let IN_SLOTS_TRANS = prove
 (`!A B C. IN_SLOTS A B /\ IN_SLOTS B C ==> IN_SLOTS A C`,
  REWRITE_TAC[IN_SLOTS] THEN MESON_TAC[]);;

let IN_SLOTS_UPD = prove
 (`!A s z. s < 32 ==> IN_SLOTS A (UPD A (204100 + s) z)`,
  REWRITE_TAC[IN_SLOTS; UPD] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let SLOTS_64_UPD = prove
 (`!A s z. SLOTS_64 A /\ z < 64 ==> SLOTS_64 (UPD A (204100 + s) z)`,
  REWRITE_TAC[SLOTS_64; UPD] THEN MESON_TAC[]);;

let SUF_SAME = prove
 (`!A B k l. (!i. i < 200000 ==> B i = A i) /\ k + LENGTH l <= 200000 /\
             SUF A k l ==> SUF B k l`,
  REWRITE_TAC[SUF] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (k + i)` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* what the table says: vl holds for the triangles, pl for the places in it, *)
(* K has the degrees                                                         *)

let TABLED = new_definition
 `TABLED A vl pl K <=>
    (!x y. x < 64 /\ y < 64
           ==> TAB A y x = 0 \/ TAB A y x = 255 \/
               ?z. z < 64 /\ TAB A y x = z + 1 /\ vl x y z) /\
    (!x y z. vl x y z ==> pl x /\ pl y /\ pl z) /\
    (!p:num. pl p ==> A (204200 + p) = K p)`;;

let TABLED_SLOTS = prove
 (`!A B vl pl K. TABLED A vl pl K /\ IN_SLOTS A B ==> TABLED B vl pl K`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_SLOTS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TABLED]) THEN STRIP_TAC THEN
  REWRITE_TAC[TABLED] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `TAB B y x = TAB A y x` SUBST1_TAC THENL
     [REWRITE_TAC[TAB] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    FIRST_X_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (204200 + p)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let TRI_FIT = new_definition
 `TRI_FIT vl K (o':num) (sl:num->num) t <=>
    (if o' = 0 then vl (sl (SLOT_I t)) (sl (SLOT_J t)) (sl (SLOT_K t))
     else vl (sl (SLOT_J t)) (sl (SLOT_I t)) (sl (SLOT_K t))) /\
    (~(KIND t = 0) /\ ~(KIND t = 15) ==> K (sl (SLOT_K t)) = KIND t)`;;

let SLOT_LT = prove
 (`!t. SLOT_I t < 32 /\ SLOT_J t < 32 /\ SLOT_K t < 32`,
  REWRITE_TAC[SLOT_I; SLOT_J; SLOT_K; MOD_LT_EQ; ARITH_EQ]);;

let STEADY_SET = prove
 (`!l k1 k2. (!s. MEM s k1 <=> MEM s k2) ==> (STEADY k1 l <=> STEADY k2 l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[STEADY] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[MEM]);;

(* a triangle of the list *)

let MATCH_30 = prove
 (`!A c t m z vl pl K o' kn l.
     TABLED A vl pl K /\ SLOTS_64 A /\ t < 18446744073709551616 /\
     1 <= m /\ m < 200000 /\
     MEM (SLOT_I t) kn /\ MEM (SLOT_J t) kn /\ STEADY kn (CONS t l) /\
     (!s. MEM s kn ==> pl (A (204100 + s))) /\
     z = (if o' = 0 then TAB A (A (204100 + SLOT_J t)) (A (204100 + SLOT_I t))
          else TAB A (A (204100 + SLOT_I t)) (A (204100 + SLOT_J t)))
     ==> WP (SUMP (\(B,c',m'). c' = c /\ m' = m - 1 /\ IN_SLOTS A B /\
                     SLOTS_64 B /\
                     STEADY (CONS (SLOT_K t) kn) l /\
                     (!s. MEM s kn ==> B (204100 + s) = A (204100 + s)) /\
                     pl (B (204100 + SLOT_K t)) /\
                     TRI_FIT vl K o' (\s. B (204100 + s)) t)
                  (SUMP (\x. F) (\B. B = A)))
            (cw_match_30 A c t z m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `t:num` SLOT_LT) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `z = 0 \/ z = 255 \/
    ?y. y < 64 /\ z = y + 1 /\
        (if o' = 0
         then vl ((A:num->num) (204100 + SLOT_I t))
                 (A (204100 + SLOT_J t):num) y:bool
         else vl (A (204100 + SLOT_J t)) (A (204100 + SLOT_I t)) y)`
  MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [TABLED]) THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[SLOTS_64]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `z:num`)) THEN
  REWRITE_TAC[sdef match_defs "cw_match_30"] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[WP; SUMP]; ASM_REWRITE_TAC[WP; SUMP; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z = 0) /\ ~(z = 255)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(A:num->num) (204200 + y) = K(y:num) /\ pl(y:num)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TABLED]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[WAND_31; GSYM KIND; GSYM SLOT_K] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 STEADY]) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `WADD (SLOT_K t) 204100 = 204100 + SLOT_K t /\
                204100 + SLOT_K t < 345536 /\ WSUB (y + 1) 1 = y /\
                WADD (y + 1) 204199 = 204200 + y /\
                204200 + y < 345536 /\ WSUB m 1 = m - 1`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `KIND t = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `MEM (SLOT_K t) kn` THEN ASM_REWRITE_TAC[] THEN
    DISCH_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP] THEN
    ASM_REWRITE_TAC[IN_SLOTS_REFL; TRI_FIT] THEN
    MP_TAC(SPECL [`l:num list`; `CONS (SLOT_K t) kn`; `kn:num list`]
      STEADY_SET) THEN
    ASM_REWRITE_TAC[MEM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `MEM (SLOT_K t) kn` THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!s. MEM s kn ==> UPD A (204100 + SLOT_K t) y (204100 + s) = A (204100 + s)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    COND_CASES_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `KIND t = 15` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP]] THEN
  ASM_SIMP_TAC[WP; SUMP; IN_SLOTS_UPD; SLOTS_64_UPD; TRI_FIT] THEN
  ASM_REWRITE_TAC[UPD]);;

let MATCH_61 = prove
 (`!vl pl K o' l kn A c.
     TABLED A vl pl K /\ SLOTS_64 A /\ STEADY kn l /\
     SUF A (c + 1) l /\ c + LENGTH l < 200000 /\
     ALL (\t. t < 18446744073709551616) l /\
     (!s. MEM s kn ==> pl (A (204100 + s)))
     ==> WP (SUMP (\(B,c'). c' = c + LENGTH l /\ IN_SLOTS A B /\
                     SLOTS_64 B /\
                     (!s. MEM s kn ==> B (204100 + s) = A (204100 + s)) /\
                     (!s. MEM s (WRITTEN l) /\ ~(s = 0) /\ ~(s = 1)
                          ==> pl (B (204100 + s))) /\
                     !t. MEM t l ==> TRI_FIT vl K o' (\s. B (204100 + s)) t)
                  (\B. IN_SLOTS A B /\ SLOTS_64 B))
            (cw_match_61 o' (A,c,LENGTH l))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[sdef match_defs "cw_match_61"] THEN
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ITER_NEXT THEN
    REWRITE_TAC[sdef match_defs "cw_match_61_body"] THEN
    ASM_REWRITE_TAC[LENGTH; WP; SUMP; ADD_CLAUSES; IN_SLOTS_REFL; MEM;
                    WRITTEN] THEN MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUF_CONS; ALL; LENGTH; ADD1] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ITER_NEXT THEN
  REWRITE_TAC[sdef match_defs "cw_match_61_body"] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONJUNCT2 STEADY]) THEN
  ASM_CASES_TAC `MEM (SLOT_I h) kn` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `MEM (SLOT_J h) kn` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPEC `h:num` SLOT_LT) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(A:num->num) (204100 + SLOT_I h) < 64 /\
                A (204100 + SLOT_J h) < 64` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SLOTS_64]; ALL_TAC] THEN
  MP_TAC(SPECL [`A:num->num`; `c + 1`; `h:num`; `LENGTH(t:num list) + 1`;
    `if o' = 0 then TAB A (A (204100 + SLOT_J h)) (A (204100 + SLOT_I h))
     else TAB A (A (204100 + SLOT_I h)) (A (204100 + SLOT_J h))`;
    `vl:num->num->num->bool`; `pl:num->bool`; `K:num->num`; `o':num`;
    `kn:num list`; `t:num list`] MATCH_30) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~(LENGTH(t:num list) + 1 = 0)`
   (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `WADD c 1 = c + 1 /\ c + 1 < 345536`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WAND_31; GSYM SLOT_I; GSYM SLOT_J] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `!s. s < 32 ==> WADD s 204100 = 204100 + s /\
                               204100 + s < 345536` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `!x y. x < 64 /\ y < 64
          ==> WADD (WADD (WMUL x 64) y) 200000 = 200000 + 64 * x + y /\
              200000 + 64 * x + y < 345536` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TAB] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `WADD`)) (concl th))) THEN
  GEN_REWRITE_TAC RAND_CONV [MESON[]
   `(if o' = 0 then cw_match_30 A c h x m else cw_match_30 A c h y m) =
    cw_match_30 A c h (if o' = 0 then x else y) m`] THEN
  MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[SUMP] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[IN_SLOTS_REFL]] THEN
  REWRITE_TAC[SUMP; FORALL_PAIR_THM; ADD_SUB] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `c':num`; `m':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`CONS (SLOT_K h) kn`; `B:num->num`; `c + 1`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[TABLED_SLOTS];
      MATCH_MP_TAC SUF_SAME THEN EXISTS_TAC `A:num->num` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ALL_TAC; ASM_ARITH_TAC] THEN
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [IN_SLOTS]) THEN
      ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[SUMP; FORALL_PAIR_THM] THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[IN_SLOTS_TRANS]] THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `c':num`] THEN
  REWRITE_TAC[MEM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `C (204100 + SLOT_K h) = (B:num->num) (204100 + SLOT_K h)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. MEM s kn ==> C (204100 + s) = (B:num->num) (204100 + s)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ASM_MESON_TAC[IN_SLOTS_TRANS];
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    GEN_TAC THEN REWRITE_TAC[WRITTEN] THEN COND_CASES_TAC THEN
    REWRITE_TAC[MEM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `TRI_FIT vl K o' (\s. B (204100 + s)) h` THEN
    REWRITE_TAC[TRI_FIT] THEN ASM_SIMP_TAC[]]);;

(* a pair of the list *)

let PAIR_FIT = new_definition
 `PAIR_FIT A (sl:num->num) p <=>
    ~(sl (p MOD 32) = sl (p DIV 32)) /\
    TAB A (sl (p MOD 32)) (sl (p DIV 32)) = 0 /\
    TAB A (sl (p DIV 32)) (sl (p MOD 32)) = 0`;;

let MATCH_91 = prove
 (`!A l c. SLOTS_64 A /\ SUF A (c + 1) l /\ c + LENGTH l < 200000 /\
           ALL (\p. p < 1024) l
           ==> WP (\r. r = 0 \/ r = 1 /\
                       !p. MEM p l ==> PAIR_FIT A (\s. A (204100 + s)) p)
                  (cw_match_91 A (c,LENGTH l))`,
  GEN_TAC THEN REWRITE_TAC[sdef match_defs "cw_match_91"] THEN
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ITER_NEXT THEN
    REWRITE_TAC[sdef match_defs "cw_match_91_body"; LENGTH; WP; SUMP; MEM];
    ALL_TAC] THEN
  REWRITE_TAC[SUF_CONS; ALL; LENGTH; ADD1] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ITER_NEXT THEN
  REWRITE_TAC[sdef match_defs "cw_match_91_body"] THEN
  SUBGOAL_THEN `~(LENGTH(t:num list) + 1 = 0)`
   (fun th -> REWRITE_TAC[th]) THENL [ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `WADD c 1 = c + 1 /\ c + 1 < 345536 /\
                WSUB (LENGTH(t:num list) + 1) 1 = LENGTH t`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WAND_31] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `h MOD 32 < 32 /\ h DIV 32 < 32` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!s. s < 32 ==> WADD s 204100 = 204100 + s /\
                               204100 + s < 345536` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(A:num->num) (204100 + h MOD 32) < 64 /\
                A (204100 + h DIV 32) < 64` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SLOTS_64]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x < 64 /\ y < 64
          ==> WADD (WADD (WMUL x 64) y) 200000 = 200000 + 64 * x + y /\
              200000 + 64 * x + y < 345536` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM TAB] THEN
  REPEAT(COND_CASES_TAC THEN
         TRY(REWRITE_TAC[WP; SUMP] THEN NO_TAC)) THEN
  REWRITE_TAC[WP; SUMP] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c + 1` o
    check (can (find_term is_wp) o concl)) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN X_GEN_TAC `r:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[MEM] THEN DISJ2_TAC THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[PAIR_FIT]);;

(* the whole comparison; the words of a configuration *)

let MATCH_WP = prove
 (`!A c x y o' tris pairs vl pl K.
     TABLED A vl pl K /\ SLOTS_64 A /\ STEADY [1;0] tris /\
     x < 64 /\ y < 64 /\ pl x /\ pl y /\
     SUF A c (CONS (LENGTH tris) (APPEND tris (CONS (LENGTH pairs) pairs))) /\
     c + LENGTH tris + LENGTH pairs + 2 < 200000 /\
     ALL (\t. t < 18446744073709551616) tris /\ ALL (\p. p < 1024) pairs
     ==> WP (\(B,r). IN_SLOTS A B /\ SLOTS_64 B /\
                     (r = 0 \/
                      r = 1 /\ B 204100 = x /\ B 204101 = y /\
                      (!s. MEM s (WRITTEN tris) ==> pl (B (204100 + s))) /\
                      (!t. MEM t tris
                           ==> TRI_FIT vl K o' (\s. B (204100 + s)) t) /\
                      (!p. MEM p pairs
                           ==> PAIR_FIT A (\s. B (204100 + s)) p)))
            (cw_match A c x y o')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef match_defs "cw_match"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `A1 = UPD (UPD A 204100 x) 204101 y` THEN
  SUBGOAL_THEN `(A1:num->num) 204100 = x /\ A1 204101 = y`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `IN_SLOTS A A1` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[IN_SLOTS; UPD] THEN
    REPEAT STRIP_TAC THEN
    REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SLOTS_64 A1` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN UNDISCH_TAC `SLOTS_64 A` THEN
    REWRITE_TAC[SLOTS_64; UPD] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `SUF A1 c (CONS (LENGTH(tris:num list))
      (APPEND tris (CONS (LENGTH(pairs:num list)) pairs)))`
  MP_TAC THENL
   [MATCH_MP_TAC SUF_SAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN CONJ_TAC THENL
     [ALL_TAC; ASM_ARITH_TAC] THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [IN_SLOTS]) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUF_CONS; SUF_APPEND] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `c < 345536` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`vl:num->num->num->bool`; `pl:num->bool`; `K:num->num`;
    `o':num`; `tris:num list`; `[1;0]`; `A1:num->num`; `c:num`]
    MATCH_61) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[MEM] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[TABLED_SLOTS]; ASM_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH]]; DISCH_TAC] THEN
  MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[SUMP; SUMCASE; FORALL_PAIR_THM; WP] THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[IN_SLOTS_TRANS]] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `c':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i < 200000 ==> (B:num->num) i = A1 i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [IN_SLOTS]) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) ((c + 1) + LENGTH(tris:num list)) =
                LENGTH(pairs:num list)` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(A1:num->num) ((c + 1) + LENGTH(tris:num list))` THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ASM_REWRITE_TAC[]] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `WADD (c + LENGTH(tris:num list)) 1 = (c + 1) + LENGTH tris /\
                (c + 1) + LENGTH tris < 345536`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `pairs:num list`;
    `(c + 1) + LENGTH(tris:num list)`] MATCH_91) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MATCH_MP_TAC SUF_SAME THEN EXISTS_TAC `A1:num->num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN X_GEN_TAC `r:num` THEN REWRITE_TAC[WP] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `IN_SLOTS A B` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SLOTS_TRANS]; ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
    (CONJUNCTS_THEN2 (fun th -> REWRITE_TAC[th]) ASSUME_TAC)) THEN
  DISJ2_TAC THEN
  FIRST_X_ASSUM(fun th -> if can (find_term ((=) `[1;0]`)) (concl th)
    then MP_TAC(SPEC `0` th) THEN MP_TAC(SPEC `1` th) else NO_TAC) THEN
  REWRITE_TAC[MEM; ARITH] THEN DISCH_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `s = 0` THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    ASM_CASES_TAC `s = 1` THENL [ASM_REWRITE_TAC[ARITH]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `p < 1024` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (204100 + p MOD 32) < 64 /\
                B (204100 + p DIV 32) < 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SLOTS_64]) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!u v. u < 64 /\ v < 64 ==> TAB A u v = TAB B u v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[TAB] THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [IN_SLOTS]) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `PAIR_FIT B (\s. B (204100 + s)) p` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[PAIR_FIT] THEN ASM_SIMP_TAC[]);;

(* the word of an entry; ENTRY_OF A dx dy p e: the entry e is at p *)

let ENTRY_IN = new_definition
 `ENTRY_IN (A:num->num) dx dy p
     (m,C:num#(num#num)list#(num list)list,tris,pairs,od) <=>
    SUF A p (CONS (LENGTH tris + LENGTH pairs + 4) (CONS m
      (CONS (LENGTH tris) (APPEND tris (CONS (LENGTH pairs) pairs))))) /\
    p + LENGTH tris + LENGTH pairs + 4 < 200000 /\
    ~(m = 0) /\ m < 32 /\ ~(dx = 0) /\ ~(dy = 0) /\
    ALL (\t. t < 18446744073709551616) tris /\
    MEM C GOOD /\ CONF_SEEN C (dx,dy,tris,pairs) od`;;

let ENTRIES_IN = define
 `(ENTRIES_IN A dx dy p [] <=> p < 200000 /\ A p = 0) /\
  (ENTRIES_IN A dx dy p (CONS e l) <=>
     ENTRY_IN A dx dy p e /\ ENTRIES_IN A dx dy (p + A p) l)`;;

(* a good configuration near w *)

let NEARBY = new_definition
 `NEARBY (G:(A->bool)#(A->A->bool)#(A->A->A)) w <=>
    ?C f. MEM C GOOD /\ APPEARS C G f /\
          !u. u IN INNER C ==>
              f u = w \/ ADJ G w (f u) \/ ?v. ADJ G w v /\ ADJ G v (f u)`;;

let FANNED_REACH = prove
 (`!n K i x y z. FANNED n K i x y z
     ==> x = 5 * n /\ y = i /\ z = BEFORE n i \/
         x = BEFORE n i /\ y = i /\ z = n + BEFORE n i \/
         ?j. REACH (K i) j /\ REACH (K i) (j + 1) /\
             x = OVER n (K i) i j /\ y = i /\ z = OVER n (K i) i (j + 1)`,
  REWRITE_TAC[FANNED] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [SIMP_TAC[]; SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[REACH] THEN ASM_ARITH_TAC);;

let PLACED_1 = prove
 (`!n K i. SPAN n i ==> PLACED n K (5 * n) /\ PLACED n K i /\
                        PLACED n K (BEFORE n i) /\
                        PLACED n K (n + BEFORE n i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[PLACED] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISJ2_TAC THEN DISJ1_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`; `1`] THEN
  ASM_REWRITE_TAC[REACH; OVER; ARITH]);;

let FANNED_PLACED = prove
 (`!n K i x y z. SPAN n i /\ FANNED n K i x y z
                 ==> PLACED n K x /\ PLACED n K y /\ PLACED n K z`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o MATCH_MP FANNED_REACH)) THEN
  ASM_SIMP_TAC[PLACED_1] THEN REWRITE_TAC[PLACED] THEN
  CONJ_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN ASM_MESON_TAC[]);;

let LISTED_PLACED = prove
 (`!n K x y z. LISTED n K x y z
               ==> PLACED n K x /\ PLACED n K y /\ PLACED n K z`,
  REWRITE_TAC[LISTED] THEN MESON_TAC[FANNED_PLACED]);;

let LISTED_TRI = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K x y z.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ LISTED n K x y z
     ==> TRI G (PV G w v n x) (PV G w v n y) (PV G w v n z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i x y z. SPAN n i /\ FANNED n K i x y z
              ==> TRI G (PV G (w:A) v n x) (PV G w v n y) (PV G w v n z)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (MP_TAC o MATCH_MP FANNED_REACH)) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
      PV_TRIS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y z:A. TRI G x y z ==> TRI G z x y` ASSUME_TAC THENL
   [REWRITE_TAC[TRI] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LISTED]) THEN
  ASM_MESON_TAC[]);;

let EDGED_FANPAIR = prove
 (`!n K p q. EDGED n K p q ==> ?i. SPAN n i /\ FANPAIR n K i (K i) p q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EDGED] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `i:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FANPAIR] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [SIMP_TAC[]; SIMP_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    ASM_CASES_TAC `j = 1` THENL
     [ASM_REWRITE_TAC[OVER]; ALL_TAC] THEN
    REPEAT DISJ2_TAC THEN EXISTS_TAC `j - 1` THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REACH]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `j - 1 + 1 = j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    REPEAT DISJ2_TAC THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[] THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REACH])) THEN
    ARITH_TAC;
    SIMP_TAC[]]);;

let PLACED_LE = prove
 (`!n K p. 5 <= n /\ n <= 12 /\ PLACED n K p ==> p <= 5 * n /\ p < 64`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PLACED] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`n:num`; `K(i:num):num`; `i:num`; `j:num`] OVER_LT) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REACH]) THEN
      ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[] THEN ARITH_TAC]]);;

(* the table of a wheel *)

let TABLE_TABLED = prove
 (`!A n K. 5 <= n /\ n <= 12 /\ TABLE_FOR A n K /\
           (!p. p <= 5 * n ==> A (204200 + p) = K p)
           ==> TABLED A (LISTED n K) (PLACED n K) K`,
  REWRITE_TAC[TABLE_FOR; TABLE_OK; TABLED] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LISTED_PLACED] THEN
  ASM_MESON_TAC[PLACED_LE]);;

(* the vertices that have a place are near w *)

let PLACED_NEAR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K p.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ PLACED n K p
     ==> PV G w v n p = w \/ ADJ G w (PV G w v n p) \/
         ?u. ADJ G w u /\ ADJ G u (PV G w v n p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PLACED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PV_HUB];
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
      SPAN_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISJ2_TAC THEN DISJ1_TAC THEN ASM_SIMP_TAC[PV_SPOKE] THEN
    ASM_MESON_TAC[SPOKE_ADJ];
    DISCH_THEN(X_CHOOSE_THEN `i:num` (X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
      SPAN_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`;
      `j:num`] REACH_FAR) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `SPOKE G w (v:A) i` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SPOKE_ADJ]]);;

let TRI_CYCLE_2 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w. TRI G u v w <=> TRI G v w u`,
  REWRITE_TAC[TRI] THEN MESON_TAC[]);;

(* what one comparison says for a wheel that has the degrees K *)

let FITTING = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K A B o' C dx dy tris pairs od
    x y.
     WHEEL_AT G w v n /\ n <= 12 /\ KNOWN G w v n K /\ TABLE_FOR A n K /\
     MEM C GOOD /\ CONF_SEEN C (dx,dy,tris,pairs) od /\
     B 204100 = x /\ B 204101 = y /\ PLACED n K x /\ PLACED n K y /\
     K x = dx /\ K y = dy /\ ~(dx = 0) /\ ~(dy = 0) /\
     (!s. MEM s (WRITTEN tris) ==> PLACED n K (B (204100 + s))) /\
     (!t. MEM t tris
          ==> TRI_FIT (LISTED n K) K o' (\s. B (204100 + s)) t) /\
     (!p. MEM p pairs ==> PAIR_FIT A (\s. B (204100 + s)) p)
     ==> SLOTS_HOLD G (o' = 0) (\s. PV G w v n (B (204100 + s)))
           (dx,dy,tris,pairs)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SLOTS_HOLD] THEN
  SUBGOAL_THEN `5 <= n` ASSUME_TAC THENL
   [ASM_MESON_TAC[WHEEL_AT]; ALL_TAC] THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A)) /\ ADJ G w v`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[WHEEL_AT; TIGHT_ROTATION]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. PLACED n K p /\ ~(K p = 0)
        ==> CLASS (DEG G (PV G (w:A) v n p)) = K p` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [KNOWN]) THEN
    ASM_MESON_TAC[PLACED_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. MEM s (WRITTEN tris)
    ==> PV G (w:A) v n (B (204100 + s)) IN VERT G` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`;
      `(B:num->num) (204100 + s)`] PLACED_NEAR) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[ROTATION]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; ARITH] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `TRI_FIT (LISTED n K) K o' (\s. B (204100 + s)) t`
    MP_TAC THENL
     [ASM_SIMP_TAC[]; REWRITE_TAC[TRI_FIT]] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      COND_CASES_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THENL
       [REWRITE_TAC[TRI_CYCLE_2]; ALL_TAC] THEN
      MATCH_MP_TAC LISTED_TRI THEN EXISTS_TAC `K:num->num` THEN
      ASM_REWRITE_TAC[];
      STRIP_TAC THEN
      SUBGOAL_THEN `K ((B:num->num) (204100 + SLOT_K t)) = KIND t`
        (fun th -> ASM_MESON_TAC[th; LISTED_PLACED]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `p:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `PAIR_FIT A (\s. B (204100 + s)) p` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[PAIR_FIT] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`;
    `(B:num->num) (204100 + p MOD 32)`; `(B:num->num) (204100 + p DIV 32)`]
    PLACED_PAIR) THEN
  ASM_SIMP_TAC[NEAR_PAIR] THEN
  SUBGOAL_THEN
   `!p q. EDGED n K p q ==> ~(TAB A p q = 0) \/ ~(TAB A q p = 0)`
   (fun th -> ASM_MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP EDGED_FANPAIR) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `TABLE_FOR`)) (concl th))) THEN
  REWRITE_TAC[TABLE_FOR; TABLE_OK] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MESON_TAC[]);;

(* only the words from lo up to hi, and the stack up to t, change *)

let FRAME = new_definition
 `FRAME lo hi t (A:num->num) B <=>
    !i. i < lo \/ hi <= i /\ i < 330000 \/ t < i ==> B i = A i`;;

let FRAME_REFL = prove
 (`!lo hi t A. FRAME lo hi t A A`,REWRITE_TAC[FRAME]);;

let FRAME_TRANS = prove
 (`!lo hi t A B C. FRAME lo hi t A B /\ FRAME lo hi t B C
                   ==> FRAME lo hi t A C`,
  REWRITE_TAC[FRAME] THEN MESON_TAC[]);;

let FRAME_MONO = prove
 (`!lo hi t lo' hi' t' A B.
     FRAME lo hi t A B /\ lo' <= lo /\ hi <= hi' /\ t <= t'
     ==> FRAME lo' hi' t' A B`,
  REWRITE_TAC[FRAME] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let SLOTS_FRAME = prove
 (`!A B t. IN_SLOTS A B /\ 330000 <= t ==> FRAME 204100 204132 t A B`,
  REWRITE_TAC[FRAME; IN_SLOTS] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* a configuration was found in the table of A; B has the slots *)

let HIT = new_definition
 `HIT (A:num->num) n K <=>
    ?B x y o' C tris pairs od.
      SLOTS_64 B /\ MEM C GOOD /\ CONF_SEEN C (K x,K y,tris,pairs) od /\
      ALL (\p. p < 1024) pairs /\
      B 204100 = x /\ B 204101 = y /\ PLACED n K x /\ PLACED n K y /\
      ~(K x = 0) /\ ~(K y = 0) /\
      (!s. MEM s (WRITTEN tris) ==> PLACED n K (B (204100 + s))) /\
      (!t. MEM t tris
           ==> TRI_FIT (LISTED n K) K o' (\s. B (204100 + s)) t) /\
      (!p. MEM p pairs ==> PAIR_FIT A (\s. B (204100 + s)) p)`;;

let TAB_SAME = prove
 (`!A B x y. (!i. i < 204100 ==> B i = A i) /\ x < 64 /\ y < 64
             ==> TAB B x y = TAB A x y`,
  REWRITE_TAC[TAB] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let HIT_SAME = prove
 (`!A A' n K. HIT A n K /\ (!i. i < 204100 ==> A' i = A i) ==> HIT A' n K`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HIT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `p < 1024` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (204100 + p MOD 32) < 64 /\
                B (204100 + p DIV 32) < 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SLOTS_64]) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `PAIR_FIT A (\s. B (204100 + s)) p` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[PAIR_FIT] THEN
  MP_TAC(SPECL [`A:num->num`; `A':num->num`] TAB_SAME) THEN
  ASM_SIMP_TAC[]);;

let HIT_NEARBY = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K A.
     WHEEL_AT G w v n /\ n <= 12 /\ KNOWN G w v n K /\ TABLE_FOR A n K /\
     HIT A n K ==> NEARBY G w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HIT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `A:num->num`;
    `B:num->num`; `o':num`; `C:num#(num#num)list#(num list)list`;
    `(K:num->num) x`; `(K:num->num) y`; `tris:num list`; `pairs:num list`;
    `od:num list`; `x:num`; `y:num`] FITTING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `TIGHT (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
                !u. u IN VERT G ==> 5 <= DEG G u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[WHEEL_AT]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `o' = 0`; `\s. PV G w v n ((B:num->num) (204100 + s)):A`;
    `C:num#(num#num)list#(num list)list`; `(K:num->num) x`;
    `(K:num->num) y`; `tris:num list`; `pairs:num list`; `od:num list`]
    CONF_APPEARS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TIGHT_ROTATION; ROTATION];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[NEARBY] THEN
  MAP_EVERY EXISTS_TAC [`C:num#(num#num)list#(num list)list`; `f:num->A`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:num` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST1_TAC)) THEN
  MATCH_MP_TAC PLACED_NEAR THEN EXISTS_TAC `K:num->num` THEN
  ASM_SIMP_TAC[]);;

let ENTRY_SAME = prove
 (`!A B dx dy p e. (!i. i < 200000 ==> B i = A i) /\ ENTRY_IN A dx dy p e
                   ==> ENTRY_IN B dx dy p e`,
  REWRITE_TAC[FORALL_PAIR_THM; ENTRY_IN] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUF_SAME THEN EXISTS_TAC `A:num->num` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LENGTH; LENGTH_APPEND] THEN
  ASM_ARITH_TAC);;

let ENTRIES_SAME = prove
 (`!A B dx dy l p. (!i. i < 200000 ==> B i = A i) /\ ENTRIES_IN A dx dy p l
                   ==> ENTRIES_IN B dx dy p l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ENTRIES_IN] THENL
   [ASM_MESON_TAC[]; REPEAT STRIP_TAC] THENL
   [ASM_MESON_TAC[ENTRY_SAME]; ALL_TAC] THEN
  SUBGOAL_THEN `p < 200000` ASSUME_TAC THENL
   [UNDISCH_TAC `ENTRY_IN A dx dy p h` THEN SPEC_TAC(`h:num#(num#(num#num)
      list#(num list)list)#num list#num list#num list`,`h:num#(num#(num#num)
      list#(num list)list)#num list#num list#num list`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; ENTRY_IN] THEN ARITH_TAC;
    ASM_SIMP_TAC[]]);;

let TABLED_FRAME = prove
 (`!A B vl pl K. TABLED A vl pl K /\
                 (!i. i < 204100 \/ 204132 <= i /\ i < 330000
                      ==> B i = A i) /\ (!p. pl p ==> p < 64)
                 ==> TABLED B vl pl K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TABLED]) THEN STRIP_TAC THEN
  REWRITE_TAC[TABLED] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `TAB B y x = TAB A y x` SUBST1_TAC THENL
     [REWRITE_TAC[TAB] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    FIRST_X_ASSUM ACCEPT_TAC;
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A:num->num) (204200 + p)` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `p < 64` MP_TAC THENL [ASM_SIMP_TAC[]; ARITH_TAC]]);;

let ONE_MATCH = prove
 (`!n K x y A p o' m C tris pairs od.
     TABLED A (LISTED n K) (PLACED n K) K /\ SLOTS_64 A /\
     x < 64 /\ y < 64 /\ PLACED n K x /\ PLACED n K y /\
     ENTRY_IN A (K x) (K y) p (m,C,tris,pairs,od)
     ==> WP (\(B,r). IN_SLOTS A B /\ SLOTS_64 B /\ (r = 0 \/ HIT A n K))
            (cw_match A (p + 2) x y o')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ENTRY_IN; SUF_CONS;
    ARITH_RULE `(p + 1) + 1 = p + 2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`A:num->num`; `p + 2`; `x:num`; `y:num`; `o':num`;
    `tris:num list`; `pairs:num list`; `LISTED n K`; `PLACED n K`;
    `K:num->num`] MATCH_WP) THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [CONF_SEEN]) THEN
  FIRST_ASSUM(MP_TAC o el 10 o CONJUNCTS o
    GEN_REWRITE_RULE I [CONF_SEEN]) THEN
  DISCH_TAC THEN DISCH_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUF_CONS; ARITH_RULE `(p + 2) + 1 = (p + 1) + 2`] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `r:num`] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[HIT; ARITH] THEN
  MAP_EVERY EXISTS_TAC [`B:num->num`; `x:num`; `y:num`; `o':num`;
    `C:num#(num#num)list#(num list)list`; `tris:num list`;
    `pairs:num list`; `od:num list`] THEN
  ASM_REWRITE_TAC[]);;

(* the search through the configurations for one pair x, y *)

let ENTRIES_36 = prove
 (`!n K x y l A p.
     TABLED A (LISTED n K) (PLACED n K) K /\ SLOTS_64 A /\
     x < 64 /\ y < 64 /\ PLACED n K x /\ PLACED n K y /\
     ENTRIES_IN A (K x) (K y) p l
     ==> WP (SUMP (\(B,q). IN_SLOTS A B /\ SLOTS_64 B /\ HIT A n K /\
                           q + 1 < 200000 /\ ~(B (q + 1) = 0) /\
                           B (q + 1) < 32)
            (SUMP (\(B,q). IN_SLOTS A B /\ SLOTS_64 B /\ HIT A n K /\
                           q + 1 < 200000 /\ ~(B (q + 1) = 0) /\
                           B (q + 1) < 32)
                  (\B. IN_SLOTS A B /\ SLOTS_64 B)))
            (cw_entries_36 x y (A,p))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[sdef entries_defs "cw_entries_36"] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[ENTRIES_IN] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ITER_NEXT THEN
    REWRITE_TAC[sdef entries_defs "cw_entries_36_body"] THEN
    ASM_REWRITE_TAC[] THEN RUN_TAC THEN
    ASM_REWRITE_TAC[SUMP; IN_SLOTS_REFL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
  SPEC_TAC(`h:num#(num#(num#num)
      list#(num list)list)#num list#num list#num list`,`h:num#(num#(num#num)
      list#(num list)list)#num list#num list#num list`) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `C1:num`; `C2:(num#num)list`;
    `C3:(num list)list`; `tris:num list`; `pairs:num list`;
    `od:num list`] THEN
  ABBREV_TAC `C = (C1:num,(C2:(num#num)list,(C3:(num list)list)))` THEN
  DISCH_TAC THEN REWRITE_TAC[ENTRIES_IN] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ITER_NEXT THEN
  REWRITE_TAC[sdef entries_defs "cw_entries_36_body"] THEN
  SUBGOAL_THEN
   `!B o'. TABLED B (LISTED n K) (PLACED n K) K /\ SLOTS_64 B /\
           ENTRY_IN B (K x) (K y) p (m,C,tris,pairs,od)
     ==> WP (\(B',r). IN_SLOTS B B' /\ SLOTS_64 B' /\ (r = 0 \/ HIT B n K))
            (cw_match B (p + 2) (x:num) y o')` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ONE_MATCH THEN
    MAP_EVERY EXISTS_TAC [`m:num`; `C:num#(num#num)list#(num list)list`;
      `tris:num list`; `pairs:num list`; `od:num list`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ENTRY_IN]) THEN
  REWRITE_TAC[SUF_CONS] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `WADD p 2 = p + 2 /\ p < 345536 /\ ~((A:num->num) p = 0) /\
    WADD (A p) p = p + A p`
   (fun th -> REWRITE_TAC[th] THEN MP_TAC th) THENL
   [ASM_REWRITE_TAC[] THEN CONV_ASM W_CONV THEN ASM_ARITH_TAC;
    STRIP_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  SUBGOAL_THEN
   `!B:num->num. IN_SLOTS A B ==> !i. i < 200000 ==> B i = A i`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_SLOTS] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!B. IN_SLOTS A B /\ SLOTS_64 B ==> p + 1 < 200000 /\ ~(B (p + 1) = 0) /\
                                       B (p + 1) < 32` ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `p + 1 < 200000` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`A:num->num`; `0`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `r:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  COND_CASES_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `ENTRY_IN B (K(x:num)) (K(y:num)) p (m,C,tris,pairs,od) /\
                TABLED B (LISTED n K) (PLACED n K) K` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ENTRY_SAME; TABLED_SLOTS]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`B:num->num`; `1`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`D:num->num`; `s:num`] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `IN_SLOTS A D` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_SLOTS_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `HIT B n K ==> HIT A n K` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC HIT_SAME THEN EXISTS_TAC `B:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [IN_SLOTS] o
      check (fun th -> concl th = `IN_SLOTS A B`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP] THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `(D:num->num) p = A p` SUBST1_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `p + 1 < 200000 ==> p < 200000`]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`D:num->num`; `p + (A:num->num) p`] o
    check (fun th -> can (find_term ((=) `ENTRIES_IN`)) (concl th) &&
      is_forall (concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[TABLED_SLOTS]; ALL_TAC] THEN
    MATCH_MP_TAC ENTRIES_SAME THEN EXISTS_TAC `A:num->num` THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      can (find_term ((=) `ENTRIES_IN`)) (concl th))) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN REWRITE_TAC[WP; SUMP] THEN
  SUBGOAL_THEN `HIT D n K ==> HIT A n K` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC HIT_SAME THEN EXISTS_TAC `D:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [IN_SLOTS] o
      check (fun th -> concl th = `IN_SLOTS A D`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  REPEAT(MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC) THEN
  REWRITE_TAC[SUMP; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[IN_SLOTS_TRANS]);;

let ENTRIES_WP = prove
 (`!n K x y l A p x30.
     TABLED A (LISTED n K) (PLACED n K) K /\ SLOTS_64 A /\
     x < 64 /\ y < 64 /\ PLACED n K x /\ PLACED n K y /\
     ENTRIES_IN A (K x) (K y) p l /\
     (!q. PLACED n K q ==> q < 64)
     ==> WP (\(B,r). FRAME 204100 204132 345419 A B /\ SLOTS_64 B /\ r < 32 /\
                     (~(r = 0) ==> HIT A n K))
            (cw_entries A p x y x30)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef entries_defs "cw_entries"] THEN
  REWRITE_TAC[WP_OBIND] THEN ABBREV_TAC `A1 = UPD A 345419 x30` THEN
  SUBGOAL_THEN `!i. ~(i = 345419) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 345419 = x30` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `FRAME 204100 204132 345419 A A1` ASSUME_TAC THENL
   [REWRITE_TAC[FRAME] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `K:num->num`; `x:num`; `y:num`;
    `l:(num#(num#(num#num)list#(num list)list)#
        num list#num list#num list)list`; `A1:num->num`; `p:num`]
    ENTRIES_36) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC TABLED_FRAME THEN EXISTS_TAC `A:num->num` THEN
      ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[SLOTS_64] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(A1:num->num) (204100 + s) = A (204100 + s)`
      SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        ASM_MESON_TAC[SLOTS_64]];
      MATCH_MP_TAC ENTRIES_SAME THEN EXISTS_TAC `A:num->num` THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    DISCH_TAC] THEN
  SUBGOAL_THEN `HIT A1 n K ==> HIT A n K` ASSUME_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC HIT_SAME THEN EXISTS_TAC `A1:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!B. IN_SLOTS A1 B ==> FRAME 204100 204132 345419 A B /\ B 345419 = x30`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[FRAME_TRANS; SLOTS_FRAME; ARITH_RULE `330000 <= 345419`];
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) 345419` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [IN_SLOTS]) THEN
      ARITH_TAC]; ALL_TAC] THEN
  MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  SUBGOAL_THEN `!q. q + 1 < 200000 ==> WADD q 1 = q + 1 /\ q + 1 < 345536`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `!i. ~(i = 345419) ==> (A1:num->num) i = A i`)) THEN
  REPEAT(MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC) THEN
  REWRITE_TAC[SUMP; SUMCASE; FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> FIRST_X_ASSUM(fun h ->
    STRIP_ASSUME_TAC(MATCH_MP th h) THEN NO_TAC ORELSE
    STRIP_ASSUME_TAC(MATCH_MP th h))) THEN
  TRY(FIRST_X_ASSUM(fun th -> FIRST_ASSUM(fun h ->
    STRIP_ASSUME_TAC(MATCH_MP th h)))) THEN
  ASM_REWRITE_TAC[WP; ARITH] THEN ASM_MESON_TAC[]);;

(* what is needed for a search *)

let INDEXED = new_definition
 `INDEXED (A:num->num) <=>
    !i j. i <= 8 /\ j <= 8 ==> ?l. ENTRIES_IN A i j (A (16 * i + j)) l`;;

let SET_UP = new_definition
 `SET_UP (A:num->num) n K <=>
    A 204500 = n /\ 5 <= n /\ n <= 12 /\ SLOTS_64 A /\
    TABLED A (LISTED n K) (PLACED n K) K /\
    (!p. p <= 5 * n ==> A (204200 + p) = K p /\ K p <= 8) /\ INDEXED A`;;

let INDEXED_SAME = prove
 (`!A B. INDEXED A /\ (!i. i < 200000 ==> B i = A i) ==> INDEXED B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INDEXED] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(B:num->num) (16 * i + j) = A (16 * i + j)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[ENTRIES_SAME]);;

let SET_UP_FRAME = prove
 (`!A B n K t. SET_UP A n K /\ FRAME 204100 204132 t A B /\ SLOTS_64 B
               ==> SET_UP B n K`,
  REWRITE_TAC[SET_UP; FRAME] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 204100 \/ 204132 <= i /\ i < 330000
                    ==> (B:num->num) i = A i` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[ARITH_RULE `204132 <= 204500 /\ 204500 < 330000`];
    MATCH_MP_TAC TABLED_FRAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PLACED_LE];
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(B:num->num) (204200 + p) = A (204200 + p)`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC INDEXED_SAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let HIT_FRAME = prove
 (`!A B n K t. HIT B n K /\ FRAME 204100 204132 t A B ==> HIT A n K`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HIT_SAME THEN
  EXISTS_TAC `B:num->num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN MESON_TAC[]);;

(* the pairs x, y for one x *)

let SEARCH_47 = prove
 (`!A n K x c.
     SET_UP A n K /\ x <= 5 * n /\ ~(K x = 0)
     ==> WP (SUMP (\(B,r). FRAME 204100 204132 345419 A B /\ SLOTS_64 B /\
                           r < 32 /\ HIT A n K)
                  (\B. FRAME 204100 204132 345419 A B /\ SLOTS_64 B))
            (cw_search_47 c x n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef search_defs "cw_search_47"] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SET_UP]) THEN
  MP_TAC(ISPECL
   [`\(B:num->num,y). y <= 5 * n + 1 /\ FRAME 204100 204132 345419 A B /\
                      SLOTS_64 B`;
    `\(B:num->num,y). (5 * n + 1) - y`;
    `SUMP (\(B,r). FRAME 204100 204132 345419 A B /\ SLOTS_64 B /\
                           r < 32 /\ HIT A n K)
          (\B. FRAME 204100 204132 345419 A B /\ SLOTS_64 B)`;
    `cw_search_47_body c x n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             ASM_REWRITE_TAC[FRAME_REFL; LE_0]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `y:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef search_defs "cw_search_47_body"] THEN
  SUBGOAL_THEN `SET_UP B n K` MP_TAC THENL
   [ASM_MESON_TAC[SET_UP_FRAME]; ALL_TAC] THEN
  REWRITE_TAC[SET_UP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `WADD (WADD n (WMUL n 4)) 1 = 5 * n + 1` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `y < 5 * n + 1` THENL
   [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP]] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `y <= 5 * n /\ y < 64 /\ x < 64` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `WADD (WADD (WMUL x 64) y) 200000 = 200000 + 64 * x + y /\
    200000 + 64 * x + y < 345536 /\ WADD y 1 = y + 1 /\
    WADD x 204200 = 204200 + x /\ 204200 + x < 345536 /\
    WADD y 204200 = 204200 + y /\ 204200 + y < 345536`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM TAB] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`y:num`; `x:num`] o CONJUNCT1 o
    GEN_REWRITE_RULE I [TABLED] o check (fun th ->
      can (find_term ((=) `TABLED B`)) (concl th))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `y + 1 <= 5 * n + 1 /\ (5 * n + 1) - (y + 1) < (5 * n + 1) - y`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `y < 5 * n + 1` THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_REWRITE_TAC[WP; SUMP];
    ASM_REWRITE_TAC[WP; SUMP; ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `~(z + 1 = 0) /\ ~(z + 1 = 255)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP LISTED_PLACED) THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(K:num->num) x <= 8 /\ (K:num->num) y <= 8`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `WADD (WMUL (K(x:num)) 16) (K(y:num)) = 16 * K x + K y /\
                16 * K x + K y < 345536` (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(K:num->num) x`; `(K:num->num) y`] o
    GEN_REWRITE_RULE I [INDEXED] o check (fun th ->
      concl th = `INDEXED B`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC
    `l:(num#(num#(num#num)list#(num list)list)#
        num list#num list#num list)list`) THEN
  MP_TAC(SPECL [`n:num`; `K:num->num`; `x:num`; `y:num`;
    `l:(num#(num#(num#num)list#(num list)list)#
        num list#num list#num list)list`; `B:num->num`;
    `(B:num->num) (16 * K(x:num) + K(y:num))`; `c + 4 * 537`]
    ENTRIES_WP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PLACED_LE]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`D:num->num`; `r:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FRAME 204100 204132 345419 A D` ASSUME_TAC THENL
   [ASM_MESON_TAC[FRAME_TRANS]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP] THEN
  ASM_MESON_TAC[HIT_FRAME]);;

let SEARCH_54 = prove
 (`!A n K c.
     SET_UP A n K
     ==> WP (SUMP (\(B,r). FRAME 204100 204132 345419 A B /\ SLOTS_64 B /\
                           r < 32 /\ HIT A n K)
                  (\B. FRAME 204100 204132 345419 A B /\ SLOTS_64 B))
            (cw_search_54 c n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef search_defs "cw_search_54"] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [SET_UP]) THEN
  MP_TAC(ISPECL
   [`\(B:num->num,x). x <= 5 * n + 1 /\ FRAME 204100 204132 345419 A B /\
                      SLOTS_64 B`;
    `\(B:num->num,x). (5 * n + 1) - x`;
    `SUMP (\(B,r). FRAME 204100 204132 345419 A B /\ SLOTS_64 B /\
                           r < 32 /\ HIT A n K)
          (\B. FRAME 204100 204132 345419 A B /\ SLOTS_64 B)`;
    `cw_search_54_body c n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             ASM_REWRITE_TAC[FRAME_REFL; LE_0]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `x:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef search_defs "cw_search_54_body"] THEN
  SUBGOAL_THEN `SET_UP B n K` ASSUME_TAC THENL
   [ASM_MESON_TAC[SET_UP_FRAME]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o el 5 o CONJUNCTS o GEN_REWRITE_RULE I [SET_UP] o
    check (fun th -> concl th = `SET_UP B n K`)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `WADD (WADD n (WMUL n 4)) 1 = 5 * n + 1` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `x < 5 * n + 1` THENL
   [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP]] THEN
  SUBGOAL_THEN `x <= 5 * n /\ x + 1 <= 5 * n + 1 /\
                (5 * n + 1) - (x + 1) < (5 * n + 1) - x`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x < 5 * n + 1` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `WADD x 1 = x + 1 /\ WADD x 204200 = 204200 + x /\ 204200 + x < 345536`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN UNDISCH_TAC `x <= 5 * n` THEN
    UNDISCH_TAC `n <= 12` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN ASM_CASES_TAC `(K:num->num) x = 0` THENL
   [ASM_REWRITE_TAC[WP; SUMP]; ASM_REWRITE_TAC[WP_OBIND]] THEN
  MP_TAC(SPECL [`B:num->num`; `n:num`; `K:num->num`; `x:num`; `c:num`]
    SEARCH_47) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[SUMP; SUMCASE; FORALL_PAIR_THM; WP] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[HIT_FRAME; FRAME_TRANS]);;

let SEARCH_WP = prove
 (`!A n K c x30.
     SET_UP A n K
     ==> WP (\(B,r). FRAME 204100 204132 345433 A B /\ SLOTS_64 B /\
                     r < 32 /\ (~(r = 0) ==> HIT A n K))
            (cw_search A x30 c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef search_defs "cw_search"] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `A1 = UPD A 345433 x30` THEN
  SUBGOAL_THEN `(A1:num->num) 345433 = x30` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `FRAME 204100 204132 345433 A A1` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[FRAME; UPD] THEN REPEAT STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `SLOTS_64 A1` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[SLOTS_64; UPD] THEN
    REPEAT STRIP_TAC THEN COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[SET_UP; SLOTS_64]; ALL_TAC] THEN
  SUBGOAL_THEN `SET_UP A1 n K` ASSUME_TAC THENL
   [ASM_MESON_TAC[SET_UP_FRAME]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 204500 = n` SUBST1_TAC THENL
   [ASM_MESON_TAC[SET_UP]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A1:num->num`; `n:num`; `K:num->num`; `c:num`]
    SEARCH_54) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  SUBGOAL_THEN
   `!B. FRAME 204100 204132 345419 A1 B
        ==> FRAME 204100 204132 345433 A B /\ B 345433 = x30`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRAME_TRANS THEN EXISTS_TAC `A1:num->num` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FRAME_MONO THEN
      MAP_EVERY EXISTS_TAC [`204100`; `204132`; `345419`] THEN
      ASM_REWRITE_TAC[ARITH];
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) 345433` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN
      ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `HIT A1 n K ==> HIT A n K` ASSUME_TAC THENL
   [ASM_MESON_TAC[HIT_FRAME]; ALL_TAC] THEN
  MATCH_MP_TAC sum_INDUCT THEN
  REWRITE_TAC[SUMP; SUMCASE; FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> FIRST_X_ASSUM(fun h ->
    STRIP_ASSUME_TAC(MATCH_MP (check (is_forall o concl) th) h))) THEN
  ASM_REWRITE_TAC[WP; ARITH] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

type_invention_error := false;;
