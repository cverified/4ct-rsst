(* ========================================================================= *)
(* The program for (4.4): degrees, leaf, and bound, that splits by itself.   *)
(* ========================================================================= *)

needs "rsst_flows.ml";;

type_invention_error := true;;

(* degrees                                                                   *)

let TOPBIT = define
 `(TOPBIT s 0 = 0) /\
  (TOPBIT s (SUC k) = if WSHR s k = 0 then TOPBIT s k else SUC k)`;;

let KOF = new_definition
 `KOF top s = if top = 0 /\ ~(TOPBIT s 8 = 0) /\ ~(WAND s (WSUB s 1) = 0)
              then 0 else TOPBIT s 8`;;

let TOPBIT_LE = prove
 (`!s k. TOPBIT s k <= k`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[TOPBIT; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let KOF_LE = prove
 (`!top s. KOF top s <= 8`,
  REPEAT GEN_TAC THEN REWRITE_TAC[KOF] THEN COND_CASES_TAC THEN
  REWRITE_TAC[TOPBIT_LE; LE_0]);;

let DEGREES_11 = prove
 (`!s k. k <= 8 ==> WP (\r. r = TOPBIT s k) (cw_degrees_11 s k)`,
  GEN_TAC THEN REWRITE_TAC[sdef degrees_defs "cw_degrees_11"] THEN
  INDUCT_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ITER_NEXT THEN
  REWRITE_TAC[sdef degrees_defs "cw_degrees_11_body"; NOT_SUC; TOPBIT] THENL
   [REWRITE_TAC[WP; SUMP]; ALL_TAC] THEN
  SUBGOAL_THEN `WSUB (SUC k) 1 = k` SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `SUC k - 1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC WSUB_SMALL THEN UNDISCH_TAC `SUC k <= 8`; ALL_TAC] THEN
    ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `WSHR s k = 0` THEN ASM_REWRITE_TAC[WP; SUMP] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `SUC k <= 8` THEN ARITH_TAC);;

let DEGREES_WP = prove
 (`!A e top n.
     A 204500 = n /\ 5 <= n /\ n <= 12 /\ 204261 <= e /\ e + 61 < 330000
     ==> WP (\(B,r). (!i. ~(204200 <= i /\ i < 204201 + 5 * n)
                          ==> B i = A i) /\
                     !p. p <= 5 * n ==> B (204200 + p) = KOF top (A (e + p)))
            (cw_degrees A e top)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[sdef degrees_defs "cw_degrees"; WP_OBIND] THEN
  REWRITE_TAC[sdef degrees_defs "cw_degrees_33"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,e',p). e' = e /\ p <= 5 * n + 1 /\
       (!i. ~(204200 <= i /\ i < 204201 + 5 * n) ==> B i = A i) /\
       !q. q < p ==> B (204200 + q) = KOF top (A (e + q))`;
    `\(B:num->num,e':num,p). (5 * n + 1) - p`;
    `\B. WP (\(B,r). (!i. ~(204200 <= i /\ i < 204201 + 5 * n)
                          ==> B i = A i) /\
                     !p. p <= 5 * n ==> B (204200 + p) = KOF top (A (e + p)))
            (SOME (B:num->num,0))`;
    `cw_degrees_33_body top n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `A:num->num,e:num,0`) THEN
    REWRITE_TAC[LE_0; CONJUNCT1 LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `e':num`; `p:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[sdef degrees_defs "cw_degrees_33_body"] THEN
  SUBGOAL_THEN `WADD (WADD n (WMUL n 4)) 1 = 5 * n + 1` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `p < 5 * n + 1` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `WADD e p = e + p /\ e + p < 345536 /\ WADD p 204200 = 204200 + p /\
    204200 + p < 345536 /\ WADD p 1 = p + 1`
  ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[WP_OBIND]] THEN
  SUBGOAL_THEN `(B:num->num) (e + p) = A (e + p)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`(A:num->num) (e + p)`; `8`] DEGREES_11) THEN
  REWRITE_TAC[LE_REFL] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `cw_degrees_18 B e top k (A (e + p)) p =
    SOME (INL (UPD B (204200 + p) (KOF top (A (e + p))),e,p + 1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[sdef degrees_defs "cw_degrees_18"; KOF] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `top = 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WP; SUMP] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `p < 5 * n + 1` THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[UPD] THEN COND_CASES_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    UNDISCH_TAC `p < 5 * n + 1` THEN ARITH_TAC]);;

(* a set with one element *)

let BITS_SELF = prove
 (`!n a. a < 2 EXP n ==> ARM_BITS (/\) n a a = a`,
  INDUCT_TAC THEN REWRITE_TAC[EXP; arm_def "ARM_BITS"] THENL
   [ARITH_TAC; REPEAT STRIP_TAC] THEN
  SUBGOAL_THEN `ARM_BITS (/\) n (a DIV 2) (a DIV 2) = a DIV 2`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `a:num` ODD_MOD) THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`a:num`; `2`] MOD_LT_EQ) THEN REWRITE_TAC[ARITH_EQ] THEN
  ARITH_TAC);;

let LONE_BITS = prove
 (`!n s c. s < 2 EXP n /\ ARM_BITS (/\) n s (s - 1) = 0 /\ BITAT s c
           ==> s = 2 EXP c`,
  INDUCT_TAC THENL
   [REWRITE_TAC[EXP; ARITH_RULE `s < 1 <=> s = 0`] THEN
    MESON_TAC[BITAT_0]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[arm_def "ARM_BITS"] THEN
  DISJ_CASES_THEN MP_TAC (SPEC `s:num` EVEN_OR_ODD) THEN
  REWRITE_TAC[EVEN_EXISTS; ODD_EXISTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` SUBST1_TAC) THENL
   [ASM_CASES_TAC `a = 0` THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES] THEN MESON_TAC[BITAT_0]; ALL_TAC] THEN
    SUBGOAL_THEN `(2 * a) DIV 2 = a /\ (2 * a - 1) DIV 2 = a - 1 /\
                  ~ODD(2 * a)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ODD_MULT; ARITH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; MULT_EQ_0; ARITH_EQ; EXP] THEN
    STRUCT_CASES_TAC(SPEC `c:num` num_CASES) THENL
     [REWRITE_TAC[BITAT; EXP; DIV_1; ODD_MULT; ARITH]; ALL_TAC] THEN
    REWRITE_TAC[BITAT; EXP; GSYM DIV_DIV] THEN
    SUBGOAL_THEN `(2 * a) DIV 2 = a` SUBST1_TAC THENL
     [ARITH_TAC; REWRITE_TAC[GSYM BITAT]] THEN
    STRIP_TAC THEN AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `SUC(2 * a) DIV 2 = a /\ (SUC(2 * a) - 1) DIV 2 = a /\
                  ~ODD(SUC(2 * a) - 1)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ARITH_RULE `SUC(2 * a) - 1 = 2 * a`; ODD_MULT; ARITH] THEN
      ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ADD_CLAUSES; MULT_EQ_0; ARITH_EQ] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `a = 0` SUBST_ALL_TAC THENL
     [MP_TAC(SPECL [`n:num`; `a:num`] BITS_SELF) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `SUC(2 * a) < 2 EXP SUC n` THEN REWRITE_TAC[EXP] THEN
        ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
    UNDISCH_TAC `BITAT (SUC(2 * 0)) c` THEN
    REWRITE_TAC[MULT_CLAUSES; BITAT] THEN
    STRUCT_CASES_TAC(SPEC `c:num` num_CASES) THENL
     [REWRITE_TAC[EXP; ONE]; ALL_TAC] THEN
    REWRITE_TAC[EXP; GSYM DIV_DIV; ARITH_RULE `SUC 0 DIV 2 = 0`; DIV_0;
                ARITH_ODD]]);;

(* the exact degrees are known *)

let KOF_CLASS = prove
 (`!s c. s < 18446744073709551616 /\ c < 8 /\ BITAT s c /\ ~(KOF 0 s = 0)
         ==> KOF 0 s = c + 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[KOF] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `s = 2 EXP c` SUBST1_TAC THENL
   [MATCH_MP_TAC(SPEC `64` LONE_BITS) THEN
    SUBGOAL_THEN `~(s = 0)` ASSUME_TAC THENL
     [ASM_MESON_TAC[BITAT_0]; ALL_TAC] THEN
    SUBGOAL_THEN `WSUB s 1 = s - 1` (SUBST_ALL_TAC) THENL
     [MATCH_MP_TAC WSUB_SMALL THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM WAND] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `c < 8` THEN SPEC_TAC(`c:num`,`c:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  REWRITE_TAC[num_CONV `8`; num_CONV `7`; num_CONV `6`; num_CONV `5`;
              num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`;
              TOPBIT; WSHR] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let FITTED_KNOWN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n S.
     WHEEL_AT G w v n /\ FITTED G w v n S
     ==> KNOWN G w v n (\p. if p <= 5 * n then KOF 0 (S p) else 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[KNOWN] THEN X_GEN_TAC `p:num` THEN
  SIMP_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:num` o GEN_REWRITE_RULE I [FITTED]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `p:num`] PV_VERT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(S:num->num) p`; `CLASS (DEG G (PV G (w:A) v n p)) - 1`]
    KOF_CLASS) THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
(* what does not change while the program runs for one hub degree            *)

let STANDING = new_definition
 `STANDING (A:num->num) n rs1 rs2 <=>
    A 204500 = n /\ 5 <= n /\ n <= 12 /\
    A 204501 = (if n = 12 then 2 else 0) /\
    A 204502 = (if n = 12 then 11 else n) /\
    INDEXED A /\ RULED A rs1 rs2 /\ SLOTS_64 A /\
    (!t. t < 64 ==> A (204200 + t) <= 8)`;;

let STANDING_SAME = prove
 (`!A B n rs1 rs2.
     STANDING A n rs1 rs2 /\
     (!i. i < 200000 \/ 204500 <= i /\ i <= 204502 ==> B i = A i) /\
     SLOTS_64 B /\ (!t. t < 64 ==> B (204200 + t) <= 8)
     ==> STANDING B n rs1 rs2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[STANDING] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 200000 ==> (B:num->num) i = A i` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) 204500 = A 204500 /\ B 204501 = A 204501 /\
                B 204502 = A 204502`
   (fun th -> ASM_REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term is_disj) (concl th))) THEN ARITH_TAC;
    ASM_MESON_TAC[INDEXED_SAME; RULED_SAME]]);;

let STANDING_FRAME = prove
 (`!A B n rs1 rs2 lo hi t.
     STANDING A n rs1 rs2 /\ FRAME lo hi t A B /\ 204264 <= lo /\
     hi <= 204500 ==> STANDING B n rs1 rs2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC STANDING_SAME THEN
  EXISTS_TAC `A:num->num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!i. i < 204264 ==> (B:num->num) i = A i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term is_disj) (concl th))) THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o el 7 o CONJUNCTS o
      GEN_REWRITE_RULE I [STANDING]) THEN
    REWRITE_TAC[SLOTS_64] THEN
    ASM_SIMP_TAC[ARITH_RULE `s < 32 ==> 204100 + s < 204264`];
    FIRST_X_ASSUM(MP_TAC o el 8 o CONJUNCTS o
      GEN_REWRITE_RULE I [STANDING]) THEN
    ASM_SIMP_TAC[ARITH_RULE `s < 64 ==> 204200 + s < 204264`]]);;

let FITTED_SAME = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n S S'.
     FITTED G w v n S /\ (!p. p <= 5 * n ==> S' p = S p)
     ==> FITTED G w v n S'`,
  REWRITE_TAC[FITTED] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* degrees, skeleton and search; h is the rest of the computation            *)

let LEAF_SEARCH = prove
 (`!A n rs1 rs2 e top x y c K h (q:V->bool).
     STANDING A n rs1 rs2 /\ 210000 <= e /\ e + 64 < 330000 /\
     K = (\p. if p <= 5 * n then KOF top (A (e + p)) else 0) /\
     (!B r. FRAME 200000 204300 345433 A B /\ STANDING B n rs1 rs2 /\
            r < 32 /\ (~(r = 0) ==> ?D. TABLE_FOR D n K /\ HIT D n K)
            ==> WP q (h (B,r)))
     ==> WP q (OBIND (cw_degrees A e top) (\(A,x0').
               OBIND (cw_skeleton A x) (\(A,x0').
               OBIND (cw_search A y c) h)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [STANDING]) THEN
  SUBGOAL_THEN `!p. (K:num->num) p <= 8` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[KOF_LE; LE_0]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `e:num`; `top:num`; `n:num`] DEGREES_WP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `D1:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. p <= 5 * n ==> (D1:num->num) (204200 + p) = K p`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term ((=) `KOF`)) (concl th) && is_forall(concl th))) THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `K:num->num`)) THEN
  SUBGOAL_THEN
   `!i. i < 204200 \/ 204261 <= i ==> (D1:num->num) i = A i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `n <= 12` THEN POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. t < 64 ==> (D1:num->num) (204200 + t) <= 8`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `t <= 5 * n` THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(D1:num->num) (204200 + t) = A (204200 + t)`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && is_neg(lhand(snd(dest_forall(concl th)))))) THEN
    UNDISCH_TAC `~(t <= 5 * n)` THEN
    ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term is_neg) (concl th) && is_forall(concl th) &&
    not (can (find_term ((=) `HIT`)) (concl th)))) THEN
  MP_TAC(SPECL [`D1:num->num`; `x:num`; `n:num`; `K:num->num`]
    SKELETON_WP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH; ARITH_RULE `i < n ==> i <= 5 * n`]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`D2:num->num`; `r2:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < 200000 \/ 204096 <= i /\ i < 204200 \/
        204261 <= i /\ ~(i = 345433) ==> (D2:num->num) i = A i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(D1:num->num) i` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
    TRY(POP_ASSUM MP_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!t. t < 64 ==> (D2:num->num) (204200 + t) = D1 (204200 + t)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    POP_ASSUM MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `SLOTS_64 D2` ASSUME_TAC THENL
   [UNDISCH_TAC `SLOTS_64 A` THEN REWRITE_TAC[SLOTS_64] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(D2:num->num) (204100 + s) = A (204100 + s)`
     (fun th -> ASM_SIMP_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < 200000 ==> (D2:num->num) i = A i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `204261`)) (concl th) &&
      can (find_term ((=) `D2:num->num`)) (concl th))) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SET_UP D2 n K` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SET_UP] THEN
    SUBGOAL_THEN `!p. p <= 5 * n ==> (D2:num->num) (204200 + p) = K p`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[ARITH_RULE `n <= 12 /\ p <= 5 * n ==> p < 64`];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[ARITH]; MATCH_MP_TAC TABLE_TABLED THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[];
      MATCH_MP_TAC INDEXED_SAME THEN EXISTS_TAC `A:num->num` THEN
      CONJ_TAC THEN FIRST_X_ASSUM ACCEPT_TAC]; ALL_TAC] THEN
  MP_TAC(SPECL [`D2:num->num`; `n:num`; `K:num->num`; `c:num`; `y:num`]
    SEARCH_WP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[WP_OBIND] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`D3:num->num`; `r3:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `FRAME 200000 204300 345433 A D3` ASSUME_TAC THENL
   [MATCH_MP_TAC FRAME_TRANS THEN EXISTS_TAC `D2:num->num` THEN CONJ_TAC THENL
     [REWRITE_TAC[FRAME] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `204261`)) (concl th) &&
        can (find_term ((=) `D2:num->num`)) (concl th))) THEN
      POP_ASSUM MP_TAC THEN ARITH_TAC;
      MATCH_MP_TAC FRAME_MONO THEN
      MAP_EVERY EXISTS_TAC [`204100`; `204132`; `345433`] THEN
      ASM_REWRITE_TAC[ARITH]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC STANDING_SAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME] o
        check (fun th -> concl th = `FRAME 200000 204300 345433 A D3`)) THEN
      POP_ASSUM MP_TAC THEN ARITH_TAC;
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `(D3:num->num) (204200 + t) = D1 (204200 + t)`
       (fun th -> ASM_SIMP_TAC[th]) THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(D2:num->num) (204200 + t)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME] o
        check (fun th -> concl th = `FRAME 204100 204132 345433 D2 D3`)) THEN
      POP_ASSUM MP_TAC THEN ARITH_TAC];
    ASM_MESON_TAC[]]);;

(* a split after the second search: any value but 65536                      *)

let LEAF_51 = prove
 (`!A r e sp. SLOTS_64 A /\ (!t. t < 64 ==> A (204200 + t) <= 8) /\
              e + 64 < 330000 /\ r < 32 /\ NICE sp
              ==> WP NICE (cw_leaf_51 A r e (0,sp))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef leaf_defs "cw_leaf_51"] THEN
  MP_TAC(ISPECL
   [`\(i:num,sp). i <= r /\ NICE sp`; `\(i:num,sp:num). r - i:num`; `NICE`;
    `cw_leaf_51_body A r e`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_0]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `s:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef leaf_defs "cw_leaf_51_body"] THEN
  ASM_CASES_TAC `i < r:num` THENL
   [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP; ETA_AX]] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `(A:num->num) (204100 + i) < 64` ASSUME_TAC THENL
   [ASM_MESON_TAC[SLOTS_64; LT_TRANS]; ALL_TAC] THEN
  ABBREV_TAC `t = (A:num->num) (204100 + i)` THEN
  SUBGOAL_THEN
   `WADD i 204100 = 204100 + i /\ 204100 + i < 345536 /\ WADD i 1 = i + 1`
   (fun th -> ASM_REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `WADD e t = e + t /\ e + t < 345536 /\ WADD t 204200 = 204200 + t /\
    204200 + t < 345536 /\ WMUL t 256 = t * 256`
   (fun th -> ASM_REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i + 1 <= r /\ r - (i + 1) < r - i` ASSUME_TAC THENL
   [UNDISCH_TAC `i < r:num` THEN ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP] THEN REWRITE_TAC[NICE] THEN
  ABBREV_TAC `d = (A:num->num) (204200 + t)` THEN
  SUBGOAL_THEN `d <= 8` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x. BITAT x 16`) THEN
  SIMP_TAC[WOR; BITAT_BITS; ARITH] THEN
  SUBGOAL_THEN `~BITAT (t * 256) 16` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[BITAT] THEN
    SUBGOAL_THEN `(t * 256) DIV 2 EXP 16 = 0`
     (fun th -> REWRITE_TAC[th; ARITH]) THEN
    MATCH_MP_TAC DIV_LT THEN CONV_TAC NUM_REDUCE_CONV THEN
    UNDISCH_TAC `t < 64` THEN ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `d <= 8` THEN SPEC_TAC(`d:num`,`d:num`) THEN
  REWRITE_TAC[ARITH_RULE `d <= 8 <=> d < 9`] THEN
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[WSHL; WSUB; BITAT] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let LEAF_WP = prove
 (`!A n rs1 rs2 e x30 c.
     STANDING A n rs1 rs2 /\ 210000 <= e /\ e + 64 < 330000 /\
     NICE (A 204311)
     ==> WP (\(B,r). FRAME 200000 204300 345447 A B /\
                     STANDING B n rs1 rs2 /\
                     (r = 65536
                      ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                             WHEEL_AT G w v n /\
                             FITTED G w v n (\p. A (e + p)) ==> NEARBY G w))
            (cw_leaf A e x30 c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef leaf_defs "cw_leaf"] THEN
  ABBREV_TAC `A1 = UPD A 345447 x30` THEN
  SUBGOAL_THEN `!i. ~(i = 345447) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 345447 = x30` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `FRAME 204300 204300 345447 A A1` ASSUME_TAC THENL
   [REWRITE_TAC[FRAME] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
    TRY(POP_ASSUM MP_TAC) THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `STANDING A1 n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC STANDING_FRAME THEN
    MAP_EVERY EXISTS_TAC [`A:num->num`; `204300`; `204300`; `345447`] THEN
    ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!B. FRAME 200000 204300 345433 A1 B
        ==> FRAME 200000 204300 345447 A B /\ B 345447 = x30 /\
            B 204311 = A 204311` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC FRAME_TRANS THEN EXISTS_TAC `A1:num->num` THEN
      CONJ_TAC THEN MATCH_MP_TAC FRAME_MONO THENL
       [MAP_EVERY EXISTS_TAC [`204300`; `204300`; `345447`];
        MAP_EVERY EXISTS_TAC [`200000`; `204300`; `345433`]] THEN
      ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      MP_TAC(SPEC `345447` (GEN_REWRITE_RULE I [FRAME] th)) THEN
      MP_TAC(SPEC `204311` (GEN_REWRITE_RULE I [FRAME] th))) THEN
    ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC LEAF_SEARCH THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `rs1:(num list)list`; `rs2:(num list)list`;
    `\p. if p <= 5 * n then KOF 0 (A1 (e + p)) else 0`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `r:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `B:num->num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:num->num` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HIT_NEARBY THEN
    MAP_EVERY EXISTS_TAC [`v:A`; `n:num`;
      `\p. if p <= 5 * n then KOF 0 (A1 (e + p)) else 0`; `D:num->num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `\p. (A1:num->num) (e + p)`]
      FITTED_KNOWN) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FITTED_SAME THEN EXISTS_TAC `\p. (A:num->num) (e + p)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `n <= 12` MP_TAC THENL
     [ASM_MESON_TAC[STANDING]; ASM_ARITH_TAC]] THEN
  SUBGOAL_THEN
   `!D. FRAME 200000 204300 345433 B D
        ==> FRAME 200000 204300 345447 A D /\ D 345447 = x30 /\
            D 204311 = A 204311` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC FRAME_TRANS THEN EXISTS_TAC `B:num->num` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC LEAF_SEARCH THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `rs1:(num list)list`; `rs2:(num list)list`;
    `\p. if p <= 5 * n then KOF 1 (B (e + p)) else 0`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`D:num->num`; `m:num`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `D:num->num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`D:num->num`; `m:num`; `e:num`; `(D:num->num) 204311`]
    LEAF_51) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[STANDING]; DISCH_TAC] THEN
  MATCH_MP_TAC WP_MONO THEN EXISTS_TAC `NICE` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `s:num` THEN REWRITE_TAC[NICE] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[WP]);;
(* sums over a set of spokes                                                 *)

let PART_MONO = prove
 (`!s f g n. (!i. i < n /\ ~(WAND (WSHR s i) 1 = 0) ==> f i <= g i)
             ==> PART s f n <= PART s g n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[PART; LE_REFL] THEN DISCH_TAC THEN MATCH_MP_TAC LE_ADD2 THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[LT];
    COND_CASES_TAC THEN REWRITE_TAC[LE_REFL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LT]]);;

let PART_ADD = prove
 (`!s f g n. PART s (\i. f i + g i) n = PART s f n + PART s g n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[PART; ADD_CLAUSES] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let ONLY_5 = prove
 (`!i. i < 12 /\ ~(WAND (WSHR 32 i) 1 = 0) ==> i = 5`,
  REWRITE_TAC[IMP_CONJ] THEN CONV_TAC EXPAND_CASES_CONV THEN
  REWRITE_TAC[WAND; WSHR] THEN CONV_TAC ARM_EVAL_CONV);;

(* the charge from the spokes of the set, 1000 added, is at most u           *)

let CAPPED = new_definition
 `CAPPED (G:(A->bool)#(A->A->bool)#(A->A->A)) w v n s u <=>
    1000 + PART s (\i. FLOW G (SPOKE G w v i) w) n <=
    u + PART s (\i. FLOW G w (SPOKE G w v i)) n`;;

let ZERO_SET = prove
 (`!i. WAND (WSHR 0 i) 1 = 0`,
  REWRITE_TAC[WSHR; DIV_0] THEN ONCE_REWRITE_TAC[WAND_COMM] THEN
  REWRITE_TAC[WAND_0]);;

let FLOWS_CAPPED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n S rs1 rs2 s u r.
     WHEEL_AT G w v n /\ FITTED G w v n S /\
     (n = 12 ==> s = 32 \/ s = 0) /\
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS /\
     r + PART s (\i. HOWMANY 0 S n i rs2) n =
       1000 + PART s (\i. HOWMANY 0 S n i rs1) n +
              PART s (\i. HOWMANY 1 S n i rs1) n /\ r <= u
     ==> CAPPED G w v n s u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CAPPED] THEN
  SUBGOAL_THEN
   `!i. i < n /\ ~(WAND (WSHR s i) 1 = 0)
        ==> FLOW G (SPOKE G (w:A) v i) w <=
              HOWMANY 0 S n i rs1 + HOWMANY 1 S n i rs1 /\
            HOWMANY 0 S n i rs2 <= FLOW G w (SPOKE G w v i)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC FLOWS_MEAN THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
    ASM_MESON_TAC[ONLY_5; ZERO_SET]; ALL_TAC] THEN
  MP_TAC(SPECL [`s:num`; `\i. FLOW G (SPOKE G (w:A) v i) w`;
    `\i. HOWMANY 0 S n i rs1 + HOWMANY 1 S n i rs1`; `n:num`] PART_MONO) THEN
  MP_TAC(SPECL [`s:num`; `\i. HOWMANY 0 S n i rs2`;
    `\i. FLOW G w (SPOKE G (w:A) v i)`; `n:num`] PART_MONO) THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`s:num`; `\i. HOWMANY 0 S n i rs1`;
    `\i. HOWMANY 1 S n i rs1`; `n:num`] PART_ADD) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_ARITH_TAC);;

(* the stack of axles b + 64, ..., b + 64 K covers what fits S               *)

let COVERED = new_definition
 `COVERED (A:num->num) n b K S
     (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool) <=>
    !G w v. WHEEL_AT G w v n /\ FITTED G w v n S
            ==> OK G w v \/
                ?k. 1 <= k /\ k <= K /\
                    FITTED G w v n (\p. A (b + 64 * k + p))`;;

let COVERED_POP = prove
 (`!A n b K S (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool).
     COVERED A n b (K + 1) S OK /\
     (!G w v. WHEEL_AT G w v n /\
              FITTED G w v n (\p. A (b + 64 * (K + 1) + p)) ==> OK G w v)
     ==> COVERED A n b K S OK`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COVERED] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [wG; `w:A`; `v:A`] o
    check (can (find_term is_exists) o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `k = K + 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN DISJ1_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ2_TAC THEN EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let COVERED_SAME = prove
 (`!A B n b K S (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool).
     COVERED A n b K S OK /\ n <= 12 /\
     (!i. b + 64 <= i /\ i < b + 64 * K + 61 ==> B i = A i)
     ==> COVERED B n b K S OK`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COVERED] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [wG; `w:A`; `v:A`] o
    check (can (find_term is_exists) o concl)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FITTED_SAME THEN
  EXISTS_TAC `\p. (A:num->num) (b + 64 * k + p)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let COVERED_SPLIT = prove
 (`!A B n b K S (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool) p s e.
     COVERED A n b K S OK /\ n <= 12 /\ 1 <= K /\ s < 256 /\
     e = b + 64 * K /\ FRAME e (e + 125) 345419 A B /\ e < 320000 /\
     (!q. q < 61 ==> B (e + q) = (if q = p then WAND (WSUB 255 s) (A (e + q))
                                  else A (e + q)) /\
                     B (e + 64 + q) = (if q = p then WAND (A (e + q)) s
                                       else A (e + q)))
     ==> COVERED B n b (K + 1) S OK`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COVERED] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [wG; `w:A`; `v:A`] o
    check (can (find_term is_exists) o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ2_TAC THEN ASM_CASES_TAC `k:num = K` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `(!q. b + 64 * K + q = e + q) /\
                  (!q. b + 64 * (K + 1) + q = e + 64 + q)`
    STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `e = b + 64 * K` THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
      concl th = `e = b + 64 * K`)) THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      concl th = `FITTED G (w:A) v n (\p. A (b + 64 * K + p))`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`;
      `\p. (A:num->num) (e + p)`; `\p. (B:num->num) (e + p)`;
      `\p. (B:num->num) (e + 64 + p)`; `p:num`; `s:num`] HALVE_FITTED) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    STRIP_TAC THENL
     [EXISTS_TAC `K:num`; EXISTS_TAC `K + 1`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ARITH_TAC;
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FITTED_SAME THEN
    EXISTS_TAC `\p. (A:num->num) (b + 64 * k + p)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN
    DISJ1_TAC THEN ASM_ARITH_TAC]);;

(* bound changes the work space and what is above the axle b                 *)

let ABOVE = new_definition
 `ABOVE b (A:num->num) B <=>
    !i. i < 200000 \/ 204313 <= i /\ i < b + 64 \/ i = 345461 \/
        345480 < i ==> B i = A i`;;

let ABOVE_TRANS = prove
 (`!b A B C. ABOVE b A B /\ ABOVE b B C ==> ABOVE b A C`,
  REWRITE_TAC[ABOVE] THEN MESON_TAC[]);;

let ABOVE_REFL = prove
 (`!b A. ABOVE b A A`,REWRITE_TAC[ABOVE]);;

let FRAME_ABOVE = prove
 (`!b lo hi t A B.
     FRAME lo hi t A B /\ 200000 <= b /\ b + 64 <= 330000 /\ t <= 345460 /\
                   (200000 <= lo /\ hi <= 204313 \/ b + 64 <= lo)
                   ==> ABOVE b A B`,
  REWRITE_TAC[FRAME; ABOVE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* the end of a round: r is 0, 65536 or a split                              *)

let BOUND_74 = prove
 (`!A n rs1 rs2 b K S (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)
    r fuel u s e.
     STANDING A n rs1 rs2 /\ COVERED A n b (K + 1) S OK /\
     e = b + 64 * (K + 1) /\ 210000 <= b /\ e < 270001 /\
     (r = 65536
      ==> !G w v. WHEEL_AT G w v n /\ FITTED G w v n (\p. A (e + p))
                  ==> OK G w v)
     ==> WP (SUMP (\(B,fuel',u',s',e',b').
                     fuel' = fuel /\ u' = u /\ s' = s /\ b' = b /\
                     ABOVE b A B /\ STANDING B n rs1 rs2 /\
                     ?K'. e' = b + 64 * K' /\ COVERED B n b K' S OK)
             (SUMP (\B. ABOVE b A B /\ STANDING B n rs1 rs2)
             (SUMP (\B. ABOVE b A B /\ STANDING B n rs1 rs2) (\B. F))))
            (cw_bound_74 A r fuel u s e b)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef bound_defs "cw_bound_74"] THEN
  SUBGOAL_THEN `n <= 12` ASSUME_TAC THENL
   [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
  ASM_CASES_TAC `r = 0` THENL
   [ASM_REWRITE_TAC[WP; SUMP; ABOVE_REFL]; ASM_REWRITE_TAC[]] THEN
  ASM_CASES_TAC `r = 65536` THENL
   [ASM_REWRITE_TAC[WP; SUMP; ABOVE_REFL] THEN EXISTS_TAC `K:num` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(b + 64 * (K + 1)) - 64` THEN CONJ_TAC THENL
       [MATCH_MP_TAC WSUB_SMALL THEN ASM_ARITH_TAC; ARITH_TAC];
      MATCH_MP_TAC COVERED_POP THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[GSYM ADD_ASSOC]];
    ASM_REWRITE_TAC[WP_OBIND]] THEN
  MP_TAC(SPECL [`A:num->num`; `e:num`; `r DIV 256`; `WAND r 255`]
    HALVE_WP) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN
  REWRITE_TAC[WP; SUMP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FRAME_ABOVE THEN
    MAP_EVERY EXISTS_TAC [`b + 64 * (K + 1)`; `(b + 64 * (K + 1)) + 125`;
                          `345419`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC STANDING_SAME THEN EXISTS_TAC `A:num->num` THEN
    SUBGOAL_THEN `!i. i < 210000 ==> (B:num->num) i = A i` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [STANDING]) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      UNDISCH_TAC `SLOTS_64 A` THEN REWRITE_TAC[SLOTS_64] THEN
      ASM_SIMP_TAC[ARITH_RULE `s < 32 ==> 204100 + s < 210000`];
      ASM_SIMP_TAC[ARITH_RULE `s < 64 ==> 204200 + s < 210000`]];
    EXISTS_TAC `K + 2` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `b + 64 * (K + 2) = (b + 64 * (K + 1)) + 64`
      SUBST1_TAC THENL
       [ARITH_TAC; MATCH_MP_TAC WADD_SMALL THEN ASM_ARITH_TAC]; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `K + 2 = (K + 1) + 1`] THEN
    MATCH_MP_TAC COVERED_SPLIT THEN
    MAP_EVERY EXISTS_TAC [`A:num->num`; `r DIV 256`; `WAND r 255`;
                          `b + 64 * (K + 1)`] THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [ARITH_TAC; REWRITE_TAC[WAND_255; MOD_LT_EQ; ARITH_EQ];
      ASM_ARITH_TAC]]);;

let UPD_ABOVE = prove
 (`!b A B a v. ABOVE b A B /\ 345475 <= a /\ a <= 345480 /\ b < 330000
               ==> ABOVE b A (UPD B a v)`,
  REWRITE_TAC[ABOVE; UPD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let UPD_FRAME = prove
 (`!lo hi A B a v. FRAME lo hi 345480 A B /\ lo <= 330000 /\
                   330000 <= a /\ a <= 345480
                   ==> FRAME lo hi 345480 A (UPD B a v)`,
  REWRITE_TAC[FRAME; UPD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* one round, with the axle e = b + 64 (K + 1) on top                        *)

let BOUND_ROUND = prove
 (`!A n rs1 rs2 b K S fuel u s c.
     STANDING A n rs1 rs2 /\ (n = 12 ==> s = 32 \/ s = 0) /\
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS /\
     COVERED A n b (K + 1) S
       (\(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
          NEARBY G w \/ CAPPED G w v n s u) /\
     210000 <= b /\ b + 64 * (K + 1) < 270001 /\
     ~(fuel = 0) /\ fuel <= 1000000000
     ==> WP (SUMP (\(B,fuel',u',s',e',b').
                     fuel' = fuel - 1 /\ u' = u /\ s' = s /\ b' = b /\
                     ABOVE b A B /\ STANDING B n rs1 rs2 /\
                     ?K'. e' = b + 64 * K' /\
                          COVERED B n b K' S
       (\(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
          NEARBY G w \/ CAPPED G w v n s u))
             (SUMP (\B. ABOVE b A B /\ STANDING B n rs1 rs2)
             (SUMP (\B. ABOVE b A B /\ STANDING B n rs1 rs2) (\B. F))))
            (cw_bound_90_body c (A,fuel,u,s,b + 64 * (K + 1),b))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [STANDING]) THEN
  ABBREV_TAC `OK = \(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                     NEARBY G w \/ CAPPED G w v n s u` THEN
  ABBREV_TAC `e = b + 64 * (K + 1)` THEN
  SUBGOAL_THEN `~(e:num = b) /\ b + 64 <= e` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[sdef bound_defs "cw_bound_90_body"; WP_OBIND] THEN
  SUBGOAL_THEN `WSUB fuel 1 = fuel - 1` SUBST1_TAC THENL
   [MATCH_MP_TAC WSUB_SMALL THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `f1 = fuel - 1` THEN
  W(fun (_,g) ->
    let a = find_term (fun t -> can (term_match [] `UPD A 345480 x`) t) g in
    ABBREV_TAC(mk_eq(`A1:num->num`,a))) THEN
  SUBGOAL_THEN
   `A1 345475 = 65536 /\ A1 345476 = f1 /\ A1 345477 = u /\
    A1 345478 = s /\ A1 345479 = e /\ (A1:num->num) 345480 = b`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `FRAME 204300 204300 345480 A A1` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN
    REPEAT(MATCH_MP_TAC UPD_FRAME THEN REWRITE_TAC[ARITH]) THEN
    REWRITE_TAC[FRAME_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `ABOVE b A A1` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN
    REPEAT(MATCH_MP_TAC UPD_ABOVE THEN REWRITE_TAC[ARITH] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC]) THEN
    REWRITE_TAC[ABOVE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `A1:num->num`)) THEN
  SUBGOAL_THEN `STANDING A1 n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC STANDING_FRAME THEN
    MAP_EVERY EXISTS_TAC [`A:num->num`; `204300`; `204300`; `345480`] THEN
    ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  MP_TAC(SPECL [`A1:num->num`; `n:num`; `e:num`; `s:num`;
    `rs1:(num list)list`; `rs2:(num list)list`; `c + 4 * 662`]
    FLOWS_WP) THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [STANDING] o
      check (fun th -> concl th = `STANDING A1 n rs1 rs2`)) THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `r:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 345460 < i ==> (B:num->num) i = A1 i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME] o
      check (fun th -> concl th = `FRAME 204300 204313 345460 A1 B`)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN
  SUBGOAL_THEN `STANDING B n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC STANDING_FRAME THEN
    MAP_EVERY EXISTS_TAC [`A1:num->num`; `204300`; `204313`; `345460`] THEN
    ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN `ABOVE b A B` ASSUME_TAC THENL
   [MATCH_MP_TAC ABOVE_TRANS THEN EXISTS_TAC `A1:num->num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FRAME_ABOVE THEN
    MAP_EVERY EXISTS_TAC [`204300`; `204313`; `345460`] THEN
    ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. 204313 <= i /\ i < 330000 ==> (A1:num->num) i = A i) /\
    (!i. 204313 <= i /\ i < 330000 ==> (B:num->num) i = A i)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME] o
        check (fun th -> concl th = `FRAME 204300 204300 345480 A A1`)) THEN
      ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(A1:num->num) i` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME] o
          check (fun th -> concl th = `FRAME 204300 204313 345460 A1 B`)) THEN
        ASM_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p. p <= 5 * n ==> 204313 <= e + p /\ e + p < 330000`
  ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!D x. ABOVE b A D /\ STANDING D n rs1 rs2 /\
        (!i. 204313 <= i /\ i < 330000 ==> D i = A i) /\
        (x = 65536
         ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                WHEEL_AT G w v n /\ FITTED G w v n (\p. A (e + p))
                ==> OK G w v)
        ==> WP (SUMP (\(B,fuel',u',s',e',b').
                     fuel' = f1 /\ u' = u /\ s' = s /\ b' = b /\
                     ABOVE b A B /\ STANDING B n rs1 rs2 /\
                     ?K'. e' = b + 64 * K' /\
                          COVERED B n b K' S
         (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool))
             (SUMP (\B. ABOVE b A B /\ STANDING B n rs1 rs2)
             (SUMP (\B. ABOVE b A B /\ STANDING B n rs1 rs2) (\B. F))))
               (cw_bound_74 D x f1 u s e b)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`D:num->num`; `n:num`; `rs1:(num list)list`;
      `rs2:(num list)list`; `b:num`; `K:num`; `S:num->num`;
      `OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool`;
      `x:num`; `f1:num`; `u:num`; `s:num`; `e:num`] BOUND_74) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC COVERED_SAME THEN EXISTS_TAC `A:num->num` THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FITTED_SAME THEN
      EXISTS_TAC `\p. (D:num->num) (e + p)` THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC WP_MONO THEN
    FIRST_X_ASSUM(fun th ->
      if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
        CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
    REPEAT(MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC) THEN
    REWRITE_TAC[SUMP; FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC ABOVE_TRANS THEN EXISTS_TAC `D:num->num` THEN
    CONJ_TAC THEN FIRST_X_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "OK" THEN DISJ2_TAC THEN
    MATCH_MP_TAC FLOWS_CAPPED THEN
    MAP_EVERY EXISTS_TAC [`\p. (A1:num->num) (e + p)`;
      `rs1:(num list)list`; `rs2:(num list)list`; `r:num`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FITTED_SAME THEN
    EXISTS_TAC `\p. (A:num->num) (e + p)` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[NICE]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  W(fun (_,g) ->
    let a = find_term (fun t -> can (term_match [] `UPD A 345477 x`) t) g in
    ABBREV_TAC(mk_eq(`B1:num->num`,a))) THEN
  SUBGOAL_THEN
   `B1 345475 = f1 /\ B1 345476 = u /\ (B1:num->num) 345477 = s /\
    B1 204311 = B 204311`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B1" THEN REWRITE_TAC[UPD; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `FRAME 204300 204300 345480 B B1` ASSUME_TAC THENL
   [EXPAND_TAC "B1" THEN
    REPEAT(MATCH_MP_TAC UPD_FRAME THEN REWRITE_TAC[ARITH]) THEN
    REWRITE_TAC[FRAME_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `ABOVE b A B1` ASSUME_TAC THENL
   [EXPAND_TAC "B1" THEN
    REPEAT(MATCH_MP_TAC UPD_ABOVE THEN REWRITE_TAC[ARITH] THEN
      CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `B1:num->num`)) THEN
  SUBGOAL_THEN `STANDING B1 n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC STANDING_FRAME THEN
    MAP_EVERY EXISTS_TAC [`B:num->num`; `204300`; `204300`; `345480`] THEN
    ASM_REWRITE_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 204313 <= i /\ i < 330000 ==> (B1:num->num) i = A i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(B:num->num) i` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME] o
        check (fun th -> concl th = `FRAME 204300 204300 345480 B B1`)) THEN
      ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  MP_TAC(SPECL [`B1:num->num`; `n:num`; `rs1:(num list)list`;
    `rs2:(num list)list`; `e:num`; `c + 2748`; `c:num`] LEAF_WP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`D:num->num`; `x:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. 345447 < i ==> (D:num->num) i = B1 i) /\
    (!i. 204313 <= i /\ i < 330000 ==> D i = A i)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [ALL_TAC;
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B1:num->num) i` THEN
      CONJ_TAC THENL
       [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME] o
      check (fun th -> concl th = `FRAME 200000 204300 345447 B1 D`)) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC ABOVE_TRANS THEN EXISTS_TAC `B1:num->num` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FRAME_ABOVE THEN
    MAP_EVERY EXISTS_TAC [`200000`; `204300`; `345447`] THEN
    ASM_REWRITE_TAC[ARITH] THEN ASM_ARITH_TAC;
    DISCH_THEN(fun h -> FIRST_X_ASSUM(ASSUME_TAC o C MATCH_MP h)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    EXPAND_TAC "OK" THEN DISJ1_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `B1:num->num`)) (concl th)
      && can (find_term (fun t -> is_const t && fst(dest_const t) = "FITTED"))
         (concl th))) THEN
    EXISTS_TAC `v:A` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC FITTED_SAME THEN
    EXISTS_TAC `\p. (A:num->num) (e + p)` THEN ASM_SIMP_TAC[]]);;

(* the whole function *)

let BOUND_19 = prove
 (`!A b. 210000 <= b /\ b < 270001
         ==> WP (\B. FRAME (b + 64) (b + 125) 345419 A B /\
                     !p. p < 61 ==> B (b + 64 + p) = A (b + p))
                (cw_bound_19 (b + 64) b (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef bound_defs "cw_bound_19"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,p). p <= 61 /\ FRAME (b + 64) (b + 125) 345419 A B /\
        !q. q < p ==> B (b + 64 + q) = A (b + q)`;
    `\(B:num->num,p). 61 - p`;
    `\B. FRAME (b + 64) (b + 125) 345419 A B /\
         !p. p < 61 ==> B (b + 64 + p) = A (b + p)`;
    `cw_bound_19_body (b + 64) b`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             REWRITE_TAC[FRAME_REFL; LE_0; CONJUNCT1 LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `p:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef bound_defs "cw_bound_19_body"] THEN
  ASM_CASES_TAC `p < 61` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `WADD (b + 64) p = b + 64 + p /\ WADD b p = b + p /\ WADD p 1 = p + 1 /\
    b + p < 345536 /\ b + 64 + p < 345536`
   (fun th -> REWRITE_TAC[th; WP; SUMP]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [FRAME]) THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[FRAME; UPD] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    REPEAT STRIP_TAC THEN REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ASM_ARITH_TAC]);;

let BOUND_WP = prove
 (`!A n rs1 rs2 b s u x30 c.
     STANDING A n rs1 rs2 /\ (n = 12 ==> s = 32 \/ s = 0) /\
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS /\
     210000 <= b /\ b < 270001
     ==> WP (\(B,r). (!i. i < 200000 \/ 204313 <= i /\ i < b + 64 \/
                          345480 < i ==> B i = A i) /\
                     STANDING B n rs1 rs2 /\
                     (~(r = 0)
                      ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                             WHEEL_AT G w v n /\
                             FITTED G w v n (\p. A (b + p))
                             ==> NEARBY G w \/ CAPPED G w v n s u))
            (cw_bound A b s u x30 c)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[sdef bound_defs "cw_bound"; WP_OBIND] THEN
  SUBGOAL_THEN `WADD b 64 = b + 64` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `A1 = UPD A 345461 x30` THEN
  SUBGOAL_THEN `!i. ~(i = 345461) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 345461 = x30` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `A1:num->num`)) THEN
  MP_TAC(SPECL [`A1:num->num`; `b:num`] BOUND_19) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. i < b + 64 \/ 345419 < i ==> (B:num->num) i = A1 i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `STANDING B n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC STANDING_SAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!i. i < 210000 ==> (B:num->num) i = A i` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(A1:num->num) i` THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [STANDING] o
      check (fun th -> concl th = `STANDING A n rs1 rs2`)) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      UNDISCH_TAC `SLOTS_64 A` THEN REWRITE_TAC[SLOTS_64] THEN
      ASM_SIMP_TAC[ARITH_RULE `s < 32 ==> 204100 + s < 210000`];
      ASM_SIMP_TAC[ARITH_RULE `s < 64 ==> 204200 + s < 210000`]];
    ALL_TAC] THEN
  ABBREV_TAC `OK = \(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                     NEARBY G w \/ CAPPED G w v n s u` THEN
  SUBGOAL_THEN
   `COVERED B n b 1 (\p. A (b + p))
      (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[COVERED] THEN REPEAT STRIP_TAC THEN DISJ2_TAC THEN
    EXISTS_TAC `1` THEN REWRITE_TAC[LE_REFL; MULT_CLAUSES] THEN
    MATCH_MP_TAC FITTED_SAME THEN EXISTS_TAC `\p. (A:num->num) (b + p)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `n <= 12` ASSUME_TAC THENL
     [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) (b + p)` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[sdef bound_defs "cw_bound_90"] THEN
  MP_TAC(ISPECL
   [`\(D:num->num,f,u':num,s':num,e,b').
       f <= 1000000000 /\ u' = u /\ s' = s /\ b' = b /\ ABOVE b B D /\
       STANDING D n rs1 rs2 /\
       ?K. e = b + 64 * K /\
           COVERED D n b K (\p. A (b + p))
             (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)`;
    `\(D:num->num,f:num,u':num,s':num,e:num,b':num). f`;
    `SUMP (\D. ABOVE b B D /\ STANDING D n rs1 rs2)
     (SUMP (\D. ABOVE b B D /\ STANDING D n rs1 rs2)
     (\D. ABOVE b B D /\ STANDING D n rs1 rs2 /\
          COVERED D n b 0 (\p. A (b + p))
            (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)))`;
    `cw_bound_90_body c`] ITER_WP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`D:num->num`; `f:num`; `u':num`; `s':num`; `e:num`;
      `b':num`] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      mem (concl th) [`u':num = u`; `s':num = s`; `b':num = b`;
                      `e = b + 64 * K`]))) THEN
    ASM_CASES_TAC `K = 0` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      ASM_REWRITE_TAC[sdef bound_defs "cw_bound_90_body"; MULT_CLAUSES;
                      ADD_CLAUSES; WP; SUMP]; ALL_TAC] THEN
    ASM_CASES_TAC `f = 0` THENL
     [ASM_REWRITE_TAC[sdef bound_defs "cw_bound_90_body"; MULT_EQ_0;
        ARITH_EQ; ARITH_RULE `b + k = b <=> k = 0`; WP; SUMP]; ALL_TAC] THEN
    ASM_CASES_TAC `b + 64 * K < 270001` THENL
     [ALL_TAC;
      ASM_REWRITE_TAC[sdef bound_defs "cw_bound_90_body"; MULT_EQ_0;
        ARITH_EQ; ARITH_RULE `b + k = b <=> k = 0`; WP; SUMP]] THEN
    SUBGOAL_THEN `?J. K = J + 1` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [EXISTS_TAC `K - 1` THEN UNDISCH_TAC `~(K = 0)` THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`D:num->num`; `n:num`; `rs1:(num list)list`;
      `rs2:(num list)list`; `b:num`; `J:num`; `\p. (A:num->num) (b + p)`;
      `f:num`; `u:num`; `s:num`; `c:num`] BOUND_ROUND) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN MATCH_MP_TAC WP_MONO THEN
    FIRST_X_ASSUM(fun th ->
      if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
        CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
    REPEAT(MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC) THEN
    REWRITE_TAC[SUMP; FORALL_PAIR_THM] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    ((MATCH_MP_TAC ABOVE_TRANS THEN EXISTS_TAC `D:num->num` THEN
      CONJ_TAC THEN FIRST_X_ASSUM ACCEPT_TAC) ORELSE
     (UNDISCH_TAC `f <= 1000000000` THEN UNDISCH_TAC `~(f = 0)` THEN
      ARITH_TAC)); ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC
    `B:num->num,1000000000,u:num,s:num,b + 64,b:num`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LE_REFL; ABOVE_REFL] THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[MULT_CLAUSES]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC WP_MONO THEN
  FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  SUBGOAL_THEN
   `!D. ABOVE b B D
        ==> D 345461 = x30 /\
            !i. i < 200000 \/ 204313 <= i /\ i < b + 64 \/ 345480 < i
                ==> D i = A i` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ABOVE] THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) 345461` THEN
      ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(B:num->num) i` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) i` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC) THEN
  REWRITE_TAC[SUMP; SUMCASE] THEN X_GEN_TAC `D:num->num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `D:num->num`) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[WP; ARITH_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[FORALL_PAIR_THM] o
    GEN_REWRITE_RULE I [COVERED] o
    check (fun th -> can (find_term ((=) `0`)) (concl th) &&
                     fst(dest_const(fst(strip_comb(concl th)))) =
                       "COVERED")) THEN
  REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 0 /\ p <=> F`] THEN
  EXPAND_TAC "OK" THEN REWRITE_TAC[]);;

type_invention_error := false;;
