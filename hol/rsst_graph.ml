(* ========================================================================= *)
(* RSST: proved facts about plane graphs: orbits, triangles, subgraphs, and  *)
(* that the charges have sum 120 (4.2).                                      *)
(* ========================================================================= *)

needs "rsst.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Orbits of an injective map on a finite set.                               *)
(* ------------------------------------------------------------------------- *)

let FPOW_ADD = prove
 (`!f:B->B m n x. FPOW f (m + n) x = FPOW f m (FPOW f n x)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES; FPOW]);;

let FPOW_IN = prove
 (`!f:B->B s x. (!y. y IN s ==> f y IN s) /\ x IN s ==> !k. FPOW f k x IN s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN ASM_SIMP_TAC[FPOW]);;

let FPOW_CANCEL = prove
 (`!f:B->B s. (!y. y IN s ==> f y IN s) /\
              (!y z. y IN s /\ z IN s /\ f y = f z ==> y = z)
     ==> !k y z. y IN s /\ z IN s /\ FPOW f k y = FPOW f k z ==> y = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[FPOW] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[FPOW_IN]);;

let ORBIT_PERIOD = prove
 (`!f:B->B s x. FINITE s /\ (!y. y IN s ==> f y IN s) /\
                (!y z. y IN s /\ z IN s /\ f y = f z ==> y = z) /\ x IN s
     ==> ?p. 0 < p /\ FPOW f p x = x /\
             {FPOW f k x | k | k IN (:num)} =
             IMAGE (\k. FPOW f k x) {k | k < p} /\
             CARD {FPOW f k x | k | k IN (:num)} = p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?p. 0 < p /\ FPOW (f:B->B) p x = x` MP_TAC THENL
   [SUBGOAL_THEN `~(!i j. FPOW (f:B->B) i x = FPOW f j x ==> i = j)` MP_TAC
    THENL
     [DISCH_TAC THEN
      MP_TAC(ISPEC `\k. FPOW (f:B->B) k x` INFINITE_IMAGE_INJ) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `(:num)`) THEN
      REWRITE_TAC[num_INFINITE; INFINITE] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `s:B->bool` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_MESON_TAC[FPOW_IN];
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      SUBGOAL_THEN
       `!i j. i < j /\ FPOW (f:B->B) i x = FPOW f j x
              ==> ?p. 0 < p /\ FPOW f p x = x` MP_TAC
      THENL
       [REPEAT STRIP_TAC THEN EXISTS_TAC `j - i` THEN
        ASM_SIMP_TAC[ARITH_RULE `i < j ==> 0 < j - i`] THEN
        MP_TAC(ISPECL [`f:B->B`; `s:B->bool`] FPOW_CANCEL) THEN
        ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
        EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[GSYM FPOW_ADD] THEN
        ASM_SIMP_TAC[ARITH_RULE `i < j ==> i + j - i = j`] THEN
        ASM_MESON_TAC[FPOW_IN];
        MESON_TAC[LT_CASES]]];
    GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `p:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!q. FPOW (f:B->B) (q * p) x = x` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; FPOW; FPOW_ADD];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; IN_UNIV] THEN
    X_GEN_TAC `y:B` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
      EXISTS_TAC `k MOD p` THEN ASM_SIMP_TAC[MOD_LT_EQ; LE_1] THEN
      MP_TAC(SPECL [`k:num`; `p:num`] DIVISION) THEN
      ASM_SIMP_TAC[LE_1] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC
        (LAND_CONV o RATOR_CONV o RAND_CONV) [CONJUNCT1 th]) THEN
      ONCE_REWRITE_TAC[ADD_SYM] THEN ASM_REWRITE_TAC[FPOW_ADD];
      MESON_TAC[]];
    DISCH_THEN SUBST1_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
    MATCH_MP_TAC CARD_IMAGE_INJ THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    SUBGOAL_THEN
     `!i j. i < j /\ j < p ==> ~(FPOW (f:B->B) i x = FPOW f j x)`
     (fun th -> MESON_TAC[th; LT_CASES]) THEN
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `!m. m < p ==> ~(0 < m /\ FPOW (f:B->B) m x = x)` THEN
    DISCH_THEN(MP_TAC o SPEC `j - i:num`) THEN
    ASM_SIMP_TAC[NOT_IMP; ARITH_RULE `i < j /\ j < p ==> j - i < p`;
                 ARITH_RULE `i < j ==> 0 < j - i`] THEN
    MP_TAC(ISPECL [`f:B->B`; `s:B->bool`] FPOW_CANCEL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[GSYM FPOW_ADD] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < j ==> i + j - i = j`] THEN
    ASM_MESON_TAC[FPOW_IN]]);;

let FPOW_SUC = prove
 (`!f:B->B k x. FPOW f (SUC k) x = FPOW f k (f x)`,
  GEN_TAC THEN INDUCT_TAC THEN ASM_MESON_TAC[FPOW]);;

let CYCLE_INJ = prove
 (`!f:B->B s. FINITE s /\ (!y. y IN s ==> f y IN s) /\
              (!y z. y IN s /\ z IN s ==> ?k. FPOW f k y = z)
     ==> !y z. y IN s /\ z IN s /\ f y = f z ==> y = z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:B->bool`; `f:B->B`] SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM th]) THEN
  X_GEN_TAC `y:B` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(f:B->B) y`; `y:B`]) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  EXISTS_TAC `FPOW (f:B->B) k y` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`f:B->B`; `s:B->bool`; `y:B`] FPOW_IN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ASM_REWRITE_TAC[GSYM(CONJUNCT2 FPOW); FPOW_SUC]]);;

(* ------------------------------------------------------------------------- *)
(* Rotations: the face map permutes the darts.                               *)
(* ------------------------------------------------------------------------- *)

let IN_DARTS = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) u v. (u,v) IN DARTS G <=> ADJ G u v`,
  REWRITE_TAC[DARTS; IN_ELIM_PAIR_THM]);;

let ROTATION_ADJ = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) u v.
     ROTATION G /\ ADJ G u v
     ==> ADJ G v u /\ ADJ G u (NEXT G u v) /\ ~(u = v) /\
         u IN VERT G /\ v IN VERT G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ROTATION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1 o CONJUNCT2) MP_TAC) THEN
  MESON_TAC[]);;

let ADJ_ROTATE = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) u v.
     ROTATION G /\ ADJ G u v ==> ADJ G v u`,
  MESON_TAC[ROTATION_ADJ]);;

let ROTATION_FINITE_ADJ = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) u.
     ROTATION G ==> FINITE {v | ADJ G u v}`,
  REWRITE_TAC[ROTATION] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `VERT (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]);;

let ROTATION_FINITE_DARTS = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). ROTATION G ==> FINITE (DARTS G)`,
  REWRITE_TAC[ROTATION] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `VERT (G:(A->bool)#(A->A->bool)#(A->A->A)) CROSS VERT G` THEN
  ASM_SIMP_TAC[FINITE_CROSS; SUBSET; FORALL_PAIR_THM; IN_DARTS; IN_CROSS]
  THEN ASM_MESON_TAC[]);;

let NEXT_INJ = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) u v w.
     ROTATION G /\ ADJ G u v /\ ADJ G u w /\ NEXT G u v = NEXT G u w
     ==> v = w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`NEXT G (u:A)`; `{v:A | ADJ G u v}`] CYCLE_INJ) THEN
  ASM_SIMP_TAC[ROTATION_FINITE_ADJ; IN_ELIM_THM] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ROTATION]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC] THEN
  ASM_REWRITE_TAC[]);;

let FACE_IN = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) d.
     ROTATION G /\ d IN DARTS G ==> FACE G d IN DARTS G`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FACE; IN_DARTS] THEN
  MESON_TAC[ROTATION_ADJ]);;

let FACE_INJ = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) d e.
     ROTATION G /\ d IN DARTS G /\ e IN DARTS G /\ FACE G d = FACE G e
     ==> d = e`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; FACE; IN_DARTS; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `u':A`; `v':A`] THEN
  ASM_CASES_TAC `v':A = v` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `v:A`]
    NEXT_INJ) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC ADJ_ROTATE THEN
  ASM_REWRITE_TAC[]);;

let REGION_PERIOD = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) d.
     ROTATION G /\ d IN DARTS G ==> FPOW (FACE G) (CARD (REGION G d)) d = d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REGION] THEN
  MP_TAC(ISPECL [`FACE (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `DARTS (G:(A->bool)#(A->A->bool)#(A->A->A))`; `d:A#A`] ORBIT_PERIOD) THEN
  ASM_SIMP_TAC[ROTATION_FINITE_DARTS; FACE_IN] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FACE_INJ]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TRI_OF_REGION = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) u v.
     ROTATION G /\ ADJ G u v /\ CARD (REGION G (u,v)) = 3
     ==> TRI G u v (NEXT G v u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `(u:A,v:A)`]
    REGION_PERIOD) THEN
  ASM_REWRITE_TAC[IN_DARTS] THEN
  REWRITE_TAC[num_CONV `3`; num_CONV `2`; num_CONV `1`; FPOW; FACE] THEN
  REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `u:A`; `v:A`]
    ROTATION_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `v:A`; `u:A`]
    ROTATION_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `v:A`;
    `NEXT G (v:A) u`] ROTATION_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `NEXT G (v:A) u`;
    `v:A`] ROTATION_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[TRI] THEN RULE_ASSUM_TAC(REWRITE_RULE[]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `v:A`)) THEN
  ASM_REWRITE_TAC[]);;

let TRIANGULATION_TRI = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) u v.
     TRIANGULATION G /\ ADJ G u v ==> TRI G u v (NEXT G v u)`,
  REWRITE_TAC[TRIANGULATION; PLANE] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TRI_OF_REGION THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REGIONS; IN_ELIM_THM] THEN
  ASM_MESON_TAC[IN_DARTS]);;

(* ------------------------------------------------------------------------- *)
(* Counting: the degrees, and the darts of a triangulation.                  *)
(* ------------------------------------------------------------------------- *)

let DEG_SUM = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     ROTATION G ==> nsum (VERT G) (DEG G) = CARD (DARTS G)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CARD_EQ_NSUM; ROTATION_FINITE_DARTS] THEN
  SUBGOAL_THEN `DARTS (G:(A->bool)#(A->A->bool)#(A->A->A)) =
    {(u,v) | u IN VERT G /\ v IN {v | ADJ G u v}}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_DARTS; IN_ELIM_PAIR_THM;
                IN_ELIM_THM] THEN ASM_MESON_TAC[ROTATION_ADJ];
    MP_TAC(ISPECL [`VERT (G:(A->bool)#(A->A->bool)#(A->A->A))`;
      `\u:A. {v:A | ADJ G u v}`; `\u:A v:A. 1`] NSUM_NSUM_PRODUCT) THEN
    ASM_SIMP_TAC[ROTATION_FINITE_ADJ] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[ROTATION]; ALL_TAC] THEN
    REWRITE_TAC[LAMBDA_PAIR_THM] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NSUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[DEG] THEN
    ASM_SIMP_TAC[CARD_EQ_NSUM; ROTATION_FINITE_ADJ]]);;

let REGION_REFL = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) d. d IN REGION G d`,
  REWRITE_TAC[REGION; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[FPOW]);;

let REGION_SUBSET = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) d.
     ROTATION G /\ d IN DARTS G ==> REGION G d SUBSET DARTS G`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REGION; SUBSET; IN_ELIM_THM; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] FPOW_IN) THEN
  ASM_SIMP_TAC[FACE_IN]);;

let REGION_EQ = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A) d e.
     ROTATION G /\ d IN DARTS G /\ e IN REGION G d
     ==> REGION G e = REGION G d`,
  let lemma = prove
   (`!G:(A->bool)#(A->A->bool)#(A->A->A) d e.
       e IN REGION G d ==> REGION G e SUBSET REGION G d`,
    REPEAT GEN_TAC THEN REWRITE_TAC[REGION; SUBSET; IN_ELIM_THM; IN_UNIV] THEN
    MESON_TAC[FPOW_ADD]) in
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN
  ASM_SIMP_TAC[lemma] THEN MATCH_MP_TAC lemma THEN
  MP_TAC(ISPECL [`FACE (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `DARTS (G:(A->bool)#(A->A->bool)#(A->A->A))`; `d:A#A`] ORBIT_PERIOD) THEN
  ASM_SIMP_TAC[ROTATION_FINITE_DARTS; FACE_IN] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[FACE_INJ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (free_in `e:A#A` o concl)) THEN
  ASM_REWRITE_TAC[REGION; IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p - k:num` THEN ASM_REWRITE_TAC[GSYM FPOW_ADD] THEN
  ASM_SIMP_TAC[ARITH_RULE `k < p ==> p - k + k = p`]);;

let TRIANGULATION_DARTS = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     TRIANGULATION G ==> CARD (DARTS G) = 3 * CARD (REGIONS G)`,
  REWRITE_TAC[TRIANGULATION; PLANE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[REGIONS; SIMPLE_IMAGE] THEN
    ASM_SIMP_TAC[FINITE_IMAGE; ROTATION_FINITE_DARTS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `\r:A#A->bool. r`;
    `CARD (REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A)))`; `3`]
    HAS_SIZE_UNIONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[HAS_SIZE] THEN CONJ_TAC THENL
     [X_GEN_TAC `r:A#A->bool` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `DARTS (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
      ASM_SIMP_TAC[ROTATION_FINITE_DARTS] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [REGIONS]) THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[REGION_SUBSET];
      REWRITE_TAC[REGIONS; IN_ELIM_THM; DISJOINT; EXTENSION; IN_INTER;
                  NOT_IN_EMPTY] THEN
      REWRITE_TAC[GSYM EXTENSION] THEN ASM_MESON_TAC[REGION_EQ]];
    REWRITE_TAC[HAS_SIZE] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `UNIONS {r | r IN REGIONS G} =
      DARTS (G:(A->bool)#(A->A->bool)#(A->A->A))` SUBST1_TAC THENL
     [REWRITE_TAC[SET_RULE `{x:B | x IN s} = s`] THEN
      REWRITE_TAC[EXTENSION; IN_UNIONS; REGIONS; IN_ELIM_THM] THEN
      ASM_MESON_TAC[REGION_SUBSET; REGION_REFL; SUBSET];
      ARITH_TAC]]);;

let TRIANGULATION_ISOLATED = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). TRIANGULATION G ==> ISOLATED G = {}`,
  REWRITE_TAC[TRIANGULATION; PLANE; CONNECTED] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; ISOLATED; IN_ELIM_THM] THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [EXISTS_PAIR_THM] THEN
  REWRITE_TAC[IN_DARTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_TAC `y:A`)) THEN
  SUBGOAL_THEN `FINITE (COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[COMPONENTS; SIMPLE_IMAGE] THEN
    MATCH_MP_TAC FINITE_IMAGE THEN ASM_MESON_TAC[ROTATION]; ALL_TAC] THEN
  MP_TAC(HAS_SIZE_CONV
    `COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)) HAS_SIZE 1`) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:A->bool`) THEN
  SUBGOAL_THEN `!w:A. w IN VERT G ==> {v | RTC (ADJ G) w v} = c` MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `{v:A | RTC (ADJ G) w v} IN COMPONENTS G` MP_TAC THENL
     [REWRITE_TAC[COMPONENTS; IN_ELIM_THM] THEN EXISTS_TAC `w:A` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_SING]];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `u:A` th) THEN MP_TAC(SPEC `x:A` th)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `x:A IN {v | RTC (ADJ G) u v}` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(K ALL_TAC) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[IN_ELIM_THM; RTC_REFL];
    REWRITE_TAC[IN_ELIM_THM] THEN ONCE_REWRITE_TAC[RTC_CASES_R] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `ADJ G (x:A) y` THEN ASM_MESON_TAC[]]);;

let TRIANGULATION_EULER = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     TRIANGULATION G ==> CARD (DARTS G) + 12 = 6 * CARD (VERT G)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `G:(A->bool)#(A->A->bool)#(A->A->A)` TRIANGULATION_DARTS) THEN
  MP_TAC(ISPEC `G:(A->bool)#(A->A->bool)#(A->A->A)` TRIANGULATION_ISOLATED)
  THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TRIANGULATION]) THEN
  REWRITE_TAC[PLANE; CONNECTED] THEN STRIP_TAC THEN DISCH_TAC THEN
  UNDISCH_TAC `2 * (CARD (VERT G) + CARD (REGIONS G) + CARD (ISOLATED G)) =
    CARD (DARTS G) +
    4 * CARD (COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)))` THEN
  ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* What flows out of a vertex flows into another one, so the charges have    *)
(* the sum of the 10 (6 - d(v)), which is 120.                               *)
(* ------------------------------------------------------------------------- *)

let FLOW_CANCEL = prove
 (`!s (r:A->A->bool) (f:A->A->int).
     FINITE s /\ (!u v. r u v ==> r v u /\ u IN s /\ v IN s)
     ==> isum s (\w. isum {v | r w v} (\v. f v w - f w v)) = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `isum s (\w:A. isum s (\v:A. if r w v then f v w else &0)) -
              isum s (\w:A. isum s (\v:A. if r w v then f w v else &0))` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM ISUM_SUB] THEN MATCH_MP_TAC ISUM_EQ THEN
    X_GEN_TAC `w:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `{v:A | r (w:A) v} = {v | v IN s /\ r w v}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ISUM_RESTRICT_SET] THEN MATCH_MP_TAC ISUM_EQ THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[INT_SUB_REFL];
    REWRITE_TAC[INT_SUB_0] THEN
    MP_TAC(ISPECL [`\w v:A. if r w v then (f:A->A->int) v w else &0`;
                   `s:A->bool`; `s:A->bool`] ISUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ISUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC ISUM_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let RSST_4_2 = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     TRIANGULATION G ==> isum (VERT G) (CHARGE G) = &120`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULATION; PLANE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (VERT (G:(A->bool)#(A->A->bool)#(A->A->A)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM ETA_AX] THEN
  REWRITE_TAC[CHARGE] THEN ASM_SIMP_TAC[ISUM_ADD] THEN
  MP_TAC(ISPECL [`VERT (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `ADJ (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `\u v:A. &(FLOW G u v):int`] FLOW_CANCEL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[ISUM_LMUL; ISUM_SUB; ISUM_CONST] THEN
  MP_TAC(ISPEC `G:(A->bool)#(A->A->bool)#(A->A->A)` DEG_SUM) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `G:(A->bool)#(A->A->bool)#(A->A->A)` TRIANGULATION_EULER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[REAL_OF_NUM_ISUM; ETA_AX] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM INT_OF_NUM_EQ]) THEN
  REWRITE_TAC[GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC);;

type_invention_error := false;;
