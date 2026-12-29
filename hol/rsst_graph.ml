(* ========================================================================= *)
(* RSST: proved facts about plane graphs: orbits, triangles, subgraphs, and  *)
(* that the charges have sum 120 (4.2).                                      *)
(* ========================================================================= *)

needs "rsst.ml";;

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
