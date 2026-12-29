(* ========================================================================= *)
(* RSST (4.1): the vertices within distance 2 of a vertex w, by their place  *)
(* around w: which of them are equal and which are adjacent.                 *)
(* ========================================================================= *)

needs "rsst_birkhoff.ml";;

type_invention_error := true;;

let wG = `G:(A->bool)#(A->A->bool)#(A->A->A)`;;

(* triangles, 4-circuits and 5-circuits, without the short circuits, so that *)
(* the mirror image has the same facts                                       *)

let TIGHT = new_definition
 `TIGHT (G:(A->bool)#(A->A->bool)#(A->A->A)) <=>
    TRIANGULAR G /\
    (!a b c. ADJ G a b /\ ADJ G b c /\ ADJ G c a
             ==> TRI G a b c \/ TRI G c b a) /\
    (!a b c d. ~(a = c) /\ ~(b = d) /\
               ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d a
               ==> ADJ G a c \/ ADJ G b d) /\
    (!a b c d e.
       ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d e /\ ADJ G e a /\
       ~ADJ G a c /\ ~ADJ G b d /\ ~ADJ G c e /\ ~ADJ G d a /\ ~ADJ G e b /\
       ~(a = c) /\ ~(b = d) /\ ~(c = e) /\ ~(d = a) /\ ~(e = b)
       ==> ?t. TRI G a b t /\ TRI G b c t /\ TRI G c d t /\ TRI G d e t /\
               TRI G e a t \/
               TRI G b a t /\ TRI G c b t /\ TRI G d c t /\ TRI G e d t /\
               TRI G a e t)`;;

let TIGHT_G = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     TRIANGULAR G /\ ~(?c. SHORT_CIRCUIT G c) ==> TIGHT G`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TIGHT] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NO_SHORT_3 THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NO_SHORT_4 THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [wG; `a:A`; `b:A`; `c:A`; `d:A`; `e:A`] NO_SHORT_5) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:A` THEN ASM_REWRITE_TAC[]]);;

let TIGHT_MIRROR = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). TIGHT G ==> TIGHT (MIRROR G)`,
  GEN_TAC THEN REWRITE_TAC[TIGHT] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIANGULAR_MIRROR) THEN
  ASM_REWRITE_TAC[MIRROR_PARTS] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[DISJ_SYM] THEN
    DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `b:A`; `c:A`; `d:A`; `e:A`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:A` MP_TAC) THEN
    REWRITE_TAC[TRI] THEN DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `t:A` THENL [DISJ2_TAC; DISJ1_TAC] THEN
    ASM_REWRITE_TAC[]]);;

let TIGHT_ROTATION = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). TIGHT G ==> ROTATION G`,
  REWRITE_TAC[TIGHT; TRIANGULAR] THEN MESON_TAC[]);;

let NEXT_TRI = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w a.
     TIGHT G /\ ADJ G w a ==> TRI G w (NEXT G w a) a /\ ADJ G w (NEXT G w a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  MP_TAC(ISPECL [wG; `a:A`; `w:A`; `NEXT G w (a:A)`] TRIANGULAR_TRI) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[TIGHT; ROTATION_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[TRI] THEN MESON_TAC[]);;

(* two neighbours of w that are adjacent *)

let RIM_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w a b.
     TIGHT G /\ ADJ G w a /\ ADJ G w b /\ ADJ G a b
     ==> b = NEXT G w a \/ a = NEXT G w b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  SUBGOAL_THEN `ADJ G (b:A) w` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`w:A`; `a:A`; `b:A`] o CONJUNCT1 o CONJUNCT2 o
    GEN_REWRITE_RULE I [TIGHT]) THEN
  ASM_REWRITE_TAC[TRI] THEN MESON_TAC[]);;

(* a vertex x that is not a neighbour of w and is adjacent to two of them *)

let FAR_TWO = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w a b x.
     TIGHT G /\ ADJ G w a /\ ADJ G w b /\ ~(a = b) /\
     ADJ G a x /\ ADJ G b x /\ ~(x = w) /\ ~ADJ G w x
     ==> b = NEXT G w a /\ x = NEXT G b a \/
         a = NEXT G w b /\ x = NEXT G a b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  SUBGOAL_THEN `ADJ G (b:A) w /\ ADJ G a w /\ ADJ G (x:A) a /\ ADJ G x b`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TIGHT]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MP_TAC
    (MP_TAC o CONJUNCT1))) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`w:A`; `a:A`; `x:A`; `b:A`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ADJ G (b:A) a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`w:A`; `a:A`; `b:A`] th) THEN
                       MP_TAC(SPECL [`x:A`; `a:A`; `b:A`] th)) THEN
  ASM_REWRITE_TAC[TRI] THEN ASM_MESON_TAC[]);;

(* adjacent x and y, x at a and y at b: a neighbour t of degree 5 between *)

let FAR_EDGE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w a b x y.
     TIGHT G /\ ADJ G w a /\ ADJ G w b /\ ~(a = b) /\
     ADJ G a x /\ ADJ G b y /\ ADJ G x y /\ ~ADJ G a y /\ ~ADJ G b x /\
     ~(x = w) /\ ~ADJ G w x /\ ~(y = w) /\ ~ADJ G w y
     ==> ?t. t = NEXT G w b /\ a = NEXT G w t /\ y = NEXT G t b /\
             x = NEXT G t y /\ a = NEXT G t x /\ w = NEXT G t a /\
             b = NEXT G t w \/
             t = NEXT G w a /\ b = NEXT G w t /\ x = NEXT G t a /\
             y = NEXT G t x /\ b = NEXT G t y /\ w = NEXT G t b /\
             a = NEXT G t w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  SUBGOAL_THEN `ADJ G (b:A) w /\ ADJ G a w /\ ADJ G (x:A) a /\ ADJ G y b /\
                ADJ G (y:A) x /\ ~ADJ G (y:A) a /\ ~ADJ G (x:A) b /\
                ~ADJ G (x:A) w /\ ~ADJ G (y:A) w`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = y) /\ ~(x:A = b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TIGHT]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (MP_TAC o SPECL [`a:A`; `x:A`; `y:A`; `b:A`])
      (MP_TAC o SPECL [`w:A`; `a:A`; `x:A`; `y:A`; `b:A`])))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~ADJ G (b:A) a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC th THEN ANTS_TAC THENL
    [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` MP_TAC) THEN REWRITE_TAC[TRI] THEN
  DISCH_TAC THEN EXISTS_TAC `t:A` THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC; DISJ2_TAC] THEN ASM_REWRITE_TAC[]);;

(* the neighbours of w from v on, and those of the spoke i + 1 from the      *)
(* spoke i on: 0 the spoke i, 1 the hat between the two, 2, ... the others   *)

let SPOKE = new_definition
 `SPOKE (G:(A->bool)#(A->A->bool)#(A->A->A)) w v i = FPOW (NEXT G w) i v`;;

let AROUND = new_definition
 `AROUND (G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j =
    FPOW (NEXT G (SPOKE G w v (i + 1))) j (SPOKE G w v i)`;;

let NEXT_PERIOD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
     ROTATION G /\ ADJ G w v
     ==> 0 < DEG G w /\ FPOW (NEXT G w) (DEG G w) v = v /\
         (!k. ADJ G w (FPOW (NEXT G w) k v)) /\
         (!x. ADJ G w x ==> ?k. k < DEG G w /\ x = FPOW (NEXT G w) k v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`NEXT G (w:A)`; `{x:A | ADJ G w x}`; `v:A`] ORBIT_PERIOD) THEN
  ASM_SIMP_TAC[ROTATION_FINITE_ADJ; IN_ELIM_THM] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ; NEXT_INJ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!k. ADJ G (w:A) (FPOW (NEXT G w) k v)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[ROTATION_ADJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `{x:A | ADJ G w x} = {FPOW (NEXT G w) k v | k | k IN (:num)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `x:A` THEN
    EQ_TAC THENL [ALL_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPECL [`w:A`; `v:A`; `x:A`] o CONJUNCT2 o CONJUNCT2 o
      GEN_REWRITE_RULE I [ROTATION]) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `DEG G (w:A) = p` ASSUME_TAC THENL
   [REWRITE_TAC[DEG] THEN FIRST_X_ASSUM SUBST1_TAC THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN IMAGE (\k. FPOW (NEXT G (w:A)) k v) {k | k < p}`
  MP_TAC THENL
   [FIRST_ASSUM(fun th -> FIRST_ASSUM(fun th' ->
      SUBST1_TAC(SYM(TRANS th th')))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]);;

let PERIOD_INJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j.
     ROTATION G /\ ADJ G w v /\ i < DEG G w /\ j < DEG G w /\
     FPOW (NEXT G w) i v = FPOW (NEXT G w) j v ==> i = j`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] NEXT_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{k | k < DEG G (w:A)}`; `{x:A | ADJ G w x}`;
    `\k. FPOW (NEXT G (w:A)) k v`] SURJECTIVE_IFF_INJECTIVE_GEN) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_NUMSEG_LT; ROTATION_FINITE_ADJ; CARD_NUMSEG_LT;
                 GSYM DEG; SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o fst o EQ_IMP_RULE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* the spokes *)

let SPOKE_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     TIGHT G /\ ADJ G w v
     ==> ADJ G w (SPOKE G w v i) /\ ADJ G (SPOKE G w v i) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] NEXT_PERIOD) THEN
  ASM_REWRITE_TAC[SPOKE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ADJ_ROTATE THEN ASM_REWRITE_TAC[]);;

let SPOKE_SUC = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     SPOKE G w v (i + 1) = NEXT G w (SPOKE G w v i)`,
  REWRITE_TAC[SPOKE; GSYM ADD1; FPOW]);;

let SPOKE_TRI = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     TIGHT G /\ ADJ G w v
     ==> TRI G w (SPOKE G w v (i + 1)) (SPOKE G w v i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SPOKE_SUC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) i`] NEXT_TRI) THEN
  ASM_SIMP_TAC[SPOKE_ADJ]);;

let FPOW_MOD = prove
 (`!(f:B->B) d x. 0 < d /\ FPOW f d x = x
                  ==> !i. FPOW f i x = FPOW f (i MOD d) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `!q. FPOW (f:B->B) (q * d) x = x` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[MULT_CLAUSES; FPOW; FPOW_ADD];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = i MOD d + (i DIV d) * d`
   (fun th -> GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THENL
   [ASM_MESON_TAC[DIVISION; ADD_SYM; LT_NZ]; ASM_REWRITE_TAC[FPOW_ADD]]);;

let SPOKE_EQ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j.
     TIGHT G /\ ADJ G w v
     ==> (SPOKE G w v i = SPOKE G w v j <=> i MOD DEG G w = j MOD DEG G w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] NEXT_PERIOD) THEN
  ASM_REWRITE_TAC[SPOKE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`NEXT G (w:A)`; `DEG G (w:A)`; `v:A`] FPOW_MOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    ONCE_REWRITE_TAC[SPEC `i:num` th; SPEC `j:num` th]) THEN
  EQ_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  DISCH_TAC THEN MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`] PERIOD_INJ) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[MOD_LT_EQ; ARITH_RULE `0 < n ==> ~(n = 0)`]);;

let SPOKE_ADJ_SPOKE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j.
     TIGHT G /\ ADJ G w v /\ ADJ G (SPOKE G w v i) (SPOKE G w v j)
     ==> SPOKE G w v j = SPOKE G w v (i + 1) \/
         SPOKE G w v i = SPOKE G w v (j + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SPOKE_SUC] THEN
  MATCH_MP_TAC RIM_ADJ THEN ASM_SIMP_TAC[SPOKE_ADJ]);;

(* the neighbours of the spoke i + 1 *)

let AROUND_ENDS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     TIGHT G /\ ADJ G w v
     ==> AROUND G w v i 0 = SPOKE G w v i /\
         (!j. AROUND G w v i (j + 1) =
              NEXT G (SPOKE G w v (i + 1)) (AROUND G w v i j)) /\
         (!j. ADJ G (SPOKE G w v (i + 1)) (AROUND G w v i j)) /\
         NEXT G (SPOKE G w v (i + 1)) w = SPOKE G w v i /\
         NEXT G (SPOKE G w v (i + 1)) (SPOKE G w v (i + 2)) = w /\
         NEXT G (SPOKE G w v (i + 1)) (AROUND G w v (i + 1) 1) =
           SPOKE G w v (i + 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] SPOKE_TRI) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i + 1`] SPOKE_TRI) THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC; ARITH] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[AROUND; FPOW];
    REWRITE_TAC[AROUND; GSYM ADD1; FPOW];
    REWRITE_TAC[AROUND] THEN
    MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`; `SPOKE G w (v:A) i`]
      NEXT_PERIOD) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[TRI]; SIMP_TAC[]];
    ASM_MESON_TAC[TRI];
    ASM_MESON_TAC[TRI];
    REWRITE_TAC[AROUND; ONE; FPOW] THEN REWRITE_TAC[GSYM ONE] THEN
    REWRITE_TAC[GSYM ADD_ASSOC; ARITH] THEN
    MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 2)`; `SPOKE G w (v:A) (i + 1)`]
      NEXT_TRI) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[TRI]; REWRITE_TAC[TRI] THEN
                    MESON_TAC[]]]);;

let AROUND_INJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j k.
     TIGHT G /\ ADJ G w v /\
     j < DEG G (SPOKE G w v (i + 1)) /\ k < DEG G (SPOKE G w v (i + 1)) /\
     AROUND G w v i j = AROUND G w v i k ==> j = k`,
  REWRITE_TAC[AROUND] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`; `SPOKE G w (v:A) i`]
    PERIOD_INJ) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_ENDS) THEN
  ASM_SIMP_TAC[TIGHT_ROTATION] THEN
  DISCH_THEN(MP_TAC o SPEC `0` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[AROUND; FPOW]);;

(* the assumption AROUND G w v i (j + 1) = NEXT ... for all j *)

let around_step th =
  let bod = snd(strip_forall(concl th)) in
  is_forall(concl th) && is_eq bod &&
  el 3 (snd(strip_comb(lhand bod))) = `i:num`;;

let AROUND_LAST = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i e.
     TIGHT G /\ ADJ G w v /\ DEG G (SPOKE G w v (i + 1)) = e + 3
     ==> AROUND G w v i (e + 3) = SPOKE G w v i /\
         AROUND G w v i (e + 2) = w /\
         AROUND G w v i (e + 1) = SPOKE G w v (i + 2) /\
         AROUND G w v i e = AROUND G w v (i + 1) 1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_ENDS) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i + 1`] AROUND_ENDS) THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC; ARITH] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ADJ G (SPOKE G w v (i + 1)) (SPOKE G w (v:A) i) /\
                ADJ G (SPOKE G w v (i + 1)) (w:A) /\
                ADJ G (SPOKE G w v (i + 1)) (SPOKE G w (v:A) (i + 2)) /\
                ADJ G (SPOKE G w v (i + 1)) (AROUND G w (v:A) (i + 1) 1)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      ASM_SIMP_TAC[SPOKE_ADJ];
      MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i + 1`] SPOKE_TRI) THEN
      ASM_REWRITE_TAC[TRI; GSYM ADD_ASSOC; ARITH] THEN STRIP_TAC THEN
      MATCH_MP_TAC ADJ_ROTATE THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 2)`; `SPOKE G w (v:A) (i + 1)`]
        NEXT_TRI) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
        is_forall(concl th) && free_in `SPOKE G w (v:A) (i + 2)` (concl th) &&
        is_eq(snd(dest_forall(concl th))))) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[TRI] THEN STRIP_TAC THEN
      MATCH_MP_TAC ADJ_ROTATE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) /\ (a /\ b ==> c) /\ (c ==> d)
                     ==> a /\ b /\ c /\ d`) THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`; `SPOKE G w (v:A) i`]
      NEXT_PERIOD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[AROUND];
    DISCH_TAC;
    STRIP_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`] NEXT_INJ) THEN
  ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `e + 2` o check around_step);
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM(SPEC `e:num` th)] THEN
      MP_TAC(SPEC `e + 1` (check around_step th)));
    FIRST_X_ASSUM(MP_TAC o SPEC `e:num` o check around_step)] THEN
  REWRITE_TAC[GSYM ADD_ASSOC; ARITH] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

let AROUND_FAR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j.
     TIGHT G /\ ADJ G w v /\ 1 <= j /\ j + 3 <= DEG G (SPOKE G w v (i + 1))
     ==> ~(AROUND G w v i j = w) /\ ~ADJ G w (AROUND G w v i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  SUBGOAL_THEN `?e. DEG G (SPOKE G w (v:A) (i + 1)) = e + 3`
   (X_CHOOSE_TAC `e:num`) THENL
   [EXISTS_TAC `DEG G (SPOKE G w (v:A) (i + 1)) - 3` THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`; `e:num`] AROUND_LAST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_ENDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. k < e + 3 /\ AROUND G w (v:A) i j = AROUND G w v i k
                    ==> j = k` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_INJ) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e + 2`) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) (i + 1)`;
                 `AROUND G w (v:A) i j`] RIM_ADJ) THEN
  ASM_SIMP_TAC[SPOKE_ADJ; NOT_IMP; DE_MORGAN_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM SPOKE_SUC; GSYM ADD_ASSOC; ARITH] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e + 1`) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[SPOKE_SUC] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) i`; `AROUND G w (v:A) i j`]
      NEXT_INJ) THEN
    ASM_SIMP_TAC[SPOKE_ADJ] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

let HAT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     AROUND G w v i 1 = NEXT G (SPOKE G w v (i + 1)) (SPOKE G w v i)`,
  REWRITE_TAC[AROUND; ONE; FPOW]);;

let FAN_TRI = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j.
     TIGHT G /\ ADJ G w v
     ==> TRI G (SPOKE G w v (i + 1)) (AROUND G w v i (j + 1))
               (AROUND G w v i j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_ENDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`; `AROUND G w (v:A) i j`]
    NEXT_TRI) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let FAN_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j k.
     TIGHT G /\ ADJ G w v /\ ADJ G (AROUND G w v i j) (AROUND G w v i k)
     ==> AROUND G w v i k = AROUND G w v i (j + 1) \/
         AROUND G w v i j = AROUND G w v i (k + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_ENDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`; `AROUND G w (v:A) i j`;
    `AROUND G w (v:A) i k`] RIM_ADJ) THEN
  ASM_REWRITE_TAC[]);;

let FAN_SPOKE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j.
     TIGHT G /\ ADJ G w v ==> ADJ G (SPOKE G w v (i + 1)) (AROUND G w v i j)`,
  SIMP_TAC[AROUND_ENDS]);;

(* the same vertex at two spokes: the hat between them *)

let FAR_EQ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j k l.
     TIGHT G /\ ADJ G w v /\
     ~(SPOKE G w v (i + 1) = SPOKE G w v (k + 1)) /\
     ~(AROUND G w v i j = w) /\ ~ADJ G w (AROUND G w v i j) /\
     AROUND G w v i j = AROUND G w v k l
     ==> SPOKE G w v (k + 1) = SPOKE G w v (i + 2) /\
         AROUND G w v i j = AROUND G w v (i + 1) 1 \/
         SPOKE G w v (i + 1) = SPOKE G w v (k + 2) /\
         AROUND G w v i j = AROUND G w v (k + 1) 1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) (i + 1)`;
    `SPOKE G w (v:A) (k + 1)`; `AROUND G w (v:A) i j`] FAR_TWO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[SPOKE_ADJ; FAN_SPOKE]; ALL_TAC] THEN
  REWRITE_TAC[HAT; ARITH_RULE `i + 2 = (i + 1) + 1`] THEN
  REWRITE_TAC[GEN `m:num` (SPECL [wG; `w:A`; `v:A`; `m + 1`] SPOKE_SUC)] THEN
  DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
   [DISJ1_TAC; DISJ2_TAC] THEN
  (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  POP_ASSUM MP_TAC THEN POP_ASSUM SUBST1_TAC THEN SIMP_TAC[]);;

(* an edge between far vertices of two spokes *)

let around_next n =
  FIRST_ASSUM(fun th ->
    if is_forall(concl th) then
      SUBST1_TAC(CONV_RULE(LAND_CONV(RAND_CONV NUM_ADD_CONV)) (SPEC n th))
    else NO_TAC) THEN
  POP_ASSUM(fun th -> SUBST1_TAC th THEN ASSUME_TAC th) THEN
  CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC;;

let FAR_MIDDLE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v k x y t a.
     TIGHT G /\ ADJ G w v /\
     t = NEXT G w (SPOKE G w v (k + 1)) /\ a = NEXT G w t /\
     y = NEXT G t (SPOKE G w v (k + 1)) /\ x = NEXT G t y /\
     a = NEXT G t x /\ w = NEXT G t a /\ SPOKE G w v (k + 1) = NEXT G t w
     ==> a = SPOKE G w v (k + 3) /\ DEG G (SPOKE G w v (k + 2)) <= 5 /\
         y = AROUND G w v (k + 1) 1 /\ x = AROUND G w v (k + 1) 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `t = SPOKE G w (v:A) (k + 2)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `k + 2 = (k + 1) + 1`] THEN
    ONCE_REWRITE_TAC[SPOKE_SUC] THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `a = SPOKE G w (v:A) (k + 3)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `k + 3 = (k + 2) + 1`] THEN
    ONCE_REWRITE_TAC[SPOKE_SUC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
      rand(concl th) = `SPOKE G w (v:A) (k + 2)`)) THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
    rand(concl th) = `SPOKE G w (v:A) (k + 2)`)) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `k + 1`] AROUND_ENDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ADD_ASSOC; ARITH] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
                       ASSUME_TAC(CONJUNCT1 th)) THEN
  SUBGOAL_THEN `AROUND G w v (k + 1) 1 = (y:A)` ASSUME_TAC THENL
   [around_next `0`; ALL_TAC] THEN
  SUBGOAL_THEN `AROUND G w v (k + 1) 2 = (x:A)` ASSUME_TAC THENL
   [around_next `1`; ALL_TAC] THEN
  SUBGOAL_THEN `AROUND G w v (k + 1) 3 = (a:A)` ASSUME_TAC THENL
   [around_next `2`; ALL_TAC] THEN
  SUBGOAL_THEN `AROUND G w v (k + 1) 4 = (w:A)` ASSUME_TAC THENL
   [around_next `3`; ALL_TAC] THEN
  SUBGOAL_THEN `AROUND G w v (k + 1) 5 = SPOKE G w (v:A) (k + 1)`
  ASSUME_TAC THENL [around_next `4`; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC) THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `k + 1`; `5`; `0`] AROUND_INJ) THEN
  REWRITE_TAC[GSYM ADD_ASSOC; ARITH] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC; FIRST_ASSUM ACCEPT_TAC;
    POP_ASSUM MP_TAC THEN ARITH_TAC;
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      lhand(concl th) = `AROUND G w (v:A) (k + 1) 5`)) THEN
    CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC]);;

let FAR_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j k l.
     TIGHT G /\ ADJ G w v /\
     ~(SPOKE G w v (i + 1) = SPOKE G w v (k + 1)) /\
     ~(AROUND G w v i j = w) /\ ~ADJ G w (AROUND G w v i j) /\
     ~(AROUND G w v k l = w) /\ ~ADJ G w (AROUND G w v k l) /\
     ADJ G (AROUND G w v i j) (AROUND G w v k l) /\
     ~ADJ G (SPOKE G w v (i + 1)) (AROUND G w v k l) /\
     ~ADJ G (SPOKE G w v (k + 1)) (AROUND G w v i j)
     ==> SPOKE G w v (i + 1) = SPOKE G w v (k + 3) /\
         DEG G (SPOKE G w v (k + 2)) <= 5 /\
         AROUND G w v k l = AROUND G w v (k + 1) 1 /\
         AROUND G w v i j = AROUND G w v (k + 1) 2 \/
         SPOKE G w v (k + 1) = SPOKE G w v (i + 3) /\
         DEG G (SPOKE G w v (i + 2)) <= 5 /\
         AROUND G w v i j = AROUND G w v (i + 1) 1 /\
         AROUND G w v k l = AROUND G w v (i + 1) 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) (i + 1)`;
    `SPOKE G w (v:A) (k + 1)`; `AROUND G w (v:A) i j`;
    `AROUND G w (v:A) k l`] FAR_EDGE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[SPOKE_ADJ; FAN_SPOKE]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (DISJ_CASES_THEN STRIP_ASSUME_TAC)) THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `k:num`; `AROUND G w (v:A) i j`;
      `AROUND G w (v:A) k l`; `t:A`; `SPOKE G w (v:A) (i + 1)`] FAR_MIDDLE);
    DISJ2_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`; `AROUND G w (v:A) k l`;
      `AROUND G w (v:A) i j`; `t:A`; `SPOKE G w (v:A) (k + 1)`]
      FAR_MIDDLE)] THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]));;

(* ------------------------------------------------------------------------- *)
(* The degrees are at least 5.                                               *)
(* ------------------------------------------------------------------------- *)

let CLOSED_ALL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W u.
     FINITE (VERT G) /\ CONNECTED G /\ u IN VERT G /\ u IN W /\
     (!x y. x IN W /\ ADJ G x y ==> y IN W)
     ==> VERT G SUBSET W`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:A` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!x y. RTC (ADJ (G:(A->bool)#(A->A->bool)#(A->A->A))) x y
                       ==> x IN W ==> (y:A) IN W`
  (MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THENL
   [MATCH_MP_TAC RTC_INDUCT THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `u:A` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONNECTED_RTC THEN ASM_REWRITE_TAC[]);;

let TRI_ENDS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w. ROTATION G /\ TRI G u v w
     ==> ADJ G u v /\ ADJ G v w /\ ADJ G w u /\
         ADJ G v u /\ ADJ G w v /\ ADJ G u w`,
  REWRITE_TAC[TRI] THEN MESON_TAC[ROTATION_ADJ]);;

let LT_4 = ARITH_RULE `k < 4 <=> k = 0 \/ k = 1 \/ k = 2 \/ k = 3`;;

let DEG_4 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
     TIGHT G /\ ADJ G w v ==> ~(DEG G w = 4)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] SPOKE_EQ) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] SPOKE_ADJ_SPOKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. ADJ G (SPOKE G w v i) (SPOKE G w (v:A) (i + 1))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC ADJ_ROTATE THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] SPOKE_TRI) THEN
    ASM_SIMP_TAC[TIGHT_ROTATION; TRI]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`SPOKE G w (v:A) 0`; `SPOKE G w (v:A) 1`;
    `SPOKE G w (v:A) 2`; `SPOKE G w (v:A) 3`] o CONJUNCT1 o CONJUNCT2 o
    CONJUNCT2 o GEN_REWRITE_RULE I [TIGHT]) THEN
  SUBGOAL_THEN `SPOKE G w (v:A) 0 = SPOKE G w v (3 + 1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[NOT_IMP; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
    FIRST_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH];
    FIRST_ASSUM(MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH];
    FIRST_ASSUM(MP_TAC o SPEC `2`) THEN REWRITE_TAC[ARITH];
    FIRST_X_ASSUM SUBST1_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV;
    DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* the neighbours of w and w itself are everything if the degree is 3 *)

let SPOKES_ALL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v x.
     TIGHT G /\ ADJ G w v /\ ADJ G w x
     ==> ?i. i < DEG G w /\ x = SPOKE G w v i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] NEXT_PERIOD) THEN
  ASM_SIMP_TAC[TIGHT_ROTATION; SPOKE]);;

let DEG_1 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
     TIGHT G /\ ADJ G w v ==> ~(DEG G w = 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `0`] SPOKE_TRI) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `0 + 1`; `0`] SPOKE_EQ) THEN
  ASM_REWRITE_TAC[MOD_1] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[TRI] THEN
  ASM_MESON_TAC[TIGHT_ROTATION; ROTATION_ADJ]);;

(* all neighbours of u are in a set that is closed under NEXT G u *)

let NEXT_CLOSED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u a N.
     ROTATION G /\ ADJ G u a /\ a IN N /\ (!x. x IN N ==> NEXT G u x IN N)
     ==> !y. ADJ G u y ==> y IN N`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `u:A`; `a:A`] NEXT_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y:A` o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`NEXT G (u:A)`; `N:A->bool`; `a:A`] FPOW_IN) THEN
  ASM_SIMP_TAC[]);;

let SPOKE_EDGE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     TIGHT G /\ ADJ G w v
     ==> ADJ G (SPOKE G w v i) (SPOKE G w v (i + 1)) /\
         ADJ G (SPOKE G w v (i + 1)) (SPOKE G w v i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) (i + 1)`; `SPOKE G w (v:A) i`]
    TRI_ENDS) THEN
  ASM_SIMP_TAC[TIGHT_ROTATION; SPOKE_TRI]);;

let SMALL_STEP = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     TIGHT G /\ ADJ G w v /\ DEG G w = 3
     ==> NEXT G (SPOKE G w v (i + 1)) (SPOKE G w v i) = SPOKE G w v (i + 2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SPOKE G w (v:A) i = SPOKE G w v ((i + 2) + 1)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SPOKE_EQ] THEN
    REWRITE_TAC[ARITH_RULE `(i + 2) + 1 = 1 * 3 + i`; MOD_MULT_ADD];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`SPOKE G w (v:A) i`;
    `SPOKE G w (v:A) (i + 1)`; `SPOKE G w (v:A) (i + 2)`] o CONJUNCT1 o
    CONJUNCT2 o GEN_REWRITE_RULE I [TIGHT]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SPOKE_EDGE; ARITH_RULE `i + 2 = (i + 1) + 1`] THEN
    REWRITE_TAC[ARITH_RULE `(i + 1) + 1 = i + 2`] THEN
    ASM_SIMP_TAC[SPOKE_EDGE]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN MP_TAC) THENL
   [REWRITE_TAC[TRI] THEN SIMP_TAC[]; REWRITE_TAC[TRI] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_ENDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV)
    [check (fun t -> lhand(concl t) = `NEXT G (SPOKE G w v (i + 1))
       (SPOKE G w (v:A) (i + 2))`) th]) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] SPOKE_ADJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  POP_ASSUM SUBST1_TAC THEN ASM_MESON_TAC[TIGHT_ROTATION; ROTATION_ADJ]);;

let SMALL_CLOSED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     TIGHT G /\ ADJ G w v /\ (DEG G w = 2 \/ DEG G w = 3)
     ==> !y. ADJ G (SPOKE G w v (i + 1)) y
             ==> y = w \/ y = SPOKE G w v i \/ y = SPOKE G w v (i + 2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `NEXT G (SPOKE G w v (i + 1)) (SPOKE G w (v:A) i) =
                SPOKE G w v (i + 2) \/
                SPOKE G w v i = SPOKE G w v (i + 2)` ASSUME_TAC THENL
   [ASM_CASES_TAC `DEG G (w:A) = 3` THENL
     [ASM_SIMP_TAC[SMALL_STEP];
      DISJ2_TAC THEN
      SUBGOAL_THEN `DEG G (w:A) = 2` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[SPOKE_EQ] THEN
      REWRITE_TAC[ARITH_RULE `i + 2 = 1 * 2 + i`; MOD_MULT_ADD]]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`; `w:A`;
    `{w:A,SPOKE G w v i,SPOKE G w v (i + 2)}`] NEXT_CLOSED) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; FORALL_AND_THM;
              TAUT `p \/ q ==> r <=> (p ==> r) /\ (q ==> r)`] THEN
  REWRITE_TAC[FORALL_UNWIND_THM2] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_ENDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[funpow 3 CONJUNCT2 th]) THEN
  ASM_SIMP_TAC[TIGHT_ROTATION; SPOKE_ADJ] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THEN SIMP_TAC[] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`] AROUND_ENDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN SIMP_TAC[]);;

let MIN_DEG = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w.
     TIGHT G /\ FINITE (VERT G) /\ CONNECTED G /\ 5 <= CARD (VERT G) /\
     w IN VERT G ==> 5 <= DEG G w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  ASM_CASES_TAC `?v:A. ADJ G w v` THENL
   [POP_ASSUM(X_CHOOSE_TAC `v:A`);
    MP_TAC(ISPECL [wG; `{w:A}`; `w:A`] CLOSED_ALL) THEN
    ASM_REWRITE_TAC[IN_SING] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`VERT (G:(A->bool)#(A->A->bool)#(A->A->A))`; `{w:A}`]
      CARD_SUBSET) THEN
    ASM_REWRITE_TAC[FINITE_SING; CARD_SING] THEN ASM_ARITH_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] NEXT_PERIOD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] DEG_4) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] DEG_1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(DEG G (w:A) = 2) /\ ~(DEG G w = 3)` MP_TAC THENL
   [ALL_TAC; ASM_ARITH_TAC] THEN
  MATCH_MP_TAC(TAUT `~(p \/ q) ==> ~p /\ ~q`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w INSERT IMAGE (SPOKE G w (v:A)) {i | i < DEG G w}`;
    `w:A`] CLOSED_ALL) THEN
  ASM_REWRITE_TAC[IN_INSERT; IN_IMAGE; IN_ELIM_THM; NOT_IMP] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    DISCH_TAC THEN
    MP_TAC(ISPECL [`VERT (G:(A->bool)#(A->A->bool)#(A->A->A))`;
      `w INSERT IMAGE (SPOKE G w (v:A)) {i | i < DEG G w}`] CARD_SUBSET) THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE;
                 FINITE_NUMSEG_LT; CARD_CLAUSES] THEN
    MP_TAC(ISPECL [`SPOKE G w (v:A)`; `{i | i < DEG G (w:A)}`]
      CARD_IMAGE_LE) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC
    (X_CHOOSE_THEN `j:num` (SUBST_ALL_TAC o CONJUNCT1))) THENL
   [DISJ2_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `y:A`] SPOKES_ALL) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ?k. k < DEG G w /\ SPOKE G w v i = SPOKE G w (v:A) k`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `SPOKE G w (v:A) i`] SPOKES_ALL) THEN
    ASM_SIMP_TAC[SPOKE_ADJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `SPOKE G w (v:A) j = SPOKE G w v ((j + DEG G w - 1) + 1)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SPOKE_EQ] THEN
    SUBGOAL_THEN `(j + DEG G (w:A) - 1) + 1 = 1 * DEG G w + j` SUBST1_TAC THENL
     [ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `j + DEG G (w:A) - 1`] SMALL_CLOSED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:A`) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `ADJ G (SPOKE G w (v:A) j) y` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 (fun th -> REWRITE_TAC[th])
    (DISJ_CASES_THEN SUBST1_TAC)) THEN
  DISJ2_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `j + DEG G (w:A) - 1`);
    FIRST_X_ASSUM(MP_TAC o SPEC `(j + DEG G (w:A) - 1) + 2`)] THEN
  MESON_TAC[]);;

type_invention_error := false;;
