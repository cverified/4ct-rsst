(* ========================================================================= *)
(* RSST: (3.1), after Kempe: the edges of a tri-coloured near-triangulation  *)
(* that do not have the colour x form chains (ribs in the paper) that        *)
(* connect the edges of the boundary in pairs without crossing, and in each  *)
(* chain the two other colours can be exchanged.                             *)
(* ========================================================================= *)

needs "rsst_plane.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two involutions a and b, where a has no fixed points: the points that one *)
(* reaches from a fixed point of b form a chain, with one other fixed point  *)
(* of b at the other end.                                                    *)
(* ------------------------------------------------------------------------- *)

let STRUNG = new_definition
 `STRUNG (a:B->B) b = RTC (\x y. y = a x \/ y = b x)`;;

let LINKED_RULES = prove
 (`!a b:B->B. (!x. STRUNG a b x x) /\
              (!x y. STRUNG a b x y ==> STRUNG a b x (a y)) /\
              (!x y. STRUNG a b x y ==> STRUNG a b x (b y)) /\
              (!x y z. STRUNG a b x y /\ STRUNG a b y z ==> STRUNG a b x z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[STRUNG; RTC_REFL] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
   [ALL_TAC; ALL_TAC; MESON_TAC[RTC_TRANS]] THEN
  DISCH_TAC THEN ONCE_REWRITE_TAC[RTC_CASES_L] THEN DISJ2_TAC THEN
  EXISTS_TAC `y:B` THEN ASM_REWRITE_TAC[]);;

let LINKED_CLOSED = prove
 (`!(a:B->B) b P x.
     P x /\ (!y. P y ==> P (a y) /\ P (b y))
     ==> !y. STRUNG a b x y ==> P y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y:B. STRUNG a b x y ==> P x ==> P y`
   (fun th -> ASM_MESON_TAC[th]) THEN
  REWRITE_TAC[STRUNG] THEN MATCH_MP_TAC RTC_INDUCT THEN
  REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let INVOLUTIONS = new_definition
 `INVOLUTIONS s (a:B->B) b <=>
    FINITE s /\
    (!x. x IN s ==> a x IN s /\ a (a x) = x /\ ~(a x = x)) /\
    (!x. x IN s ==> b x IN s /\ b (b x) = x)`;;

let LINKED_IN = prove
 (`!s (a:B->B) b x y. INVOLUTIONS s a b /\ x IN s /\ STRUNG a b x y
                      ==> y IN s`,
  REWRITE_TAC[INVOLUTIONS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:B->B`; `b:B->B`; `\y:B. y IN s`; `x:B`]
    LINKED_CLOSED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_SIMP_TAC[]; ASM_MESON_TAC[]]);;

let LINKED_SYM = prove
 (`!s (a:B->B) b x y. INVOLUTIONS s a b /\ x IN s /\ STRUNG a b x y
                      ==> STRUNG a b y x`,
  REWRITE_TAC[INVOLUTIONS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`a:B->B`; `b:B->B`; `\y:B. y IN s /\ STRUNG a b y x`; `x:B`]
    LINKED_CLOSED) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[LINKED_RULES] THEN X_GEN_TAC `z:B` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[LINKED_RULES];
    ASM_MESON_TAC[]]);;

let CHAIN_END = prove
 (`!s (a:B->B) b x.
     INVOLUTIONS s a b /\ x IN s /\ b x = x
     ==> ?y. y IN s /\ ~(y = x) /\ b y = y /\ STRUNG a b x y /\
             !z. STRUNG a b x z /\ b z = z ==> z = x \/ z = y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [INVOLUTIONS]) THEN
  ABBREV_TAC `f = \z. (b:B->B) ((a:B->B) z)` THEN
  SUBGOAL_THEN `!z. (f:B->B) z = b((a:B->B) z)` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN s ==> (f:B->B) z IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y z. y IN s /\ z IN s /\ (f:B->B) y = f z ==> y = z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(a:B->B) (b ((f:B->B) y)) = a (b (f z))` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `!z. (f:B->B) z = b((a:B->B) z)`] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. FPOW (f:B->B) i x IN s` ASSUME_TAC THENL
   [MATCH_MP_TAC FPOW_IN THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B->B`; `s:B->bool`; `x:B`] ORBIT_PERIOD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  (* b (f^i x) is the inverse of f^i x *)
  SUBGOAL_THEN `!i. FPOW f i (b (FPOW (f:B->B) i x)) = x` ASSUME_TAC THENL
   [INDUCT_TAC THENL [ASM_REWRITE_TAC[FPOW]; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [FPOW_SUC] THEN
    SUBGOAL_THEN `f (b (FPOW f (SUC i) x)) = (b:B->B) (FPOW (f:B->B) i x)`
     (fun th -> ASM_REWRITE_TAC[th]) THEN
    REWRITE_TAC[FPOW] THEN
    MP_TAC(SPEC `i:num` (ASSUME `!i. FPOW (f:B->B) i x IN s`)) THEN
    SPEC_TAC(`FPOW (f:B->B) i x`,`w:B`) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i < p /\ j < p /\ FPOW (f:B->B) i x = FPOW f j x
                      ==> i = j` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{k:num | k < p}`;
      `IMAGE (\k. FPOW (f:B->B) k x) {k | k < p}`;
      `\k. FPOW (f:B->B) k x`] IMAGE_IMP_INJECTIVE_GEN) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN ASM_MESON_TAC[];
      REWRITE_TAC[IN_ELIM_THM]]; ALL_TAC] THEN
  SUBGOAL_THEN `!k y z. y IN s /\ z IN s /\ FPOW (f:B->B) k y = FPOW f k z
                        ==> y = z` ASSUME_TAC THENL
   [MATCH_MP_TAC FPOW_CANCEL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i + j = p ==> b (FPOW (f:B->B) i x) = FPOW f j x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[] THEN
    ASM_REWRITE_TAC[GSYM FPOW_ADD]; ALL_TAC] THEN
  (* a has no fixed points, so the period is even *)
  SUBGOAL_THEN `EVEN p` (MP_TAC o REWRITE_RULE[EVEN_EXISTS]) THENL
   [REWRITE_TAC[GSYM NOT_ODD; ODD_EXISTS] THEN
    DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
    SUBGOAL_THEN `b (FPOW (f:B->B) (SUC i) x) = FPOW f i x` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `q:num`)] THEN
  EXISTS_TAC `FPOW (f:B->B) q x` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`q:num`; `0`] o
      check (is_imp o snd o strip_forall o concl) o
      check (fun th -> can (find_term ((=) `(<)`)) (concl th))) THEN
    ASM_REWRITE_TAC[FPOW] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    SPEC_TAC(`q:num`,`i:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[FPOW; LINKED_RULES] THEN ASM_MESON_TAC[LINKED_RULES];
    ALL_TAC] THEN
  X_GEN_TAC `z:B` THEN STRIP_TAC THEN
  SUBGOAL_THEN `?i. i < p /\ z = FPOW (f:B->B) i x` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`a:B->B`; `b:B->B`;
      `\z. ?i. i < p /\ z = FPOW (f:B->B) i x`; `x:B`] LINKED_CLOSED) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [EXISTS_TAC `0` THEN ASM_REWRITE_TAC[FPOW]; ALL_TAC];
      ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN `!j. ?i. i < p /\ FPOW (f:B->B) j x = FPOW f i x`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      SUBGOAL_THEN `FPOW (f:B->B) j x IN {FPOW f k x | k | k IN (:num)}`
      MP_TAC THENL [SET_TAC[]; ASM_REWRITE_TAC[]] THEN
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < p ==> ?j. b (FPOW (f:B->B) i x) = FPOW f j x`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN EXISTS_TAC `p - i:num` THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN DISCH_THEN(X_CHOOSE_THEN `i:num`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    SUBGOAL_THEN `(a:B->B) (FPOW (f:B->B) i x) = b (FPOW f (SUC i) x)`
    SUBST1_TAC THENL [REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FPOW (f:B->B) (i + i) x = x` ASSUME_TAC THENL
   [REWRITE_TAC[FPOW_ADD] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    concl th = `!i j. i < p /\ j < p /\ FPOW (f:B->B) i x = FPOW f j x
                      ==> i = j`)) THEN
  ASM_CASES_TAC `i < q:num` THENL
   [DISCH_THEN(MP_TAC o SPECL [`i + i:num`; `0`]) THEN
    ASM_REWRITE_TAC[CONJUNCT1 FPOW; ARITH_RULE `i + i < 2 * q <=> i < q`] THEN
    SIMP_TAC[ADD_EQ_0; FPOW];
    DISCH_THEN(MP_TAC o SPECL [`(i + i) - p:num`; `0`]) THEN
    SUBGOAL_THEN `(i + i) - p < p /\ i + i = ((i + i) - p) + p`
    STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`~(i < q:num)`; `i < p:num`; `p = 2 * q`] THEN
      ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `FPOW (f:B->B) ((i + i) - p) x = x` ASSUME_TAC THENL
     [UNDISCH_TAC `FPOW (f:B->B) (i + i) x = x` THEN
      FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC
        (LAND_CONV o LAND_CONV o RATOR_CONV o RAND_CONV) [th]) THEN
      REWRITE_TAC[FPOW_ADD; ASSUME `FPOW (f:B->B) p x = x`]; ALL_TAC] THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[CONJUNCT1 FPOW]; ALL_TAC] THEN
    DISCH_TAC THEN DISJ2_TAC THEN
    SUBGOAL_THEN `i = q:num` (fun th -> ASM_REWRITE_TAC[th]) THEN
    MAP_EVERY UNDISCH_TAC [`~(i < q:num)`; `(i + i) - p = 0`; `p = 2 * q`] THEN
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Near-triangulations, and crossing a triangle from one edge that does not  *)
(* have the colour x to the other one.                                       *)
(* ------------------------------------------------------------------------- *)

let NEAR_ROTATION = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out.
     NEAR_TRIANGULATION H out
     ==> ROTATION H /\ PLANE H /\ CONNECTED H /\ out IN REGIONS H`,
  SIMP_TAC[NEAR_TRIANGULATION; PLANE]);;

let NEAR_TRI = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out u v.
     NEAR_TRIANGULATION H out /\ ADJ H u v /\ ~((u,v) IN out)
     ==> TRI H u v (NEXT H v u) /\ ~((v,NEXT H v u) IN out) /\
         ~((NEXT H v u,u) IN out)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NEAR_ROTATION) THEN
  SUBGOAL_THEN `TRI H (u:A) v (NEXT H v u)` ASSUME_TAC THENL
   [MATCH_MP_TAC TRI_OF_REGION THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o last o CONJUNCTS o
      GEN_REWRITE_RULE I [NEAR_TRIANGULATION]) THEN
    ASM_REWRITE_TAC[REGIONS_PAIR] THEN ASM_MESON_TAC[REGION_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TRI]) THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`]
    REGION_IN) THEN
  ASM_SIMP_TAC[FORALL_PAIR_THM; IN_DARTS] THEN DISCH_THEN(fun th ->
    RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN `~(out = REGION H (u:A,v))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `(u:A,v:A)`]
    REGION_EQ) THEN
  ASM_REWRITE_TAC[IN_DARTS] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `(v:A,NEXT H v (u:A))` th) THEN
    MP_TAC(SPEC `(NEXT H v (u:A),u)` th)) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP TRI_REGION) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th; IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
                       ASSUME_TAC th) THEN
  ASM_MESON_TAC[]);;

let FLIP = new_definition `FLIP (d:A#A) = (SND d,FST d)`;;

let ACROSS = new_definition
 `ACROSS (H:(A->bool)#(A->A->bool)#(A->A->A)) out k (x:int) d =
    if d IN out then d
    else if k (SND d) (NEXT H (SND d) (FST d)) = x then FACE H (FACE H d)
    else FACE H d`;;

let OFFC = new_definition
 `OFFC (H:(A->bool)#(A->A->bool)#(A->A->A)) k (x:int) =
    {d | d IN DARTS H /\ ~(k (FST d) (SND d) = x)}`;;

let IN_OFFC = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) k x u v.
     (u,v) IN OFFC H k x <=> ADJ H u v /\ ~(k u v = x)`,
  REWRITE_TAC[OFFC; IN_ELIM_THM; IN_DARTS]);;

let ACROSS_TRI = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x u v w.
     TRI H u v w /\ ~((u,v) IN out)
     ==> ACROSS H out k x (u,v) = if k v w = x then (w,u) else (v,w)`,
  REWRITE_TAC[TRI] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ACROSS; FACE]);;

let COLOUR3 = prove
 (`!a b c x. COLOUR a /\ COLOUR b /\ COLOUR c /\ COLOUR x /\
             ~(a = b) /\ ~(b = c) /\ ~(c = a)
     ==> a = x /\ ~(b = x) /\ ~(c = x) \/
         ~(a = x) /\ b = x /\ ~(c = x) \/
         ~(a = x) /\ ~(b = x) /\ c = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COLOUR; GSYM IMP_IMP] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV);;

(* the situation in a triangle: exactly one of the edges has the colour x *)

let NEAR_COLOURS = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x u v.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     ADJ H u v /\ ~((u,v) IN out)
     ==> ?w. TRI H u v w /\ TRI H v w u /\ TRI H w u v /\
             ~((v,w) IN out) /\ ~((w,u) IN out) /\
             (k u v = x /\ ~(k v w = x) /\ ~(k w u = x) \/
              ~(k u v = x) /\ k v w = x /\ ~(k w u = x) \/
              ~(k u v = x) /\ ~(k v w = x) /\ k w u = x) /\
             ~(k u v = k v w) /\ ~(k v w = k w u) /\ ~(k w u = k u v) /\
             COLOUR (k u v) /\ COLOUR (k v w) /\ COLOUR (k w u)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `NEXT H (v:A) (u:A):A` THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `u:A`; `v:A`] NEAR_TRI) THEN
  ASM_REWRITE_TAC[] THEN SPEC_TAC(`NEXT H (v:A) (u:A):A`,`w:A`) THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TRI]) THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[TRI]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[TRI]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[TRICOLOURING_MODULO] o
    GEN_REWRITE_RULE RATOR_CONV [TRICOLOURING]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `v:A`; `w:A`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `COLOUR ((k:A->A->int) u v) /\ COLOUR (k v w) /\
                COLOUR (k w u)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC COLOUR3 THEN ASM_REWRITE_TAC[]);;

let ACROSS_IN = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x u v.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     (u,v) IN OFFC H k x /\ ~((u,v) IN out)
     ==> ?w. (ACROSS H out k x (u,v) = (v,w) /\ (v,w) IN OFFC H k x \/
              ACROSS H out k x (u,v) = (w,u) /\ (w,u) IN OFFC H k x) /\
             ACROSS H out k x (ACROSS H out k x (u,v)) = (u,v) /\
             ~(ACROSS H out k x (u,v) = (u,v)) /\
             ~(ACROSS H out k x (u,v) IN out)`,
  REWRITE_TAC[IN_OFFC] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `u:A`; `v:A`] NEAR_COLOURS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A` MP_TAC) THEN
  STRIP_TAC THEN EXISTS_TAC `w:A` THEN
  (SUBGOAL_THEN `ADJ H (v:A) w /\ ADJ H w u /\ ~(u = v) /\ ~(v = w) /\
                 ~(w = u)` STRIP_ASSUME_TAC THENL
    [ASM_MESON_TAC[TRI; NEAR_ROTATION; ROTATION_ADJ]; ALL_TAC]) THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`] ACROSS_TRI) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`u:A`; `v:A`; `w:A`] th) THEN
    MP_TAC(SPECL [`v:A`; `w:A`; `u:A`] th) THEN
    MP_TAC(SPECL [`w:A`; `u:A`; `v:A`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[PAIR_EQ]);;

let NEAR_INVOLUTIONS = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x
     ==> INVOLUTIONS (OFFC H k x) FLIP (ACROSS H out k x)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NEAR_ROTATION) THEN
  REWRITE_TAC[INVOLUTIONS] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[OFFC] THEN
    ASM_SIMP_TAC[FINITE_RESTRICT; ROTATION_FINITE_DARTS];
    REWRITE_TAC[FORALL_PAIR_THM; FLIP; IN_OFFC; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(k:A->A->int) v u = k u v` SUBST1_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[TRICOLOURING_MODULO] o
        GEN_REWRITE_RULE RATOR_CONV [TRICOLOURING]) THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[ROTATION_ADJ]];
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(u:A,v:A) IN out` THENL
     [ASM_REWRITE_TAC[ACROSS]; ALL_TAC] THEN
    MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
      `k:A->A->int`; `x:int`; `u:A`; `v:A`] ACROSS_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let ACROSS_FIXED = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     d IN OFFC H k x ==> (ACROSS H out k x d = d <=> d IN out)`,
  GEN_REWRITE_TAC (funpow 4 BINDER_CONV) [FORALL_PAIR_THM] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `(p1:A,p2:A) IN out` THENL
   [ASM_REWRITE_TAC[ACROSS]; ASM_MESON_TAC[ACROSS_IN]]);;

(* ------------------------------------------------------------------------- *)
(* The chain (rib in the paper) from an edge of the boundary: its edges are  *)
(* a cut, and any other chain stays at one side of it.                       *)
(* ------------------------------------------------------------------------- *)

let RIB = new_definition
 `RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k (x:int) =
    STRUNG FLIP (ACROSS H out k x)`;;

let RIB_STEP = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d e.
     RIB H out k x d e
     ==> RIB H out k x d (FLIP e) /\ RIB H out k x d (ACROSS H out k x e)`,
  REWRITE_TAC[RIB] THEN MESON_TAC[LINKED_RULES]);;

let RIB_IN = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d e.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     d IN OFFC H k x /\ RIB H out k x d e
     ==> e IN OFFC H k x /\ RIB H out k x e d`,
  REWRITE_TAC[RIB] THEN REPEAT STRIP_TAC THEN
  ASM_MESON_TAC[LINKED_IN; LINKED_SYM; NEAR_INVOLUTIONS]);;

let RIB_FLIP = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d u v.
     RIB H out k x d (u,v) <=> RIB H out k x d (v,u)`,
  REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RIB_STEP) THEN
  SIMP_TAC[FLIP]);;

let RIB_TRI = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d u v.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     d IN OFFC H k x /\ ADJ H u v /\ ~((u,v) IN out)
     ==> ?w. TRI H u v w /\ ~((v,w) IN out) /\ ~((w,u) IN out) /\
             ((RIB H out k x d (u,v) <=> RIB H out k x d (v,w)) <=>
              ~(RIB H out k x d (w,u)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `u:A`; `v:A`] NEAR_COLOURS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `d:A#A`] RIB_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `(u:A,v:A)` th) THEN MP_TAC(SPEC `(v:A,w:A)` th) THEN
    MP_TAC(SPEC `(w:A,u:A)` th)) THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `d:A#A`] RIB_STEP) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `(u:A,v:A)` th) THEN MP_TAC(SPEC `(v:A,w:A)` th) THEN
    MP_TAC(SPEC `(w:A,u:A)` th)) THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`] ACROSS_TRI) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`u:A`; `v:A`; `w:A`] th) THEN
    MP_TAC(SPECL [`v:A`; `w:A`; `u:A`] th) THEN
    MP_TAC(SPECL [`w:A`; `u:A`; `v:A`] th)) THEN
  ASM_REWRITE_TAC[IN_OFFC] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  CONV_TAC TAUT);;

let EVEN_PAIR = prove
 (`!x y:B. ~(x = y) ==> ~ODD (CARD {x,y})`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
               NOT_IN_EMPTY] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let RIB_CUT = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     d IN OFFC H k x /\ d IN out
     ==> ?p. !u v. ADJ H u v
                   ==> (RIB H out k x d (u,v) <=> ~(u IN p <=> v IN p))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NEAR_ROTATION) THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`;
    `\u v. RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d (u,v)`]
    IN_EDGE_OF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SIMP_RULE[RIGHT_FORALL_IMP_THM]) THEN
  ANTS_TAC THENL [MESON_TAC[RIB_FLIP]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`;
    `EDGE_OF H (\u v. RIB (H:(A->bool)#(A->A->bool)#(A->A->A))
       out k x d (u,v))`] EVEN_CUT) THEN
  ASM_REWRITE_TAC[EDGE_OF_SUBSET] THEN ANTS_TAC THENL
   [REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; BDRY; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM EXTENSION] THEN
    X_GEN_TAC `r:A#A->bool` THEN
    REWRITE_TAC[TAUT `~(a /\ b) <=> a ==> ~b`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `r:A#A->bool = out` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN
      MP_TAC(ISPECL [`OFFC (H:(A->bool)#(A->A->bool)#(A->A->A)) k x`;
        `FLIP:A#A->A#A`;
        `ACROSS (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x`; `d:A#A`]
        CHAIN_END) THEN
      ASM_SIMP_TAC[NEAR_INVOLUTIONS; ACROSS_FIXED; GSYM RIB] THEN
      DISCH_THEN(X_CHOOSE_THEN `y:A#A` STRIP_ASSUME_TAC) THEN
      SUBGOAL_THEN `{e | e IN out /\ EDGE e IN EDGE_OF H
        (\u v. RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d (u,v))} =
        {d,y}` (fun th -> ASM_SIMP_TAC[th; EVEN_PAIR]) THEN
      SUBGOAL_THEN `!e:A#A. e IN out ==> (EDGE e IN EDGE_OF H
        (\u v. RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d (u,v)) <=>
        RIB H out k x d e)` ASSUME_TAC THENL
       [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REPEAT STRIP_TAC THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(TAUT `a ==> (a /\ b <=> b)`) THEN
        ASM_MESON_TAC[REGION_FINITE; SUBSET; IN_DARTS]; ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
      X_GEN_TAC `e:A#A` THEN EQ_TAC THENL
       [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        SUBGOAL_THEN `RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d e`
        ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[ACROSS];
        STRIP_TAC THEN ASM_SIMP_TAC[] THENL
         [REWRITE_TAC[RIB; LINKED_RULES]; ALL_TAC] THEN
        ASM_MESON_TAC[ACROSS_FIXED]];
      SUBGOAL_THEN `?u v. ADJ H u v /\ r = REGION H (u:A,v)`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REGIONS_PAIR]; ALL_TAC] THEN
      SUBGOAL_THEN `~((u:A,v:A) IN out)` ASSUME_TAC THENL
       [ASM_MESON_TAC[REGION_IN; IN_DARTS]; ALL_TAC] THEN
      MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
        `k:A->A->int`; `x:int`; `d:A#A`; `u:A`; `v:A`] RIB_TRI) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC)
      THEN
      MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`;
        `\u v. RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d (u,v)`;
        `u:A`; `v:A`; `w:A`] TRI_COUNT) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [MESON_TAC[RIB_FLIP]; DISCH_THEN SUBST1_TAC] THEN
      POP_ASSUM MP_TAC THEN CONV_TAC TAUT];
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:A->bool` THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `v:A`] o
      check (is_forall o concl)) THEN
    ASM_SIMP_TAC[IN_CUT]]);;


let RIB_NOT = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d e.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     e IN OFFC H k x /\ ~(RIB H out k x d e)
     ==> ~(RIB H out k x d (FLIP e)) /\
         ~(RIB H out k x d (ACROSS H out k x e)) /\
         FLIP e IN OFFC H k x /\ ACROSS H out k x e IN OFFC H k x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`] NEAR_INVOLUTIONS) THEN
  ASM_REWRITE_TAC[INVOLUTIONS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN
    (MP_TAC o SPEC `e:A#A`))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP RIB_STEP) THEN
  ASM_REWRITE_TAC[]);;

let RIB_SIDE = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d p u v.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     (!u v. ADJ H u v ==> (RIB H out k x d (u,v) <=> ~(u IN p <=> v IN p))) /\
     (u,v) IN OFFC H k x /\ ~(RIB H out k x d (u,v))
     ==> !e. RIB H out k x (u,v) e ==> (FST e IN p <=> u IN p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FLIP:A#A->A#A`;
    `ACROSS (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x`;
    `\e. e IN OFFC H k x /\
         ~(RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x d e) /\
         (FST e IN p <=> u IN p)`; `(u:A,v:A)`] LINKED_CLOSED) THEN
  ASM_REWRITE_TAC[GSYM RIB] THEN
  ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `d:A#A`; `(a:A,b:A)`] RIB_NOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(b:A) IN p <=> u IN p` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`a:A`; `b:A`] o
      check (is_forall o concl)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_OFFC; FST]) THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC TAUT; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[FLIP]; ALL_TAC] THEN
  ASM_CASES_TAC `(a:A,b:A) IN out` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FST]) THEN ASM_REWRITE_TAC[ACROSS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `a:A`; `b:A`] ACROSS_IN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:A` (DISJ_CASES_THEN (CONJUNCTS_THEN2
    SUBST_ALL_TAC ASSUME_TAC) o CONJUNCT1)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`w:A`; `a:A`] o
    check (is_forall o concl)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_OFFC; FST]) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* The walk along the boundary, as darts D i of out.                         *)
(* ------------------------------------------------------------------------- *)

let WALK = new_definition
 `WALK r e (D:num->A#A) out <=>
    ((!i. i < r ==> D i = e i) \/ (!i. i < r ==> D i = FLIP (e i))) /\
    (!d. d IN out <=> ?i. i < r /\ d = D i) /\
    (!i j. i < r /\ j < r /\ D i = D j ==> i = j) /\
    (!i. i + 1 < r ==> FST (e (i + 1)) = SND (e i))`;;

let REGION_CLOSED = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out s.
     ROTATION H /\ out IN REGIONS H /\ s SUBSET out /\ ~(s = {}) /\
     (!d. d IN s ==> FACE H d IN s) ==> s = out`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `d:A#A`) THEN
  SUBGOAL_THEN `out = REGION H (d:A#A)` SUBST1_TAC THENL
   [ASM_MESON_TAC[REGION_IN; REGION_FINITE; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[REGION; SUBSET; IN_ELIM_THM; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC FPOW_IN THEN
  ASM_REWRITE_TAC[]);;


let WALK_ONTO = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out r D.
     ROTATION H /\ out IN REGIONS H /\ CARD out = r /\
     (!i. i < r ==> D i IN out) /\
     (!i. i < r ==> ?j. j < r /\ FACE H (D i) = D j)
     ==> (!d. d IN out <=> ?i. i < r /\ d = D i) /\
         (!i j. i < r /\ j < r /\ D i = D j ==> i = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`]
    REGION_FINITE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `0 < r` ASSUME_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN
    UNDISCH_TAC `out IN REGIONS (H:(A->bool)#(A->A->bool)#(A->A->A))` THEN
    REWRITE_TAC[REGIONS; IN_ELIM_THM] THEN
    ASM_MESON_TAC[REGION_REFL; NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (D:num->A#A) {i | i < r} = out` ASSUME_TAC THENL
   [MATCH_MP_TAC REGION_CLOSED THEN
    EXISTS_TAC `H:(A->bool)#(A->A->bool)#(A->A->A)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IMAGE_EQ_EMPTY] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    MP_TAC(ISPECL [`{i:num | i < r}`; `out:A#A->bool`; `D:num->A#A`]
      IMAGE_IMP_INJECTIVE_GEN) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM]]);;

let WRAPS_WALK = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out r e.
     NEAR_TRIANGULATION H out /\ WRAPS r e H out ==> ?D. WALK r e D out`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NEAR_ROTATION) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WRAPS]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN
    (ASSUME_TAC))) THENL
   [EXISTS_TAC `e:num->A#A` THEN REWRITE_TAC[WALK] THEN
    MATCH_MP_TAC(TAUT `(b /\ c) /\ d ==> b /\ c /\ d`) THEN CONJ_TAC THENL
     [MATCH_MP_TAC WALK_ONTO THEN
      EXISTS_TAC `H:(A->bool)#(A->A->bool)#(A->A->A)` THEN
      ASM_SIMP_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      EXISTS_TAC `(i + 1) MOD r` THEN
      ASM_SIMP_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i + 1 < r ==> i < r`; FACE] THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN REWRITE_TAC[]];
    EXISTS_TAC `\i. FLIP ((e:num->A#A) i)` THEN REWRITE_TAC[WALK] THEN
    MATCH_MP_TAC(TAUT `(b /\ c) /\ d ==> b /\ c /\ d`) THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
        `r:num`; `\i. FLIP ((e:num->A#A) i)`] WALK_ONTO) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[FLIP] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `?j. j < r /\ (j + 1) MOD r = i`
       (fun th -> ASM_MESON_TAC[th]) THEN
      ASM_CASES_TAC `i = 0` THENL
       [EXISTS_TAC `r - 1` THEN
        ASM_SIMP_TAC[ARITH_RULE `i < r ==> r - 1 + 1 = r`; MOD_REFL] THEN
        CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `r - 1 + 1 = r` SUBST1_TAC THENL
         [ASM_ARITH_TAC; REWRITE_TAC[MOD_REFL]];
        EXISTS_TAC `i - 1` THEN
        ASM_SIMP_TAC[ARITH_RULE `~(i = 0) ==> i - 1 + 1 = i`; MOD_LT] THEN
        ASM_ARITH_TAC];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `i + 1 < r ==> i < r`; FACE;
                   PAIR_EQ]]]);;

let WALK_RIB = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x r e D d i.
     WALK r e D out /\ i < r
     ==> (RIB H out k x d (D i) <=> RIB H out k x d (e i))`,
  REWRITE_TAC[WALK] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SPEC_TAC(`(e:num->A#A) i`,`f:A#A`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; FLIP] THEN MESON_TAC[RIB_FLIP]);;

(* the relation between the edges of the walk that ends of a chain have      *)

let TIPS = new_definition
 `TIPS (H:(A->bool)#(A->A->bool)#(A->A->A)) out k (x:int) (D:num->A#A) i j <=>
    D i IN OFFC H k x /\ RIB H out k x (D i) (D j)`;;

let ENDS_EQUIV = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x D.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x
     ==> (!i. D i IN OFFC H k x ==> TIPS H out k x D i i) /\
         (!i j. TIPS H out k x D i j ==> TIPS H out k x D j i) /\
         (!i j l. TIPS H out k x D i j /\ TIPS H out k x D j l
                  ==> TIPS H out k x D i l)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[TIPS] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[RIB; LINKED_RULES];
    ASM_MESON_TAC[RIB_IN];
    REWRITE_TAC[RIB] THEN MESON_TAC[LINKED_RULES]]);;

let WALK_OUT = prove
 (`!r e D (out:A#A->bool). WALK r e D out
     ==> (!d. d IN out <=> ?i. i < r /\ d = D i) /\
         (!i j. i < r /\ j < r /\ D i = D j ==> i = j)`,
  REWRITE_TAC[WALK] THEN MESON_TAC[]);;

let ENDS_TWO = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x r e D i.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     WALK r e D out /\ i < r /\ D i IN OFFC H k x
     ==> ?j. j < r /\ ~(j = i) /\ TIPS H out k x D i j /\
             !l. l < r /\ TIPS H out k x D i l ==> l = i \/ l = j`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WALK_OUT) THEN
  (SUBGOAL_THEN `(D:num->A#A) i IN out` ASSUME_TAC THENL
    [ASM_MESON_TAC[]; ALL_TAC]) THEN
  MP_TAC(ISPECL [`OFFC (H:(A->bool)#(A->A->bool)#(A->A->A)) k x`;
    `FLIP:A#A->A#A`;
    `ACROSS (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x`;
    `(D:num->A#A) i`] CHAIN_END) THEN
  ASM_SIMP_TAC[NEAR_INVOLUTIONS; ACROSS_FIXED; GSYM RIB] THEN
  DISCH_THEN(X_CHOOSE_THEN `y:A#A` STRIP_ASSUME_TAC) THEN
  (SUBGOAL_THEN `(y:A#A) IN out` MP_TAC THENL
    [ASM_MESON_TAC[ACROSS_FIXED]; ALL_TAC]) THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    SUBST_ALL_TAC)) THEN
  EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[TIPS] THEN
  (CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
  X_GEN_TAC `l:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(D:num->A#A) l`) THEN
  (ANTS_TAC THENL
    [ASM_REWRITE_TAC[ACROSS] THEN
     SUBGOAL_THEN `(D:num->A#A) l IN out` (fun th -> REWRITE_TAC[th]) THEN
     ASM_MESON_TAC[];
     ASM_MESON_TAC[]]));;

(* two different chains do not cross *)

let ENDS_PLANAR = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x r e D i j i' j'.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     WALK r e D out /\ TIPS H out k x D i j /\ TIPS H out k x D i' j' /\
     i < i' /\ i' < j /\ j < j' /\ j' < r ==> F`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WALK_OUT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NEAR_ROTATION) THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `D:num->A#A`] ENDS_EQUIV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i < r /\ j < r /\ i' < r` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(D:num->A#A) i IN OFFC H k x /\ D i' IN OFFC H k x`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[TIPS]; ALL_TAC] THEN
  (* the only edges of the walk in the first chain are i and j *)
  SUBGOAL_THEN `!l. l < r ==> (TIPS (H:(A->bool)#(A->A->bool)#(A->A->A))
    out k x D i l <=> l = i \/ l = j)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
      `k:A->A->int`; `x:int`; `r:num`; `e:num->A#A`; `D:num->A#A`; `i:num`]
      ENDS_TWO) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `m:num`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `j = m:num` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    GEN_TAC THEN DISCH_TAC THEN EQ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `(D:num->A#A) i`] RIB_CUT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:A->bool`) THEN
  (* so the side of the vertices of the walk only changes there *)
  SUBGOAL_THEN `!l. l < r ==> (~(FST ((e:num->A#A) l) IN p <=> SND (e l) IN p)
                               <=> l = i \/ l = j)` ASSUME_TAC THENL
   [X_GEN_TAC `l:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o check (fun th ->
      free_in `TIPS:(A->bool)#(A->A->bool)#(A->A->A)->(A#A->bool)->
        (A->A->int)->int->(num->A#A)->num->num->bool` (concl th) &&
      is_forall(concl th) && free_in `j:num` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[TIPS] THEN
    MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
      `k:A->A->int`; `x:int`; `r:num`; `e:num->A#A`; `D:num->A#A`;
      `(D:num->A#A) i`; `l:num`] WALK_RIB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`FST((e:num->A#A) l)`;
      `SND((e:num->A#A) l)`] o check (fun th -> free_in `p:A->bool`
        (concl th))) THEN
    REWRITE_TAC[PAIR] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    SUBGOAL_THEN `(D:num->A#A) l IN DARTS H` MP_TAC THENL
     [ASM_MESON_TAC[REGION_FINITE; SUBSET]; ALL_TAC] THEN
    UNDISCH_TAC `WALK r e (D:num->A#A) out` THEN REWRITE_TAC[WALK] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[FLIP] THENL
     [MESON_TAC[PAIR; IN_DARTS];
      REWRITE_TAC[IN_DARTS] THEN ASM_MESON_TAC[ROTATION_ADJ]]; ALL_TAC] THEN
  SUBGOAL_THEN `!l. l + 1 < r ==> FST((e:num->A#A) (l + 1)) = SND (e l)`
  ASSUME_TAC THENL [ASM_MESON_TAC[WALK]; ALL_TAC] THEN
  SUBGOAL_THEN `!l. ~(l = i) /\ ~(l = j) /\ l + 1 < r
     ==> (FST((e:num->A#A) (l + 1)) IN p <=> FST (e l) IN p)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o check (fun th -> free_in `p:A->bool`
        (concl th) && free_in `i:num` (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; CONV_TAC TAUT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!d l. ~(i <= l + d /\ l <= i) /\ ~(j <= l + d /\ l <= j) /\
      l + SUC d < r
     ==> (FST((e:num->A#A) (l + SUC d)) IN p <=> FST (e l) IN p)`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; GSYM ADD1] THEN REWRITE_TAC[ADD1] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `l:num` THEN STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `FST((e:num->A#A) (l + SUC d)) IN p` THEN CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `l + SUC(SUC d) = (l + SUC d) + 1`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `!l m. l <= m /\ m < r /\ ~(l <= i /\ i < m) /\
                      ~(l <= j /\ j < m)
     ==> (FST((e:num->A#A) m) IN p <=> FST (e l) IN p)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `m = l:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m - l - 1`; `l:num`]) THEN
    SUBGOAL_THEN `l + SUC(m - l - 1) = m /\ l + m - l - 1 = m - 1`
      (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  (* the ends of the second chain are at the same side *)
  SUBGOAL_THEN `!l. l < r /\ ~(l = i) /\ ~(l = j)
     ==> (FST((D:num->A#A) l) IN p <=> FST((e:num->A#A) l) IN p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num` o check (fun th ->
      can (term_match [`i:num`; `j:num`; `e:num->A#A`; `r:num`; `p:A->bool`]
        `!l. l < r ==> (~(FST((e:num->A#A) l) IN p <=> SND (e l) IN p)
                               <=> l = i \/ l = j)`) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `WALK r e (D:num->A#A) out` THEN REWRITE_TAC[WALK] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[FLIP]; ALL_TAC] THEN
  SUBGOAL_THEN `~(i' = i) /\ ~(i' = j) /\ ~(j' = i) /\ ~(j' = j:num)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `(D:num->A#A) i`; `p:A->bool`;
    `FST((D:num->A#A) i')`; `SND((D:num->A#A) i')`] RIB_SIDE) THEN
  ASM_REWRITE_TAC[PAIR] THEN REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i':num` o check (fun th ->
      can (term_match [`i:num`; `j:num`; `r:num`]
        `!l. l < r ==> (TIPS (H:(A->bool)#(A->A->bool)#(A->A->A))
           out k x D i l <=> l = i \/ l = j)`) (concl th))) THEN
    ASM_REWRITE_TAC[TIPS]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(D:num->A#A) j'`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[TIPS]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(FST((e:num->A#A) j) IN p <=> FST (e i') IN p) /\
                (FST(e j') IN p <=> FST(e (j + 1)) IN p) /\
                ~(FST(e j) IN p <=> SND (e j) IN p) /\
                FST(e (j + 1)) = SND (e j)` MP_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(REWRITE_RULE[last(CONJUNCTS th)] th)) THEN
  CONV_TAC TAUT);;

(* ------------------------------------------------------------------------- *)
(* Exchanging the two other colours in some of the chains.                   *)
(* ------------------------------------------------------------------------- *)

let COLOUR_SWAP = prove
 (`!a x. COLOUR a /\ COLOUR x /\ ~(a = x)
         ==> COLOUR (--(x + a)) /\ ~(--(x + a) = x) /\ ~(--(x + a) = a) /\
             !b. COLOUR b /\ ~(b = x) /\ ~(b = a) ==> b = --(x + a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COLOUR; GSYM IMP_IMP] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV THEN INT_ARITH_TAC);;

let COLOUR_SWAP_TRI = prove
 (`!a b c x. COLOUR a /\ COLOUR b /\ COLOUR c /\ COLOUR x /\
             ~(a = b) /\ ~(b = c) /\ ~(c = a) /\ a = x
     ==> ~(a = --(x + b)) /\ ~(--(x + b) = --(x + c)) /\ ~(--(x + c) = a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COLOUR; GSYM IMP_IMP] THEN
  REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  CONV_TAC INT_REDUCE_CONV);;

let RIB_SWAP = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out k x B.
     NEAR_TRIANGULATION H out /\ TRICOLOURING H out k /\ COLOUR x /\
     (!d. B d ==> d IN OFFC H k x /\ B (FLIP d) /\ B (ACROSS H out k x d))
     ==> TRICOLOURING H out
           (\u v. if B (u,v) then --(x + k u v) else k u v)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NEAR_ROTATION) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[TRICOLOURING_MODULO] o
    GEN_REWRITE_RULE RATOR_CONV [TRICOLOURING]) THEN
  REWRITE_TAC[TRICOLOURING; TRICOLOURING_MODULO] THEN
  SUBGOAL_THEN `!u v:A. B (u,v) <=> B (v,u)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
    SIMP_TAC[FLIP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(k:A->A->int) u v = k v u` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `B (u:A,v:A) <=> B (v,u)` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; REFL_TAC];
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    ASM_MESON_TAC[COLOUR_SWAP; IN_OFFC]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `!u v:A. B (u,v) <=> B (v,u)`)) THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `w:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ADJ H (u:A) v` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRI]; ALL_TAC] THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `u:A`; `v:A`] NEAR_COLOURS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `w':A` MP_TAC) THEN
  (SUBGOAL_THEN `w':A = w \/ ~TRI H (u:A) v w'` MP_TAC THENL
    [ASM_MESON_TAC[TRI]; ALL_TAC]) THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (fun th -> REWRITE_TAC[th])) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`] ACROSS_TRI) THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPECL [`u:A`; `v:A`; `w:A`] th) THEN
    MP_TAC(SPECL [`v:A`; `w:A`; `u:A`] th) THEN
    MP_TAC(SPECL [`w:A`; `u:A`; `v:A`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(SPEC `(u:A,v:A)` th) THEN MP_TAC(SPEC `(v:A,w:A)` th) THEN
    MP_TAC(SPEC `(w:A,u:A)` th)) THEN
  MP_TAC(SPECL [`(k:A->A->int) u v`; `(k:A->A->int) v w`;
    `(k:A->A->int) w u`; `x:int`] COLOUR_SWAP_TRI) THEN
  MP_TAC(SPECL [`(k:A->A->int) v w`; `(k:A->A->int) w u`;
    `(k:A->A->int) u v`; `x:int`] COLOUR_SWAP_TRI) THEN
  MP_TAC(SPECL [`(k:A->A->int) w u`; `(k:A->A->int) u v`;
    `(k:A->A->int) v w`; `x:int`] COLOUR_SWAP_TRI) THEN
  ASM_REWRITE_TAC[IN_OFFC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl))) THEN
  MAP_EVERY ASM_CASES_TAC [`(B:A#A->bool) (u,v)`; `(B:A#A->bool) (v,w)`;
    `(B:A#A->bool) (w,u)`] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* (3.1): the lifts of the tri-colourings are a consistent set.              *)
(* ------------------------------------------------------------------------- *)

let WALK_COLOUR = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) out r e D (k:A->A->int) i.
     ROTATION H /\ out IN REGIONS H /\ WALK r e D out /\
     (!u v. ADJ H u v ==> k u v = k v u) /\ i < r
     ==> k (FST(D i)) (SND(D i)) = k (FST(e i)) (SND(e i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(D:num->A#A) i IN DARTS H` MP_TAC THENL
   [ASM_MESON_TAC[REGION_FINITE; SUBSET; WALK_OUT]; ALL_TAC] THEN
  UNDISCH_TAC `WALK r e (D:num->A#A) out` THEN REWRITE_TAC[WALK] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[FLIP; IN_DARTS]);;

(* the matching consists of the pairs of ends                                *)

let MATCHES = new_definition
 `MATCHES r (E:num->num->bool) (c:num->int) =
    {((i,j),s) | i < j /\ j < r /\ E i j /\ (s <=> c i = c j)}`;;

let IN_MATCHES = prove
 (`!r E c i j s. ((i,j),s) IN MATCHES r E c <=>
                 i < j /\ j < r /\ E i j /\ (s <=> (c:num->int) i = c j)`,
  REWRITE_TAC[MATCHES; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let PAIRED = new_definition
 `PAIRED r (E:num->num->bool) P <=>
    (!i j. E i j ==> E j i) /\ (!i j. i < r /\ E i j ==> P i) /\
    (!i. i < r /\ P i ==> ?j. j < r /\ ~(j = i) /\ E i j /\
                              !l. l < r /\ E i l ==> l = i \/ l = j) /\
    (!i j i' j'. E i j /\ E i' j' /\ i < i' /\ i' < j /\ j < j' /\ j' < r
                 ==> F)`;;

let PAIRED_UNIQUE = prove
 (`!r E P i j l. PAIRED r E P /\ i < r /\ j < r /\ l < r /\
                 E i j /\ E i l /\ ~(j = i) /\ ~(l = i) ==> j = l`,
  REWRITE_TAC[PAIRED] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(P:num->bool) i` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
    can (find_term is_exists) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let MATCHES_SIGNED = prove
 (`!r E P c. PAIRED r E P ==> SIGNED_MATCHING r (MATCHES r E c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SIGNED_MATCHING; IN_MATCHES] THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:num`; `E:num->num->bool`; `P:num->bool`]
    PAIRED_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [PAIRED]) THEN
  SUBGOAL_THEN `i < r /\ i' < r /\ ~(i = j) /\ ~(i' = j':num)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(E:num->num->bool) j i /\ E j' i'` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `j = j':num` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[PAIR_EQ]];
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `j = i':num` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `i = j':num` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `i = i':num` SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[PAIR_EQ]];
    ASM_MESON_TAC[]]);;

let MATCHES_FITS = prove
 (`!r E c x. PAIRED r E (\i. ~(c i = x)) ==> FITS r x c (MATCHES r E c)`,
  REWRITE_TAC[PAIRED] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FITS; IN_MATCHES] THEN CONJ_TAC THENL
   [ALL_TAC; MESON_TAC[]] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`j:num`; `(c:num->int) i = c j`] THEN
    SUBGOAL_THEN `i < j \/ j < i:num` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISJ2_TAC THEN ASM_SIMP_TAC[] THEN MESON_TAC[];
    ASM_MESON_TAC[]]);;

(* another colouring that fits the matching differs from c in both ends of a *)
(* chain or in none                                                          *)

let MATCHES_SAME = prove
 (`!r E c c' x. PAIRED r E (\i. ~(c i = x)) /\ COLOUR x /\
       c IN RING_COLOURINGS r /\ c' IN RING_COLOURINGS r /\
       FITS r x c' (MATCHES r E c)
     ==> (!i. i < r ==> (c' i = x <=> c i = x)) /\
         (!i j. i < r /\ j < r /\ E i j /\ c' i = c i ==> c' j = c j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP MATCHES_FITS) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FITS]) THEN
  REWRITE_TAC[FITS] THEN STRIP_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
   [ASM_MESON_TAC[]; DISCH_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `j = i:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(c':num->int) i = c' j <=> (c:num->int) i = c j` ASSUME_TAC
  THENL
   [SUBGOAL_THEN `i < j \/ j < i:num` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`;
        `(c:num->int) i = c j`] o check (free_in `c':num->int` o concl) o
        check (free_in `E:num->num->bool` o concl) o
        check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
      ASM_REWRITE_TAC[IN_MATCHES];
      FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `i:num`;
        `(c:num->int) j = c i`] o check (free_in `c':num->int` o concl) o
        check (free_in `E:num->num->bool` o concl) o
        check (fun th -> length(fst(strip_forall(concl th))) = 3)) THEN
      ASM_REWRITE_TAC[IN_MATCHES] THEN
      SUBGOAL_THEN `(E:num->num->bool) j i` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_MESON_TAC[PAIRED]; MESON_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c:num->int) i = x) /\ ~(c j = x)` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [PAIRED]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c':num->int) j = x) /\ COLOUR (c j) /\ COLOUR (c' j) /\
                COLOUR ((c:num->int) i)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_COLOURINGS; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`(c:num->int) j`; `x:int`] COLOUR_SWAP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[]);;

let RSST_3_1 = prove
 (`!r e (H:(A->bool)#(A->A->bool)#(A->A->A)) out.
     NEAR_TRIANGULATION H out /\ WRAPS r e H out
     ==> CONSISTENT r (LIFTS r e H out)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `r:num`; `e:num->A#A`] WRAPS_WALK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:num->A#A`) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP WALK_OUT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NEAR_ROTATION) THEN
  SUBGOAL_THEN `!i. i < r ==> (D:num->A#A) i IN DARTS H` ASSUME_TAC THENL
   [ASM_MESON_TAC[REGION_FINITE; SUBSET]; ALL_TAC] THEN
  REWRITE_TAC[CONSISTENT] THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFTS] THEN SET_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:num->int`; `x:int`] THEN
  REWRITE_TAC[LIFTS; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k:A->A->int` STRIP_ASSUME_TAC)) ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[TRICOLOURING_MODULO] o
    GEN_REWRITE_RULE RATOR_CONV [TRICOLOURING]) THEN
  SUBGOAL_THEN `!i. i < r ==> (c:num->int) i = k (FST(D i:A#A)) (SND(D i))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC WALK_COLOUR THEN
    MAP_EVERY EXISTS_TAC [`H:(A->bool)#(A->A->bool)#(A->A->A)`;
      `out:A#A->bool`; `r:num`] THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < r ==> ((D:num->A#A) i IN OFFC H k x <=>
                               ~((c:num->int) i = x))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[OFFC; IN_ELIM_THM] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `PAIRED r (TIPS (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x D)
                  (\i. ~((c:num->int) i = x))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
      `k:A->A->int`; `x:int`; `D:num->A#A`] ENDS_EQUIV) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[PAIRED] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[TIPS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC ENDS_TWO THEN
      EXISTS_TAC `e:num->A#A` THEN ASM_MESON_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ENDS_PLANAR THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `MATCHES r (TIPS (H:(A->bool)#(A->A->bool)#(A->A->A))
                out k x D) c` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[MATCHES_SIGNED]; ALL_TAC] THEN
  ASM_SIMP_TAC[MATCHES_FITS] THEN
  X_GEN_TAC `c':num->int` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`r:num`; `TIPS (H:(A->bool)#(A->A->bool)#(A->A->A))
    out k x D`; `c:num->int`; `c':num->int`; `x:int`] MATCHES_SAME) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `B = \d. ?i. i < r /\ ~((c':num->int) i = c i) /\ ~(c i = x) /\
    RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x (D i) d` THEN
  SUBGOAL_THEN `!d. B d <=> ?i. i < r /\ ~((c':num->int) i = c i) /\
    ~(c i = x) /\ RIB (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x (D i) d`
  ASSUME_TAC THENL [EXPAND_TAC "B" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_abs o lhand o concl)) THEN
  MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
    `k:A->A->int`; `x:int`; `B:A#A->bool`] RIB_SWAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `d:A#A` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RIB_IN]; ALL_TAC] THEN
    CONJ_TAC THEN EXISTS_TAC `i:num` THEN ASM_SIMP_TAC[RIB_STEP];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> EXISTS_TAC(rand(concl th)) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `out:A#A->bool`;
      `r:num`; `e:num->A#A`; `D:num->A#A`; rand(concl th); `i:num`]
      WALK_COLOUR) THEN
    MP_TAC(CONJUNCT1(REWRITE_RULE[TRICOLOURING_MODULO]
      (GEN_REWRITE_RULE RATOR_CONV [TRICOLOURING] th)))) THEN
  DISCH_THEN(fun th -> ANTS_TAC THENL
    [REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
     CONJ_TAC THENL [REWRITE_TAC[th]; FIRST_ASSUM ACCEPT_TAC]; ALL_TAC]) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[PAIR] THEN
  SUBGOAL_THEN `(k:A->A->int) (FST(D(i:num))) (SND(D i)) = c i` SUBST1_TAC
  THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `(c':num->int) i = c i` THENL
   [SUBGOAL_THEN `~B((D:num->A#A) i)` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `j:num`
      STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `TIPS (H:(A->bool)#(A->A->bool)#(A->A->A)) out k x D i j`
    MP_TAC THENL
     [REWRITE_TAC[TIPS] THEN ASM_MESON_TAC[RIB_IN]; ASM_MESON_TAC[]];
    SUBGOAL_THEN `~((c:num->int) i = x)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `B((D:num->A#A) i):bool` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `i:num` THEN
      ASM_REWRITE_TAC[RIB; LINKED_RULES]; ALL_TAC] THEN
    MP_TAC(SPECL [`(c:num->int) i`; `x:int`] COLOUR_SWAP) THEN
    ANTS_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[RING_COLOURINGS; IN_ELIM_THM]) THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING_COLOURINGS; IN_ELIM_THM]) THEN
    ASM_MESON_TAC[]]);;

type_invention_error := false;;
