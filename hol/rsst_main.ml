(* ========================================================================= *)
(* RSST: the main statements, and the four colour theorem from them.  What   *)
(* is still to be proved goes through UNPROVED, so is in rsst_unproved.      *)
(* ========================================================================= *)

needs "rsst_graph.ml";;

type_invention_error := true;;

let rsC = `C:num#(num#num)list#(num list)list`
and rsG = `G:(A->bool)#(A->A->bool)#(A->A->A)`;;

(* ------------------------------------------------------------------------- *)
(* The statements.  In (2.1) and (2.3) the paper does not say that there are *)
(* at least 5 vertices, but the triangulations with 3 and 4 vertices have no *)
(* short circuits, and no good configuration appears in them.                *)
(* ------------------------------------------------------------------------- *)

let RSST_2_1 = UNPROVED "(2.1)"
 `!G:(A->bool)#(A->A->bool)#(A->A->A).
    MINIMAL_COUNTEREXAMPLE G
    ==> INTERNALLY_6_CONNECTED G /\ 5 <= CARD (VERT G)`;;

let RSST_2_4 = UNPROVED "(2.4)"
 `!G:(A->bool)#(A->A->bool)#(A->A->A).
    TRIANGULATION G ==> (COLOURABLE G <=> ?k. TRICOLOURING G {} k)`;;

let RSST_2_5 = UNPROVED "(2.5)"
 `!(G:(A->bool)#(A->A->bool)#(A->A->A)) X.
    MINIMAL_COUNTEREXAMPLE G /\ SPARSE G {} X /\ (?u v. X u v) /\
    ~(?c. CIRCUIT G c /\ EDGES_OFF X c = 1)
    ==> ?k. TRICOLOURING_MODULO G {} X k`;;

let RSST_3_1 = UNPROVED "(3.1)"
 `!r e (H:(A->bool)#(A->A->bool)#(A->A->A)) out.
    NEAR_TRIANGULATION H out /\ WRAPS r e H out
    ==> CONSISTENT r (LIFTS r e H out)`;;

let RSST_3_2 = UNPROVED "(3.2)"
 `!C. MEM C GOOD
      ==> if THICK C = [] then D_REDUCIBLE C
          else LENGTH (THICK C) <= 4 /\ CONTRACT C (THICK C)`;;

let RSST_3_3 = UNPROVED "(3.3)"
 `!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f.
    MEM C GOOD /\ TRIANGULATION G /\ APPEARS C G f
    ==> ?g. PROJECTION C G f g`;;

(* what is left of G without K, and the ring in it; the last part says that  *)
(* the finite regions of the rest are the regions of G in it                 *)

let WITHOUT = new_definition
 `WITHOUT C (G:(A->bool)#(A->A->bool)#(A->A->A)) f =
    SUB G (VERT G DIFF IMAGE f (INNER C))`;;

let RING_DART = new_definition
 `RING_DART C (g:num->A) i = (g (i + 1),g (RING_NEXT C i))`;;

let RSST_3_4 = UNPROVED "(3.4)"
 `!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
    MEM C GOOD /\ TRIANGULATION G /\ APPEARS C G f /\ PROJECTION C G f g
    ==> ?out. NEAR_TRIANGULATION (WITHOUT C G f) out /\
              WRAPS (RING_SIZE C) (RING_DART C g) (WITHOUT C G f) out /\
              !u v w. TRI (WITHOUT C G f) u v w /\ ~((u,v) IN out) <=>
                      TRI G u v w /\ u IN VERT (WITHOUT C G f) /\
                      v IN VERT (WITHOUT C G f) /\ w IN VERT (WITHOUT C G f)`;;

let IMAGE_EDGES = new_definition
 `IMAGE_EDGES (g:num->A) X x y <=> ?u v. X u v /\ x = g u /\ y = g v`;;

let RSST_3_5 = UNPROVED "(3.5)"
 `!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X c.
    MEM C GOOD /\ TRIANGULATION G /\ APPEARS C G f /\ PROJECTION C G f g /\
    SPARSE (FREE C) (OUTER C) (EDGE_SET X) /\ LENGTH X <= 4 /\
    (LENGTH X = 4 ==> ?v. TRIAD C (EDGE_SET X) v) /\
    CIRCUIT G c /\ EDGES_OFF (IMAGE_EDGES g (EDGE_SET X)) c <= 1
    ==> ?c'. SHORT_CIRCUIT G c'`;;

let RSST_3_6 = UNPROVED "(3.6)"
 `!C. MEM C GOOD /\ LENGTH (THICK C) = 4
      ==> ?v. TRIAD C (EDGE_SET (THICK C)) v`;;

(* (4.4) for the cartwheel around w, that is, everything within distance 2 *)

let RSST_4_4 = UNPROVED "(4.4)"
 `!(G:(A->bool)#(A->A->bool)#(A->A->A)) w.
    INTERNALLY_6_CONNECTED G /\ 5 <= CARD (VERT G) /\ w IN VERT G /\
    &0 < CHARGE G w
    ==> ?C f. MEM C GOOD /\ APPEARS C G f /\
              !u. u IN INNER C
                  ==> f u = w \/ ADJ G w (f u) \/
                      ?v. ADJ G w v /\ ADJ G v (f u)`;;

(* the checks of the rows by the program: the free completions are as said *)

let GOOD_FREE = UNPROVED "GOOD_FREE"
 `!C. MEM C GOOD
      ==> 2 <= RING_SIZE C /\ RING_SIZE C < LENGTH (ROWS C) /\
          (!u v. ADJ (FREE C) u v
                 ==> ADJ (FREE C) v u /\ u IN VERT (FREE C) /\
                     v IN VERT (FREE C)) /\
          (!u v. ADJ (FREE C) u v /\ u IN RING C /\ v IN RING C
                 ==> ?i. i < RING_SIZE C /\
                         (u = i + 1 /\ v = RING_NEXT C i \/
                          v = i + 1 /\ u = RING_NEXT C i)) /\
          (!i. i < RING_SIZE C
               ==> ADJ (FREE C) (i + 1) (RING_NEXT C i) /\
                   RING_NEXT C i IN RING C /\
                   (i + 1,RING_NEXT C i) IN OUTER C)`;;

(* ------------------------------------------------------------------------- *)
(* A 4-colouring gives a tri-colouring, also of a near-triangulation.        *)
(* ------------------------------------------------------------------------- *)

let TAIT = new_definition
 `TAIT a b = if a + b = 1 \/ a + b = 5 then -- &1
             else if a + b = 3 then &1 else &0:int`;;

let TAIT_SYM = prove
 (`!a b. TAIT a b = TAIT b a`,
  REWRITE_TAC[TAIT; ADD_SYM]);;

let TAIT_COLOUR = prove
 (`!a b. COLOUR (TAIT a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TAIT; COLOUR] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[]);;

let TAIT_DIFF = prove
 (`!a. a < 4 ==> !b. b < 4 ==> !c. c < 4 ==>
       ~(a = b) /\ ~(b = c) /\ ~(c = a) ==> ~(TAIT a b = TAIT b c)`,
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[TAIT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN CONV_TAC INT_REDUCE_CONV);;

let COLOURING_TRICOLOURING = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) out c.
     ROTATION G /\ COLOURING G c
     ==> TRICOLOURING G out (\u v. TAIT (c u) (c v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[COLOURING] THEN STRIP_TAC THEN
  REWRITE_TAC[TRICOLOURING; TRICOLOURING_MODULO; TAIT_COLOUR] THEN
  CONJ_TAC THENL [MESON_TAC[TAIT_SYM]; ALL_TAC] THEN
  REWRITE_TAC[TRI] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(c:A->num) u < 4 /\ c v < 4 /\ c w < 4 /\
    ~(c u = c v) /\ ~(c v = c w) /\ ~(c w = c u)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ASM_SIMP_TAC[TAIT_DIFF]]);;

(* ------------------------------------------------------------------------- *)
(* The parts of T: with an end in K, where the projection is one to one, and *)
(* the rest.                                                                 *)
(* ------------------------------------------------------------------------- *)

let FREE_VERT = prove
 (`!C. MEM C GOOD
       ==> !u. u IN VERT (FREE C) <=> u IN RING C \/ u IN INNER C`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP GOOD_FREE) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  REWRITE_TAC[FREE; VERT; RING; INNER; IN_ELIM_THM] THEN ARITH_TAC);;

let RING_INNER = prove
 (`!C u. ~(u IN RING C /\ u IN INNER C)`,
  REWRITE_TAC[RING; INNER; IN_ELIM_THM] THEN ARITH_TAC);;

let WITHOUT_FACTS = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f.
     (!x. x IN VERT (WITHOUT C G f) <=>
          x IN VERT G /\ ~(x IN IMAGE f (INNER C))) /\
     (ROTATION G
      ==> !x y. ADJ (WITHOUT C G f) x y <=>
                ADJ G x y /\ ~(x IN IMAGE f (INNER C)) /\
                ~(y IN IMAGE f (INNER C)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[WITHOUT; SUB; VERT; ADJ] THEN
  REWRITE_TAC[GSYM VERT; GSYM ADJ] THEN CONJ_TAC THENL
   [SET_TAC[]; REWRITE_TAC[IN_DIFF] THEN MESON_TAC[ROTATION_ADJ]]);;

let PROJ_INNER = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u.
     PROJECTION C G f g /\ u IN VERT (FREE C)
     ==> (g u IN IMAGE f (INNER C) <=> u IN INNER C)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PROJECTION] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[]);;

let PROJ_ONTO = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g x y.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\ ADJ G x y /\
     (x IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C))
     ==> ?u v. ADJ (FREE C) u v /\ x = g u /\ y = g v`,
  REPEAT GEN_TAC THEN DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `x:A`; `y:A`]
    TRIANGULATION_TRI) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [PROJECTION]) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`; `NEXT G (y:A) x`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
    (X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `v:num`] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TRIANGLE]) THEN
  REWRITE_TAC[TRI] THEN ASM_MESON_TAC[GOOD_FREE]);;

let PROJ_UNIQUE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u v u' v'.
     MEM C GOOD /\ PROJECTION C G f g /\ ADJ (FREE C) u v /\
     ADJ (FREE C) u' v' /\ (u IN INNER C \/ v IN INNER C) /\
     g u = g u' /\ g v = g v'
     ==> u = u' /\ v = v'`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SUBGOAL_THEN `!u v. ADJ (FREE C) u v ==> ADJ (FREE C) v u` ASSUME_TAC THENL
   [ASM_MESON_TAC[GOOD_FREE]; ALL_TAC] THEN
  REWRITE_TAC[PROJECTION] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o el 4 o CONJUNCTS) MP_TAC) THEN
  ASM_MESON_TAC[]);;

let DISTINCT3 = new_definition
 `DISTINCT3 (a:int) b c <=> ~(a = b) /\ ~(b = c) /\ ~(c = a)`;;

let TRICOLOURING_EXPAND = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) out k.
     TRICOLOURING G out k <=>
     (!u v. ADJ G u v ==> k u v = k v u) /\
     (!u v. ADJ G u v ==> COLOUR (k u v)) /\
     (!u v w. TRI G u v w /\ ~((u,v) IN out)
              ==> DISTINCT3 (k u v) (k v w) (k w u))`,
  REWRITE_TAC[TRICOLOURING; TRICOLOURING_MODULO; DISTINCT3]);;

let TRIANGLE_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) out u v w.
     (!x y. ADJ G x y ==> ADJ G y x) /\ TRIANGLE G out u v w
     ==> ADJ G u v /\ ADJ G v w /\ ADJ G w u`,
  REWRITE_TAC[TRIANGLE; TRI] THEN MESON_TAC[]);;

let TRIANGLE_DISTINCT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) out k u v w.
     (!x y. ADJ G x y ==> ADJ G y x) /\ TRICOLOURING G out k /\
     TRIANGLE G out u v w
     ==> DISTINCT3 (k u v) (k v w) (k w u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ADJ G (u:A) v /\ ADJ G v w /\ ADJ G w u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGLE_ADJ]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [TRICOLOURING_EXPAND]) THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [TRIANGLE]) THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `DISTINCT3 (k (w:A) (v:A)) (k v (u:A)) (k u w)` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(k:A->A->int) w v = k v w /\ k v u = k u v /\ k u w = k w u`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DISTINCT3] THEN MESON_TAC[]);;

(* a tri-colouring of T from one of the free completion and one of the rest *)

let COMBINE = new_definition
 `COMBINE C f g (k3:num->num->int) (k2:A->A->int) x y =
    if x IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C)
    then @c. ?u v. ADJ (FREE C) u v /\ x = g u /\ y = g v /\ c = k3 u v
    else k2 x y`;;

let COMBINE_FREE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g k2 k3 u v.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\
     (!u v. ADJ (WITHOUT C G f) u v ==> k2 u v = k2 v u) /\
     (!u v. ADJ (FREE C) u v ==> k3 u v = k3 v u) /\
     (!i. i < RING_SIZE C
          ==> k2 (g (i + 1)) (g (RING_NEXT C i)) = k3 (i + 1) (RING_NEXT C i))
     /\ ADJ (FREE C) u v
     ==> COMBINE C f g k3 k2 (g u) (g v) = k3 u v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u IN VERT (FREE C) /\ v IN VERT (FREE C)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[GOOD_FREE]; ALL_TAC] THEN
  SUBGOAL_THEN `((g:num->A) u IN IMAGE f (INNER C) <=> u IN INNER C) /\
                (g v IN IMAGE f (INNER C) <=> v IN INNER C)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PROJ_INNER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[COMBINE] THEN COND_CASES_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `c:int` THEN
    REWRITE_TAC[] THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `u':num` (X_CHOOSE_THEN `v':num`
        STRIP_ASSUME_TAC)) THEN
      MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
        `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
        `u:num`; `v:num`; `u':num`; `v':num`] PROJ_UNIQUE) THEN
      ASM_MESON_TAC[];
      DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`u:num`; `v:num`] THEN
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
    SUBGOAL_THEN `u IN RING C /\ v IN RING C` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FREE_VERT]; ALL_TAC] THEN
    SUBGOAL_THEN `ADJ (WITHOUT C G f) ((g:num->A) u) (g v)` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
        `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`] WITHOUT_FACTS) THEN
      SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
        ADJ G ((g:num->A) u) (g v)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [ASM_MESON_TAC[TRIANGULATION; PLANE]; ALL_TAC] THEN
        FIRST_X_ASSUM(MP_TAC o el 2 o CONJUNCTS o
          GEN_REWRITE_RULE I [PROJECTION]) THEN ASM_SIMP_TAC[];
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(SPEC `C:num#(num#num)list#(num list)list` GOOD_FREE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:num`; `v:num`] o el 3 o CONJUNCTS) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` (CONJUNCTS_THEN2 ASSUME_TAC
      (DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)))) THEN
    ASM_MESON_TAC[]]);;

let COMBINE_TRICOLOURING = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g out k2 k3.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\
     (!u v w. TRI (WITHOUT C G f) u v w /\ ~((u,v) IN out) <=>
              TRI G u v w /\ u IN VERT (WITHOUT C G f) /\
              v IN VERT (WITHOUT C G f) /\ w IN VERT (WITHOUT C G f)) /\
     TRICOLOURING (WITHOUT C G f) out k2 /\
     TRICOLOURING (FREE C) (OUTER C) k3 /\
     (!i. i < RING_SIZE C
          ==> k2 (g (i + 1)) (g (RING_NEXT C i)) = k3 (i + 1) (RING_NEXT C i))
     ==> TRICOLOURING G {} (COMBINE C f g k3 k2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULATION; PLANE]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v. ADJ (FREE C) u v ==> ADJ (FREE C) v u` ASSUME_TAC THENL
   [ASM_MESON_TAC[GOOD_FREE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`] WITHOUT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`WITHOUT C (G:(A->bool)#(A->A->bool)#(A->A->A)) f`;
    `out:A#A->bool`; `k2:A->A->int`] TRICOLOURING_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`FREE C`; `OUTER C`; `k3:num->num->int`]
    TRICOLOURING_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u v. ADJ (FREE C) u v
     ==> COMBINE C f g k3 k2 (g u:A) (g v) = k3 u v` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC COMBINE_FREE THEN
    EXISTS_TAC `G:(A->bool)#(A->A->bool)#(A->A->A)` THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. ~(x IN IMAGE f (INNER C)) /\ ~(y IN IMAGE f (INNER C))
     ==> COMBINE C f g k3 k2 x y = k2 x y` ASSUME_TAC THENL
   [SIMP_TAC[COMBINE]; ALL_TAC] THEN
  REWRITE_TAC[TRICOLOURING_EXPAND; NOT_IN_EMPTY] THEN
  MATCH_MP_TAC(MESON[]
   `(!x:A y:A. P x y ==> Q x y /\ R x y) /\ (!x:A y:A z:A. S x y z)
    ==> (!x:A y:A. P x y ==> Q x y) /\ (!x:A y:A. P x y ==> R x y) /\
        (!x:A y:A z:A. S x y z)`) THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C)` THENL
     [MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
        `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
        `x:A`; `y:A`] PROJ_ONTO) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
        STRIP_ASSUME_TAC)) THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
      ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:A) IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C) \/
                   z IN IMAGE f (INNER C)` THENL
     [FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`; `z:A`] o last o CONJUNCTS o
        GEN_REWRITE_RULE I [PROJECTION]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
        (X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC))) THEN
      MP_TAC(ISPECL [`FREE C`; `OUTER C`; `u:num`; `v:num`; `w:num`]
        TRIANGLE_ADJ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `COMBINE C f g k3 k2 (g u:A) (g v) = k3 u v /\
        COMBINE C f g k3 k2 (g v:A) (g w) = k3 v w /\
        COMBINE C f g k3 k2 (g w:A) (g u) = k3 w u`
       (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC TRIANGLE_DISTINCT THEN
      MAP_EVERY EXISTS_TAC [`FREE C`; `OUTER C`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
      SUBGOAL_THEN `COMBINE C f g k3 k2 x y = k2 (x:A) (y:A) /\
        COMBINE C f g k3 k2 y z = k2 y (z:A) /\
        COMBINE C f g k3 k2 z x = k2 z x`
       (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(x:A) IN VERT G /\ y IN VERT G /\ z IN VERT G`
      STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TRI]) THEN
        ASM_MESON_TAC[ROTATION_ADJ]; ASM_SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* A tri-colouring of T modulo the image of X, on the rest and on the free   *)
(* completion.                                                               *)
(* ------------------------------------------------------------------------- *)

let IMAGE_EDGES_FREE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X.
     MEM C GOOD /\ PROJECTION C G f g /\
     SPARSE (FREE C) (OUTER C) X
     ==> (!u v. X u v
                ==> ADJ (FREE C) u v /\ (u IN INNER C \/ v IN INNER C)) /\
         (!u v. ADJ (FREE C) u v
                ==> (IMAGE_EDGES g X (g u) (g v) <=> X u v))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [SPARSE]) THEN
    DISCH_TAC THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN STRIP_TAC THEN
    MP_TAC(SPEC `C:num#(num#num)list#(num list)list` GOOD_FREE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2) THEN
    SUBGOAL_THEN `ADJ (FREE C) u v /\ u IN RING C /\ v IN RING C` MP_TAC THENL
     [ASM_MESON_TAC[FREE_VERT]; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:num`; `v:num`] o check (fun th ->
      free_in `RING C` (concl th) && is_forall(concl th) &&
      can (find_term is_disj) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `i:num`
      (CONJUNCTS_THEN2 ASSUME_TAC
        (DISJ_CASES_THEN (CONJUNCTS_THEN SUBST_ALL_TAC)))) THEN
    ASM_MESON_TAC[];
    STRIP_TAC THEN REPEAT STRIP_TAC THEN REWRITE_TAC[IMAGE_EDGES] THEN
    EQ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    DISCH_THEN(X_CHOOSE_THEN `u':num` (X_CHOOSE_THEN `v':num`
      STRIP_ASSUME_TAC)) THEN
    MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
      `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
      `u':num`; `v':num`; `u:num`; `v:num`] PROJ_UNIQUE) THEN
    ASM_MESON_TAC[]]);;

let TRI_ROTATE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w. TRI G u v w ==> TRI G v w u`,
  REWRITE_TAC[TRI] THEN MESON_TAC[]);;

let TRIANGLE_SPARSE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) out X u v w.
     SPARSE G out X /\ TRIANGLE G out u v w /\ X u v ==> ~X v w /\ ~X w u`,
  REWRITE_TAC[SPARSE; TRIANGLE] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
    (CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC)) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `TRI G (v:A) u w /\ X v u` MP_TAC THENL
   [ASM_MESON_TAC[TRI_ROTATE]; ASM_MESON_TAC[]]);;

let TRIANGLE_MODULO = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) out X k u v w.
     (!x y. ADJ G x y ==> ADJ G y x) /\ SPARSE G out X /\
     TRICOLOURING_MODULO G out X k /\ TRIANGLE G out u v w
     ==> (~X u v /\ ~X v w /\ ~X w u
          ==> DISTINCT3 (k u v) (k v w) (k w u)) /\
         (X u v ==> k v w = k w u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ADJ G (u:A) v /\ ADJ G v w /\ ADJ G w u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGLE_ADJ]; ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    ASSUME_TAC) o GEN_REWRITE_RULE I [TRICOLOURING_MODULO]) THEN
  SUBGOAL_THEN `(k:A->A->int) w v = k v w /\ k v u = k u v /\ k u w = k w u`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [SPARSE]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((X:A->A->bool) w v <=> X v w) /\ (X v u <=> X u v) /\
                (X u w <=> X w u)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o GEN_REWRITE_RULE I [TRIANGLE]) THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `v:A`; `w:A`]) THEN
    ASM_REWRITE_TAC[DISTINCT3]; ALL_TAC] THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(fun th -> if not(free_in `k:A->A->int` (concl th)) ||
      not(free_in `TRI (G:(A->bool)#(A->A->bool)#(A->A->A))` (concl th))
    then failwith "" else
    MP_TAC(SPECL [`v:A`; `u:A`; `w:A`] th) THEN
    MP_TAC(SPECL [`w:A`; `v:A`; `u:A`] th)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [STRIP_TAC THEN REWRITE_TAC[DISTINCT3] THEN
    UNDISCH_TAC `~X v w /\ ~X u v /\ ~X (w:A) (u:A)
      ==> ~(k v w:int = k u v) /\ ~(k u v = k w u) /\ ~(k w u = k v w)` THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_TAC THEN
    SUBGOAL_THEN `TRI G (v:A) u w` ASSUME_TAC THENL
     [ASM_MESON_TAC[TRI_ROTATE]; ALL_TAC] THEN
    SUBGOAL_THEN `~((v:A,u:A) IN out)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(X:A->A->bool) u v` THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `TRI G (v:A) u w` o concl) o
      check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

let IMAGE_SPARSE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\
     SPARSE (FREE C) (OUTER C) X
     ==> SPARSE G {} (IMAGE_EDGES g X)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`; `X:num->num->bool`]
    IMAGE_EDGES_FREE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u v. ADJ (FREE C) u v ==> ADJ (FREE C) v u` ASSUME_TAC THENL
   [ASM_MESON_TAC[GOOD_FREE]; ALL_TAC] THEN
  REWRITE_TAC[SPARSE; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[IMAGE_EDGES] THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
      STRIP_ASSUME_TAC)) THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [PROJECTION]) THEN ASM_SIMP_TAC[];
      MAP_EVERY EXISTS_TAC [`v:num`; `u:num`] THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[SPARSE]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:A) IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C)`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IMAGE_EDGES]) THEN
      ASM_MESON_TAC[PROJ_INNER; GOOD_FREE]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`; `z:A`] o last o CONJUNCTS o
      GEN_REWRITE_RULE I [PROJECTION]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num`
      (X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [`FREE C`; `OUTER C`; `u:num`; `v:num`; `w:num`]
      TRIANGLE_ADJ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`FREE C`; `OUTER C`; `X:num->num->bool`; `u:num`; `v:num`;
      `w:num`] TRIANGLE_SPARSE) THEN
    UNDISCH_TAC `IMAGE_EDGES g X (x:A) y` THEN ASM_SIMP_TAC[]]);;

(* the two restrictions *)

let MODULO_FREE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X k.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\
     SPARSE (FREE C) (OUTER C) X /\
     TRICOLOURING_MODULO G {} (IMAGE_EDGES g X) k
     ==> TRICOLOURING_MODULO (FREE C) (OUTER C) X (\u v. k (g u) (g v))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`; `X:num->num->bool`]
    IMAGE_EDGES_FREE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`; `X:num->num->bool`]
    IMAGE_SPARSE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x y:A. ADJ G x y ==> ADJ G y x` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULATION; PLANE; ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v. ADJ (FREE C) u v ==> ADJ G (g u:A) (g v)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [PROJECTION]) THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TRICOLOURING_MODULO]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  REWRITE_TAC[TRICOLOURING_MODULO] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `v:num`; `w:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ADJ (FREE C) u v /\ ADJ (FREE C) v w /\ ADJ (FREE C) w u`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[TRI]; ALL_TAC] THEN
  MP_TAC(ISPECL [rsG; `{}:A#A->bool`; `IMAGE_EDGES (g:num->A) X`;
    `k:A->A->int`; `(g:num->A) u`; `(g:num->A) v`; `(g:num->A) w`]
    TRIANGLE_MODULO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o el 5 o CONJUNCTS o
      GEN_REWRITE_RULE I [PROJECTION]) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[TRIANGLE];
    SUBGOAL_THEN `(IMAGE_EDGES g X (g u:A) (g v) <=> X u v) /\
      (IMAGE_EDGES g X (g v:A) (g w) <=> X v w) /\
      (IMAGE_EDGES g X (g w:A) (g u) <=> X w u)`
     (fun th -> REWRITE_TAC[th; DISTINCT3]) THEN ASM_SIMP_TAC[]]);;

let MODULO_WITHOUT = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X k out.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\
     SPARSE (FREE C) (OUTER C) X /\
     TRICOLOURING_MODULO G {} (IMAGE_EDGES g X) k /\
     (!u v w. TRI (WITHOUT C G f) u v w /\ ~((u,v) IN out) <=>
              TRI G u v w /\ u IN VERT (WITHOUT C G f) /\
              v IN VERT (WITHOUT C G f) /\ w IN VERT (WITHOUT C G f))
     ==> TRICOLOURING (WITHOUT C G f) out k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`; `X:num->num->bool`]
    IMAGE_EDGES_FREE) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`] WITHOUT_FACTS) THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[TRIANGULATION; PLANE]; STRIP_TAC] THEN
  SUBGOAL_THEN `!x y:A. IMAGE_EDGES g X x y
     ==> x IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C)` ASSUME_TAC THENL
   [REWRITE_TAC[IMAGE_EDGES] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[PROJ_INNER; GOOD_FREE]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [TRICOLOURING_MODULO]) THEN
  ASM_REWRITE_TAC[TRICOLOURING_EXPAND] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN STRIP_TAC THEN
  REWRITE_TAC[DISTINCT3] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`; `z:A`] o
    check (free_in `TRI (G:(A->bool)#(A->A->bool)#(A->A->A))` o concl)) THEN
  ASM_REWRITE_TAC[NOT_IN_EMPTY] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lifts.                                                                    *)
(* ------------------------------------------------------------------------- *)

let RING_DART_ADJ = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g i.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\ i < RING_SIZE C
     ==> ADJ (WITHOUT C G f) (g (i + 1)) (g (RING_NEXT C i))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`] WITHOUT_FACTS) THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))`
    (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[TRIANGULATION; PLANE]; STRIP_TAC] THEN
  MP_TAC(SPEC rsC GOOD_FREE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o el 2 o CONJUNCTS o
      GEN_REWRITE_RULE I [PROJECTION]) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i + 1 IN RING C` ASSUME_TAC THENL
   [REWRITE_TAC[RING; IN_ELIM_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN ASM_MESON_TAC[PROJ_INNER; FREE_VERT; RING_INNER]);;

let LIFT_IN = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g out k.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\
     TRICOLOURING (WITHOUT C G f) out k
     ==> (\i. if i < RING_SIZE C then k (g (i + 1)) (g (RING_NEXT C i))
              else &0)
         IN LIFTS (RING_SIZE C) (RING_DART C g) (WITHOUT C G f) out`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFTS; IN_ELIM_THM; RING_COLOURINGS] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [TRICOLOURING_EXPAND]) THEN
    DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC RING_DART_ADJ THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `k:A->A->int` THEN ASM_SIMP_TAC[RING_DART]]);;

let WITHOUT_SIZE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f.
     MEM C GOOD /\ TRIANGULATION G /\ APPEARS C G f
     ==> SIZE (WITHOUT C G f) < SIZE G`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULATION; PLANE]; ALL_TAC] THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`] WITHOUT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[SIZE] THEN
  MATCH_MP_TAC(ARITH_RULE `a < b /\ c <= d ==> 2 * a + c < 2 * b + d`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[ROTATION]] THEN
    REWRITE_TAC[PSUBSET_ALT; SUBSET] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `RING_SIZE C + 1 IN INNER C` ASSUME_TAC THENL
     [MP_TAC(SPEC rsC GOOD_FREE) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      REWRITE_TAC[INNER; IN_ELIM_THM] THEN ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `(f:num->A) (RING_SIZE C + 1)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o el 1 o CONJUNCTS o
        GEN_REWRITE_RULE I [APPEARS]) THEN ASM_SIMP_TAC[];
      REWRITE_TAC[DE_MORGAN_THM] THEN DISJ2_TAC THEN
      MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[ROTATION_FINITE_DARTS] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_DARTS] THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* (3.7), which is (2.2): no good configuration appears in a minimal         *)
(* counterexample.                                                           *)
(* ------------------------------------------------------------------------- *)

let LIFTS_CRITICAL = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g out.
     MEM C GOOD /\ TRIANGULATION G /\ PROJECTION C G f g /\ ~COLOURABLE G /\
     NEAR_TRIANGULATION (WITHOUT C G f) out /\
     WRAPS (RING_SIZE C) (RING_DART C g) (WITHOUT C G f) out /\
     (!u v w. TRI (WITHOUT C G f) u v w /\ ~((u,v) IN out) <=>
              TRI G u v w /\ u IN VERT (WITHOUT C G f) /\
              v IN VERT (WITHOUT C G f) /\ w IN VERT (WITHOUT C G f))
     ==> LIFTS (RING_SIZE C) (RING_DART C g) (WITHOUT C G f) out
         SUBSET CRITICAL C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`RING_SIZE C`; `RING_DART C (g:num->A)`;
    `WITHOUT C (G:(A->bool)#(A->A->bool)#(A->A->A)) f`; `out:A#A->bool`]
    RSST_3_1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[CRITICAL; MAX_CONSISTENT] THEN
  MATCH_MP_TAC(SET_RULE `P s ==> s SUBSET UNIONS {t:B->bool | P t}`) THEN
  ASM_REWRITE_TAC[SUBSET; IN_DIFF] THEN X_GEN_TAC `c:num->int` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[CONSISTENT; SUBSET]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [LIFTS]) THEN
  REWRITE_TAC[RESTRICTIONS; IN_ELIM_THM; RING_DART] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `k2:A->A->int` STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `k3:num->num->int` STRIP_ASSUME_TAC o CONJUNCT2)
  THEN
  MP_TAC(ISPEC rsG RSST_2_4) THEN ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `COMBINE C f g k3 (k2:A->A->int)`) THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC COMBINE_TRICOLOURING THEN EXISTS_TAC `out:A#A->bool` THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[TRICOLOURING]; ASM_MESON_TAC[]]);;

let RSST_3_7 = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f.
     MINIMAL_COUNTEREXAMPLE G /\ MEM C GOOD ==> ~APPEARS C G f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC rsG RSST_2_1) THEN
  ASM_REWRITE_TAC[INTERNALLY_6_CONNECTED] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`] RSST_3_3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `g:num->A`) THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`] RSST_3_4) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `out:A#A->bool` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [MINIMAL_COUNTEREXAMPLE]) THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`; `out:A#A->bool`]
    LIFTS_CRITICAL) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC rsC RSST_3_2) THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [REWRITE_TAC[D_REDUCIBLE] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `COLOURABLE (WITHOUT C (G:(A->bool)#(A->A->bool)#(A->A->A)) f)`
    MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
       [ASM_MESON_TAC[NEAR_TRIANGULATION];
        MATCH_MP_TAC WITHOUT_SIZE THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    REWRITE_TAC[COLOURABLE] THEN
    DISCH_THEN(X_CHOOSE_TAC `col:A->num`) THEN
    MP_TAC(ISPECL [`WITHOUT C (G:(A->bool)#(A->A->bool)#(A->A->A)) f`;
      `out:A#A->bool`; `col:A->num`] COLOURING_TRICOLOURING) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[NEAR_TRIANGULATION; PLANE]; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`; `out:A#A->bool`;
      `\u v:A. TAIT (col u) (col v)`] LIFT_IN) THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    REWRITE_TAC[CONTRACT] THEN STRIP_TAC] THEN
  ABBREV_TAC `X = EDGE_SET (THICK C)` THEN
  SUBGOAL_THEN `?k:A->A->int. TRICOLOURING_MODULO G {} (IMAGE_EDGES g X) k`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC RSST_2_5 THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC IMAGE_SPARSE THEN
      MAP_EVERY EXISTS_TAC [rsC; `f:num->A`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IMAGE_EDGES] THEN
      SUBGOAL_THEN `?u v. (X:num->num->bool) u v` MP_TAC THENL
       [EXPAND_TAC "X" THEN REWRITE_TAC[EDGE_SET] THEN
        MP_TAC(ISPEC `THICK C` list_CASES) THEN ASM_REWRITE_TAC[] THEN
        STRIP_TAC THEN MAP_EVERY EXISTS_TAC
         [`FST (h:num#num)`; `SND (h:num#num)`] THEN
        ASM_REWRITE_TAC[MEM; PAIR]; MESON_TAC[]];
      DISCH_THEN(X_CHOOSE_THEN `c:A list` STRIP_ASSUME_TAC) THEN
      MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`; `THICK C`; `c:A list`]
        RSST_3_5) THEN
      ASM_REWRITE_TAC[LE_REFL] THEN DISCH_TAC THEN
      MP_TAC(SPEC rsC RSST_3_6) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `TRICOLOURING (WITHOUT C G f) out (k:A->A->int)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MODULO_WITHOUT THEN
    MAP_EVERY EXISTS_TAC [`g:num->A`; `X:num->num->bool`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [rsC; rsG; `f:num->A`; `g:num->A`; `out:A#A->bool`;
    `k:A->A->int`] LIFT_IN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `c = \i. if i < RING_SIZE C
    then (k:A->A->int) (g (i + 1)) (g (RING_NEXT C i)) else &0` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `c IN RESTRICTIONS C X` MP_TAC THENL
   [REWRITE_TAC[RESTRICTIONS; IN_ELIM_THM] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [LIFTS]) THEN
      SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
    EXISTS_TAC `\u v. (k:A->A->int) (g (u:num)) (g v)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC MODULO_FREE THEN
      MAP_EVERY EXISTS_TAC [rsG; `f:num->A`] THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "c" THEN SIMP_TAC[]];
    ASM SET_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* (2.3) from (4.2) and (4.4): some charge is positive (4.3).                *)
(* ------------------------------------------------------------------------- *)

let RSST_2_3 = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     INTERNALLY_6_CONNECTED G /\ 5 <= CARD (VERT G)
     ==> ?C f. MEM C GOOD /\ APPEARS C G f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?w:A. w IN VERT G /\ &0 < CHARGE G w` STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [rsG; `w:A`] RSST_4_4) THEN ASM_REWRITE_TAC[] THEN
    MESON_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
    GEN_REWRITE_RULE I [INTERNALLY_6_CONNECTED]) THEN DISCH_TAC THEN
  MP_TAC(ISPEC rsG RSST_4_2) THEN ASM_REWRITE_TAC[] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
  REWRITE_TAC[NOT_EXISTS_THM; TAUT `~(p /\ q) <=> p ==> ~q`; INT_NOT_LT] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`CHARGE (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `(\w. &0):A->int`; `VERT (G:(A->bool)#(A->A->bool)#(A->A->A))`]
    ISUM_LE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TRIANGULATION; PLANE; ROTATION];
    REWRITE_TAC[ISUM_0] THEN INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The four colour theorem, for plane graphs as defined in rsst.ml.          *)
(* ------------------------------------------------------------------------- *)

let FOUR_COLOUR_THEOREM = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). PLANE G ==> COLOURABLE G`,
  SUBGOAL_THEN
   `!n (G:(A->bool)#(A->A->bool)#(A->A->A)).
      SIZE G = n ==> PLANE G ==> COLOURABLE G`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC rsG THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `COLOURABLE (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `MINIMAL_COUNTEREXAMPLE (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MINIMAL_COUNTEREXAMPLE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC rsG RSST_2_1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP RSST_2_3) THEN ASM_MESON_TAC[RSST_3_7]);;

type_invention_error := false;;

(* what is still to be proved *)

let rsst_status() =
  do_list (fun (n,_) -> print_string (n ^ "\n")) (rev !rsst_unproved);;
