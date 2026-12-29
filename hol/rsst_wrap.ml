(* ========================================================================= *)
(* RSST (3.4): T without K is a near-triangulation, and the ring wraps       *)
(* around it.                                                                *)
(* ========================================================================= *)

needs "rsst_project.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* K is connected: every vertex but the first has an earlier neighbour.      *)
(* ------------------------------------------------------------------------- *)

let CHAINED_ROWS = define
 `(CHAINED_ROWS r k [] <=> T) /\
  (CHAINED_ROWS r k (CONS l t) <=>
     (if k <= r + 1 then T else EX (\x. if r < x then x < k else F) l) /\
     CHAINED_ROWS r (k + 1) t)`;;

let CHAINED = new_definition
 `CHAINED (C:num#(num#num)list#(num list)list) <=>
    CHAINED_ROWS (FST C) 1 (SND (SND C))`;;

let GOOD_CHAINED_OK =
  let ex = prove
   (`(EX (P:B->bool) [] <=> F) /\
     (EX P (CONS h t) <=> if P h then T else EX P t)`,
    REWRITE_TAC[EX] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[])
  and rows = prove
   (`(CHAINED_ROWS r k [] <=> T) /\
     (CHAINED_ROWS r k (CONS l t) <=>
        if (if k <= r + 1 then T else EX (\x. if r < x then x < k else F) l)
        then CHAINED_ROWS r (k + 1) t else F)`,
    REWRITE_TAC[CHAINED_ROWS] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[]) in
  let cs = good_compset() in
  Compute.add_thms (CHAINED :: CONJUNCTS ex @ CONJUNCTS rows) cs;
  let conv = Compute.WEAK_CBV_CONV cs in
  good_all `CHAINED`
    (map (fun c -> EQT_ELIM(conv (mk_comb(`CHAINED`,c))))
         rsst_configurations);;

let CHAINED_ROWS_EL = prove
 (`!r l k. CHAINED_ROWS r k l
     ==> !i. i < LENGTH l /\ r + 1 < k + i
             ==> ?x. MEM x (EL i l) /\ r < x /\ x < k + i`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[CHAINED_ROWS; LENGTH; CONJUNCT1 LT] THEN
  GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; ADD_CLAUSES] THENL
   [STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[GSYM NOT_LT] THEN REWRITE_TAC[GSYM EX_MEM] THEN
    MESON_TAC[];
    REWRITE_TAC[LT_SUC] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    REWRITE_TAC[ARITH_RULE `(k + 1) + i = SUC(k + i)`] THEN
    ASM_REWRITE_TAC[]]);;

let FIRST_INNER = prove
 (`!C. MEM C GOOD ==> RING_SIZE C + 1 IN INNER C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP GOOD_FREE) THEN
  REWRITE_TAC[INNER; IN_ELIM_THM] THEN ARITH_TAC);;

let INNER_INDUCT = prove
 (`!C P. MEM C GOOD /\ P (RING_SIZE C + 1) /\
         (!u v. u IN INNER C /\ v IN INNER C /\ ADJ (FREE C) u v /\ P u
                ==> P v)
         ==> !u. u IN INNER C ==> P u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `v:num` THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `v = RING_SIZE C + 1` THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_CHAINED_OK) THEN
  REWRITE_TAC[CHAINED; GSYM ROWS; GSYM RING_SIZE] THEN
  DISCH_THEN(MP_TAC o SPEC `v - 1` o MATCH_MP CHAINED_ROWS_EL) THEN
  UNDISCH_TAC `v IN INNER C` THEN REWRITE_TAC[INNER; IN_ELIM_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `1 + v - 1 = v` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM ROW] THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `x:num` THEN
  SUBGOAL_THEN `x IN INNER C /\ v IN INNER C` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[INNER; IN_ELIM_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ (FREE C) v x` ASSUME_TAC THENL
   [SUBGOAL_THEN `1 <= v` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[ADJ_FREE; ROW]]; ASM_SIMP_TAC[]] THEN
  MP_TAC(SPEC `C:num#(num#num)list#(num list)list` FREE_SYM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`v:num`; `x:num`]) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A projection has the same orientation everywhere.                         *)
(* ------------------------------------------------------------------------- *)

let [PROJ_INNER; PROJ_VERT; PROJ_ADJ; PROJ_INJ; PROJ_INJ2] =
  let clause s = GEN_ALL(prove
   (mk_imp(`PROJECTION C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g`,s),
    REWRITE_TAC[PROJECTION] THEN STRIP_TAC THEN FIRST_ASSUM ACCEPT_TAC)) in
  map clause
   [`!u. u IN INNER C ==> (g:num->A) u = f u`;
    `!u. u IN VERT (FREE C)
         ==> (g:num->A) u IN VERT (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `!u v. ADJ (FREE C) u v
           ==> ADJ (G:(A->bool)#(A->A->bool)#(A->A->A)) (g u) (g v)`;
    `!u v. u IN VERT (FREE C) /\ v IN INNER C /\ (g:num->A) u = g v
           ==> u = v`;
    `!u v u' v'. ADJ (FREE C) u v /\ ADJ (FREE C) u' v' /\ u IN INNER C /\
                 (g:num->A) u = g u' /\ g v = g v' ==> u = u' /\ v = v'`];;

let ORIENTED = new_definition
 `ORIENTED C (G:(A->bool)#(A->A->bool)#(A->A->A)) g <=>
    !u v w. TRI (FREE C) u v w /\ ~((u,v) IN OUTER C)
            ==> TRI G (g u) (g v) (g w)`;;

let TURNS = new_definition
 `TURNS C (G:(A->bool)#(A->A->bool)#(A->A->A)) g u x <=>
    g (NEXT (FREE C) u x) = NEXT G (g u) (g x)`;;

(* the triangle at the dart (u,x), u in K *)

let TURNS_EITHER = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u x.
     MEM C GOOD /\ PROJECTION C G f g /\ u IN INNER C /\ ADJ (FREE C) u x
     ==> TRI G (g x) (g u) (g (NEXT (FREE C) u x)) \/
         TRI G (g (NEXT (FREE C) u x)) (g u) (g x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `TRI (FREE C) x u (NEXT (FREE C) u x)` ASSUME_TAC THENL
   [MATCH_MP_TAC INNER_CORNER THEN ASM_MESON_TAC[FREE_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `~((x,u) IN OUTER C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_TRIANGLES]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o el 5 o CONJUNCTS o
    GEN_REWRITE_RULE I [PROJECTION]) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:num`; `u:num`; `NEXT (FREE C) u x`]) THEN
  ASM_REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY]);;

let TURNS_AROUND = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u x y.
     MEM C GOOD /\ TRIANGULAR G /\ PROJECTION C G f g /\ u IN INNER C /\
     ADJ (FREE C) u x /\ TURNS C G g u x /\ ADJ (FREE C) u y
     ==> TURNS C G g u y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
                ROTATION (FREE C)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR; GOOD_RIGID]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `u:num` o MATCH_MP (REWRITE_RULE
    [IMP_CONJ; RIGHT_FORALL_IMP_THM] ROTATION_AT)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `{x | ADJ (FREE C) u x /\
                     TURNS C (G:(A->bool)#(A->A->bool)#(A->A->A)) g u x} =
                {x | ADJ (FREE C) u x}` MP_TAC THENL
   [ALL_TAC; ASM SET_TAC[]] THEN
  FIRST_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
    GEN_REWRITE_RULE I [CYCLE_CLOSED]) THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM SET_TAC[]; REWRITE_TAC[IN_ELIM_THM]] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[TURNS] THEN STRIP_TAC THEN
  ABBREV_TAC `b = NEXT (FREE C) u a` THEN
  SUBGOAL_THEN `ADJ (FREE C) u b` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`; `u:num`;
    `b:num`] TURNS_EITHER) THEN
  ASM_REWRITE_TAC[TRI] THEN STRIP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `NEXT (FREE C) u b = a` ASSUME_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`NEXT (FREE C) u`; `{v | ADJ (FREE C) u v}`; `a:num`;
      `b:num`] CYCLE_TWO) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `CARD:(num->bool)->num`) THEN
    REWRITE_TAC[GSYM DEG] THEN
    SUBGOAL_THEN `3 <= DEG (FREE C) u /\ CARD {a,b:num} <= 2` MP_TAC THENL
     [CONJ_TAC THENL
       [ASM_MESON_TAC[GOOD_RIGID; FREE_CASES];
        SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN ARITH_TAC];
      ARITH_TAC]] THEN
  SUBGOAL_THEN `(g:num->A) (NEXT (FREE C) u b) = g a` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
      `(g:num->A) u`] NEXT_INJ) THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_MESON_TAC[ROTATION_ADJ];
      FIRST_X_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
        GEN_REWRITE_RULE I [PROJECTION]) THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[]]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o el 4 o CONJUNCTS o
    GEN_REWRITE_RULE I [PROJECTION]) THEN
  DISCH_THEN(MP_TAC o SPECL
    [`u:num`; `NEXT (FREE C) u b`; `u:num`; `a:num`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ROTATION_ADJ]);;

let ORIENTED_START = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g x.
     MEM C GOOD /\ TRIANGULAR G /\ PROJECTION C G f g /\
     ADJ (FREE C) (RING_SIZE C + 1) x /\ TURNS C G g (RING_SIZE C + 1) x
     ==> ORIENTED C G g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u v. ADJ (FREE C) u v ==> ADJ G ((g:num->A) u) (g v)`
  ASSUME_TAC THENL [ASM_MESON_TAC[PROJ_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. u IN INNER C ==> !y. ADJ (FREE C) u y ==>
        TURNS C (G:(A->bool)#(A->A->bool)#(A->A->A)) g u y` ASSUME_TAC THENL
   [MATCH_MP_TAC(BETA_RULE(SPECL
     [`C:num#(num#num)list#(num list)list`;
      `\u. !y. ADJ (FREE C) u y ==>
        TURNS C (G:(A->bool)#(A->A->bool)#(A->A->A)) g u y`]
      INNER_INDUCT)) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC TURNS_AROUND THEN
      ASM_MESON_TAC[FIRST_INNER]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `TRI (FREE C) v u (NEXT (FREE C) u v)` MP_TAC THENL
     [MATCH_MP_TAC INNER_CORNER THEN ASM_MESON_TAC[FREE_SYM];
      ABBREV_TAC `w = NEXT (FREE C) u v` THEN REWRITE_TAC[TRI] THEN
      STRIP_TAC] THEN
    SUBGOAL_THEN `TRI G ((g:num->A) v) (g u) (g w)` MP_TAC THENL
     [MATCH_MP_TAC TRIANGULAR_TRI THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[TURNS]; REWRITE_TAC[TRI] THEN STRIP_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC TURNS_AROUND THEN
    MAP_EVERY EXISTS_TAC [`f:num->A`; `w:num`] THEN
    ASM_REWRITE_TAC[TURNS] THEN ASM_MESON_TAC[FREE_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b c. b IN INNER C /\ TRI (FREE C) a b c
                        ==> TRI G ((g:num->A) a) (g b) (g c)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[TRI] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM TRI] THEN MATCH_MP_TAC TRIANGULAR_TRI THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[TURNS; FREE_SYM]; ALL_TAC] THEN
  REWRITE_TAC[ORIENTED] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u IN INNER C \/ v IN INNER C \/ w IN INNER C`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_TRIANGLES];
    ASM_MESON_TAC[TRI_CYCLE]; ASM_MESON_TAC[]; ASM_MESON_TAC[TRI_CYCLE]]);;

let ORIENTED_EITHER = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     MEM C GOOD /\ TRIANGULAR G /\ PROJECTION C G f g
     ==> ORIENTED C G g \/ ORIENTED C (MIRROR G) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `RING_SIZE C + 1 IN INNER C` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIRST_INNER]; ALL_TAC] THEN
  SUBGOAL_THEN `?x. ADJ (FREE C) (RING_SIZE C + 1) x` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `3 <= DEG (FREE C) (RING_SIZE C + 1)` MP_TAC THENL
     [ASM_MESON_TAC[GOOD_RIGID; FREE_CASES]; REWRITE_TAC[DEG]] THEN
    ASM_CASES_TAC `{v | ADJ (FREE C) (RING_SIZE C + 1) v} = {}` THENL
     [ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC; ASM SET_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
    `RING_SIZE C + 1`; `x:num`] TURNS_EITHER) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIANGULAR_MIRROR) THEN
  STRIP_TAC THENL
   [DISJ1_TAC; DISJ2_TAC] THEN
  MATCH_MP_TAC ORIENTED_START THEN
  MAP_EVERY EXISTS_TAC [`f:num->A`; `x:num`] THEN
  ASM_SIMP_TAC[PROJECTION_MIRROR; TURNS] THENL
   [ASM_MESON_TAC[TRI]; ALL_TAC] THEN
  SUBGOAL_THEN `TRI (MIRROR G) ((g:num->A) x) (g (RING_SIZE C + 1))
    (g (NEXT (FREE C) (RING_SIZE C + 1) x))` MP_TAC THENL
   [ASM_REWRITE_TAC[]; SIMP_TAC[TRI]]);;

(* ------------------------------------------------------------------------- *)
(* The walk around a vertex of the ring, through K.                          *)
(* ------------------------------------------------------------------------- *)

let RING_WALK = prove
 (`!C i. MEM C GOOD /\ i IN RING C
         ==> ?k. FPOW (NEXT (FREE C) i) (SUC k) (RING_SUCC (RING_SIZE C) i) =
                   RING_PRED (RING_SIZE C) i /\
                 !j. j < k ==> FPOW (NEXT (FREE C) i) (SUC j)
                                 (RING_SUCC (RING_SIZE C) i) IN INNER C`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = RING_SUCC (RING_SIZE C) i` THEN
  ABBREV_TAC `z = RING_PRED (RING_SIZE C) i` THEN
  SUBGOAL_THEN `ROTATION (FREE C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[GOOD_RIGID]; ALL_TAC] THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i:num`] RING_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o el 3 o CONJUNCTS o
    MATCH_MP GOOD_RIGID) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ADJ (FREE C) i a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `NEXT (FREE C) i a IN INNER C` ASSUME_TAC THENL
   [ASM_MESON_TAC[GOOD_RIGID]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. ADJ (FREE C) i (FPOW (NEXT (FREE C) i) j a)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[FPOW] THEN
    ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `?k. FPOW (NEXT (FREE C) i) (SUC k) a IN RING C` MP_TAC THENL
   [SUBGOAL_THEN `?k. FPOW (NEXT (FREE C) i) k (NEXT (FREE C) i a) = z`
    MP_TAC THENL
     [ASM_MESON_TAC[ROTATION; ROTATION_ADJ]; REWRITE_TAC[GSYM FPOW_SUC]] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (is_forall o concl) o
      check (free_in `k:num` o concl)) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FREE_CASES]; DISCH_TAC] THEN
  SUBGOAL_THEN `FPOW (NEXT (FREE C) i) (SUC k) a = a \/
                i = RING_SUCC (RING_SIZE C) (FPOW (NEXT (FREE C) i) (SUC k) a)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_CASES];
    SUBGOAL_THEN `FPOW (NEXT (FREE C) i) k a = z` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [`FREE C`; `i:num`] NEXT_INJ) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FPOW]; ALL_TAC] THEN
    ASM_CASES_TAC `k = 0` THENL
     [ASM_MESON_TAC[FPOW]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k - 1` o check (mentions `INNER C`)) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(k = 0) ==> SUC(k - 1) = k`;
                 ARITH_RULE `~(k = 0) ==> k - 1 < k`] THEN
    ASM_MESON_TAC[FREE_CASES];
    ASM_MESON_TAC[RING_AT]]);;

let RING_WALK_IMAGE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) g i.
     MEM C GOOD /\ TRIANGULAR G /\ ORIENTED C G g /\ i IN RING C /\
     (!u. u IN VERT (FREE C) ==> (g u IN W <=> ~(u IN INNER C)))
     ==> FIRST (\y. y IN W) (NEXT G (g i)) (g (RING_SUCC (RING_SIZE C) i)) =
         g (RING_PRED (RING_SIZE C) i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i:num`]
    RING_WALK) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i:num`] RING_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o el 3 o CONJUNCTS o
    MATCH_MP GOOD_RIGID) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `a = RING_SUCC (RING_SIZE C) i` THEN
  ABBREV_TAC `z = RING_PRED (RING_SIZE C) i` THEN
  SUBGOAL_THEN `ADJ (FREE C) i a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ; GOOD_RIGID]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. ADJ (FREE C) i (FPOW (NEXT (FREE C) i) j a)`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[FPOW] THEN
    ASM_MESON_TAC[ROTATION_ADJ; GOOD_RIGID]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j <= SUC k ==>
     FPOW (NEXT G (g i)) j (g a) =
     (g:num->A) (FPOW (NEXT (FREE C) i) j a)` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[FPOW] THEN DISCH_TAC THEN
    SUBGOAL_THEN `FPOW (NEXT G (g i)) j (g a) =
      (g:num->A) (FPOW (NEXT (FREE C) i) j a)` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `x = FPOW (NEXT (FREE C) i) j a` THEN
    SUBGOAL_THEN `ADJ (FREE C) i x` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(x IN RING C /\ i = RING_SUCC (RING_SIZE C) x)`
    ASSUME_TAC THENL
     [ASM_CASES_TAC `j = 0` THENL
       [ASM_MESON_TAC[FPOW]; ALL_TAC] THEN
      SUBGOAL_THEN `x IN INNER C` MP_TAC THENL
       [ALL_TAC; ASM_MESON_TAC[FREE_CASES]] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j - 1` o check (mentions `INNER C`) o
        check (free_in `k:num` o concl)) THEN
      ASM_SIMP_TAC[ARITH_RULE `~(j = 0) ==> SUC(j - 1) = j`] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `TRI (FREE C) x i (NEXT (FREE C) i x)` ASSUME_TAC THENL
     [FIRST_ASSUM(MATCH_MP_TAC o el 2 o CONJUNCTS o
        MATCH_MP GOOD_RIGID) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[FREE_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `~((x,i) IN OUTER C)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FREE_OUTER]; ALL_TAC] THEN
    SUBGOAL_THEN `TRI G ((g:num->A) x) (g i) (g (NEXT (FREE C) i x))`
    MP_TAC THENL [ASM_MESON_TAC[ORIENTED]; SIMP_TAC[TRI]]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:num->A) z = FPOW (NEXT G (g i)) (SUC k) (g a)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC FIRST_UNIQUE THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[LE_REFL] THEN ASM_MESON_TAC[FREE_CASES; FREE_SYM];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `j < k ==> SUC j <= SUC k`] THEN
    ASM_MESON_TAC[FREE_SYM]]);;

(* the first return for the inverse *)

let FIRST_PREV = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W u x y.
     ROTATION G /\ ROTATION (MIRROR G) /\ ADJ G u x /\ x IN W /\ y IN W /\
     FIRST (\y. y IN W) (PREV G u) x = y
     ==> FIRST (\y. y IN W) (NEXT G u) y = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:A. y IN W`; `PREV (G:(A->bool)#(A->A->bool)#(A->A->A)) u`;
    `x:A`] FIRST_WORKS) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `?k. FPOW (PREV G u) k (PREV G u x) = (x:A)` MP_TAC THENL
     [UNDISCH_TAC `ROTATION (MIRROR (G:(A->bool)#(A->A->bool)#(A->A->A)))` THEN
      REWRITE_TAC[ROTATION; MIRROR_PARTS] THEN ASM_MESON_TAC[];
      REWRITE_TAC[GSYM FPOW_SUC] THEN ASM_MESON_TAC[]];
    ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!j. ADJ G u (FPOW (PREV G u) j (x:A))` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[PREV_WORKS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j n. FPOW (NEXT G u) j (FPOW (PREV G u) (j + n) (x:A)) =
                      FPOW (PREV G u) n x` ASSUME_TAC THENL
   [INDUCT_TAC THEN REWRITE_TAC[FPOW; ADD_CLAUSES] THEN
    REWRITE_TAC[GSYM(CONJUNCT2 FPOW)] THEN GEN_TAC THEN
    ONCE_REWRITE_TAC[FPOW_SUC] THEN REWRITE_TAC[FPOW] THEN
    ASM_MESON_TAC[PREV_WORKS]; ALL_TAC] THEN
  SUBGOAL_THEN `x = FPOW (NEXT G u) (SUC m) (y:A)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`SUC m`; `0`]) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN SIMP_TAC[FPOW]; ALL_TAC] THEN
  MATCH_MP_TAC FIRST_UNIQUE THEN
  SUBGOAL_THEN `!j. j <= SUC m ==>
     FPOW (NEXT G u) j (y:A) = FPOW (PREV G u) (SUC m - j) x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `SUC m - j`]) THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= m ==> j + m - j = m:num`]; ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL; SUB_REFL; ARITH_RULE `j < m ==> SUC j <= SUC m`] THEN
  ASM_REWRITE_TAC[FPOW] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m - SUC j` o check (is_neg o rand o snd o
    dest_forall o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `j < m ==> SUC(m - SUC j) = SUC m - SUC j`]);;

let TRI_PREV = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) x y.
     TRIANGULAR G /\ ADJ G x y ==> PREV G x y = NEXT G y x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `TRI G x y (NEXT G y (x:A))` MP_TAC THENL
   [MATCH_MP_TAC TRIANGULAR_TRI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TRI] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `x:A`]
    NEXT_INJ) THEN
  ASM_MESON_TAC[TRIANGULAR; PREV_WORKS; ROTATION_ADJ]);;

(* ------------------------------------------------------------------------- *)
(* A plane graph with one marked region, the others being triangles.         *)
(* ------------------------------------------------------------------------- *)

let REGION_TRI = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     ROTATION G /\ TRI G u v w
     ==> REGION G (u,v) = {(u,v),(v,w),(w,u)} /\ CARD (REGION G (u,v)) = 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TRI]) THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(u:A = v) /\ ~(v = w) /\ ~(w = u)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[REGION] THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNIV; LEFT_IMP_EXISTS_THM] THEN
      ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN GEN_TAC THEN GEN_TAC THEN
      DISCH_THEN SUBST1_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
      MATCH_MP_TAC FPOW_IN THEN
      REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; FACE] THEN
      ASM_REWRITE_TAC[IN_INSERT];
      REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM; IN_UNIV] THEN
      REPEAT CONJ_TAC THENL
       [EXISTS_TAC `0`; EXISTS_TAC `SUC 0`; EXISTS_TAC `SUC(SUC 0)`] THEN
      ASM_REWRITE_TAC[FPOW; FACE]];
    DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY; PAIR_EQ] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let SUB_NEXT_NEAR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W u v.
     NEXT G u v IN W ==> NEXT (SUB G W) u v = NEXT G u v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUB_PARTS] THEN
  MP_TAC(ISPECL [`\y:A. y IN W`; `NEXT (G:(A->bool)#(A->A->bool)#(A->A->A)) u`;
    `v:A`; `0`] FIRST_UNIQUE) THEN
  ASM_REWRITE_TAC[FPOW; CONJUNCT1 LT]);;

let NEAR_SUB = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W b s (r:B->bool).
     TRIANGULAR G /\ PLANE G /\ CONNECTED (SUB G W) /\
     CYCLE s r /\ ~(r = {}) /\
     (!i. i IN r ==> b i IN DARTS (SUB G W) /\
                     FACE (SUB G W) (b i) = b (s i) /\
                     ~(NEXT G (SND (b i)) (FST (b i)) IN W)) /\
     (!x y. ADJ (SUB G W) x y /\ ~(NEXT G y x IN W)
            ==> ?i. i IN r /\ (x,y) = b i)
     ==> NEAR_TRIANGULATION (SUB G W) (IMAGE b r) /\
         !u v w. TRI (SUB G W) u v w /\ ~((u,v) IN IMAGE b r) <=>
                 TRI G u v w /\ u IN VERT (SUB G W) /\
                 v IN VERT (SUB G W) /\ w IN VERT (SUB G W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PLANE_SUB) THEN
  DISCH_THEN(ASSUME_TAC o SPEC `W:A->bool`) THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
                ROTATION (SUB G W)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[PLANE]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v w:A. TRI G u v w /\ u IN W /\ v IN W /\ w IN W
                          ==> TRI (SUB G W) u v w` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[TRI] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[SUB_PARTS] THEN REWRITE_TAC[GSYM SUB_PARTS] THEN
    ASM_SIMP_TAC[SUB_NEXT_NEAR]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. ADJ (SUB G W) x y /\ ~((x,y) IN IMAGE b (r:B->bool))
                        ==> NEXT G y x IN W /\ TRI G x y (NEXT G y x) /\
                            TRI (SUB G W) x y (NEXT G y x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `a /\ b /\ (a /\ b ==> c) ==> a /\ b /\ c`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `ADJ (SUB G W) (x:A) y` THEN REWRITE_TAC[SUB_PARTS] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC TRIANGULAR_TRI THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:B. i IN r ==> REGION (SUB G W) (b i:A#A) = IMAGE b r`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:B` THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CYCLE]) THEN
    SUBGOAL_THEN `!k. FPOW (s:B->B) k i IN r /\
       FPOW (FACE (SUB G W)) k (b i) = (b:B->A#A) (FPOW s k i)`
    ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[FPOW] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REGION; EXTENSION; IN_IMAGE; IN_ELIM_THM; IN_UNIV] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[NEAR_TRIANGULATION] THEN CONJ_TAC THENL
     [REWRITE_TAC[REGIONS; IN_ELIM_THM] THEN ASM_MESON_TAC[MEMBER_NOT_EMPTY];
      REWRITE_TAC[REGIONS; IN_ELIM_THM; LEFT_AND_EXISTS_THM;
                  LEFT_IMP_EXISTS_THM]] THEN
    ONCE_REWRITE_TAC[SWAP_FORALL_THM] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_DARTS] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `t:A#A->bool`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(x:A,y:A) IN IMAGE b (r:B->bool)` THENL
     [ASM_MESON_TAC[IN_IMAGE]; ALL_TAC] THEN
    ASM_MESON_TAC[REGION_TRI];
    REPEAT GEN_TAC THEN EQ_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `ADJ (SUB G W) (u:A) v` ASSUME_TAC THENL
       [ASM_MESON_TAC[TRI]; ALL_TAC] THEN
      SUBGOAL_THEN `w:A = NEXT G v u` ASSUME_TAC THENL
       [ASM_MESON_TAC[SUB_NEXT_NEAR; TRI]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[TRI; ROTATION_ADJ]];
      REWRITE_TAC[SUB_PARTS; IN_INTER] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[IN_IMAGE] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:B` o check (mentions `SND:A#A->A`)) THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[TRI]]]);;

(* ------------------------------------------------------------------------- *)
(* (3.4)                                                                     *)
(* ------------------------------------------------------------------------- *)

let IN_WITHOUT = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u.
     MEM C GOOD /\ PROJECTION C G f g /\ u IN VERT (FREE C)
     ==> (g u IN VERT G DIFF IMAGE f (INNER C) <=> ~(u IN INNER C))`,
  REWRITE_TAC[IN_DIFF; IN_IMAGE] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `u IN INNER C` THEN ASM_REWRITE_TAC[] THENL
   [ASM_MESON_TAC[PROJ_INNER];
    ASM_MESON_TAC[PROJ_INNER; PROJ_VERT; PROJ_INJ]]);;

let RING_FREE_VERT = prove
 (`!C i. MEM C GOOD /\ i IN RING C ==> i IN VERT (FREE C) /\ ~(i IN INNER C)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP GOOD_FREE) THEN
  POP_ASSUM MP_TAC THEN
  REWRITE_TAC[IN_FREE_VERT; RING; INNER; IN_ELIM_THM] THEN ARITH_TAC);;

let RING_OUTER = prove
 (`!C i. MEM C GOOD /\ i IN RING C
         ==> (i,RING_SUCC (RING_SIZE C) i) IN OUTER C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RING; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i - 1` o last o CONJUNCTS o
    MATCH_MP GOOD_FREE) THEN
  ASM_SIMP_TAC[RING_NEXT_SUCC; SUB_ADD] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]);;

(* the regions of G at the ring, inside *)

let RING_THIRD = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g i.
     MEM C GOOD /\ PROJECTION C G f g /\ ORIENTED C G g /\ i IN RING C
     ==> ~(NEXT G (g i) (g (RING_SUCC (RING_SIZE C) i)) IN
           VERT G DIFF IMAGE f (INNER C))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i:num`]
    RING_CORNER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `TRI G ((g:num->A) i) (g t) (g(RING_SUCC (RING_SIZE C) i))`
  MP_TAC THENL
   [ASM_MESON_TAC[ORIENTED; FREE_TRIANGLES]; REWRITE_TAC[TRI] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  ASM_MESON_TAC[IN_WITHOUT; FREE_CASES]);;

let NO_TWO = prove
 (`!C w u v. MEM C GOOD /\ w IN INNER C /\ ADJ (FREE C) w u
             ==> ~(NEXT (FREE C) w u = v /\ NEXT (FREE C) w v = u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP GOOD_RIGID) THEN
  MP_TAC(ISPECL [`FREE C`; `w:num`] ROTATION_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`NEXT (FREE C) w`; `{v | ADJ (FREE C) w v}`; `u:num`;
    `v:num`] CYCLE_TWO) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o AP_TERM `CARD:(num->bool)->num`) THEN
  REWRITE_TAC[GSYM DEG] THEN
  SUBGOAL_THEN `3 <= DEG (FREE C) w /\ CARD {u,v:num} <= 2` MP_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `w IN VERT (FREE C)` MP_TAC THENL
       [ASM_MESON_TAC[FREE_CASES]; ASM_MESON_TAC[]];
      SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN ARITH_TAC];
    ARITH_TAC]);;

let IN_K = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u.
     MEM C GOOD /\ PROJECTION C G f g /\ u IN VERT (FREE C)
     ==> (g u IN IMAGE f (INNER C) <=> u IN INNER C)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
  ASM_MESON_TAC[PROJ_INNER; PROJ_INJ]);;

let RING_PAIR = prove
 (`!C u v. MEM C GOOD /\ ADJ (FREE C) u v /\ ~(u IN INNER C) /\
           ~(v IN INNER C)
           ==> u IN RING C /\ v IN RING C /\
               (v = RING_SUCC (RING_SIZE C) u \/
                u = RING_SUCC (RING_SIZE C) v)`,
  MESON_TAC[FREE_CASES]);;

let RING_DARTS = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g x y.
     MEM C GOOD /\ TRIANGULAR G /\ PROJECTION C G f g /\ ORIENTED C G g /\
     ADJ G x y /\ ~(x IN IMAGE f (INNER C)) /\ ~(y IN IMAGE f (INNER C)) /\
     NEXT G y x IN IMAGE f (INNER C)
     ==> ?i. i IN RING C /\ x = g (RING_SUCC (RING_SIZE C) i) /\ y = g i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `TRI G x y (NEXT G y (x:A))` ASSUME_TAC THENL
   [MATCH_MP_TAC TRIANGULAR_TRI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [PROJECTION]) THEN
  DISCH_THEN(MP_TAC o SPECL [`x:A`; `y:A`; `NEXT G y (x:A)`]) THEN
  ASM_REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `v:num`; `w:num`] THEN
  ABBREV_TAC `z:A = NEXT G y x` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (REPEAT_TCL CONJUNCTS_THEN
    SUBST_ALL_TAC)) THEN
  SUBGOAL_THEN `ADJ (FREE C) u v /\ ADJ (FREE C) v w /\ ADJ (FREE C) w u`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
    REWRITE_TAC[TRI] THEN STRIP_TAC THEN
    MP_TAC(SPEC `C:num#(num#num)list#(num list)list` FREE_SYM) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(u IN INNER C) /\ ~(v IN INNER C) /\ w IN INNER C`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
      `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`] IN_K) THEN
    MP_TAC(SPEC `C:num#(num#num)list#(num list)list` FREE_SYM) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`; `v:num`]
    RING_PAIR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [ALL_TAC; EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[] THEN NO_TAC] THEN
  SUBGOAL_THEN `(u,v) IN OUTER C` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_OUTER THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  REWRITE_TAC[ASSUME `(u,v) IN OUTER C`] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `v = RING_SUCC (RING_SIZE C) u`)) THEN STRIP_TAC THEN
  SUBGOAL_THEN `TURNS C G (g:num->A) w u /\ TURNS C G g w v` MP_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [SUBGOAL_THEN `TRI G ((g:num->A) w) (g v) (g u)` MP_TAC THENL
       [FIRST_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [ORIENTED]) THEN
        ASM_REWRITE_TAC[]; REWRITE_TAC[TURNS]] THEN
      UNDISCH_TAC `TRI (FREE C) w v u` THEN SIMP_TAC[TRI];
      DISCH_TAC THEN MATCH_MP_TAC TURNS_AROUND THEN
      MAP_EVERY EXISTS_TAC [`f:num->A`; `u:num`] THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[FREE_SYM]];
    REWRITE_TAC[TURNS] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `NEXT (FREE C) w u = v` ASSUME_TAC THENL
   [UNDISCH_TAC `TRI (FREE C) w v u` THEN SIMP_TAC[TRI]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:num->A) (NEXT (FREE C) w v) = g u` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `TRI G ((g:num->A) u) (g v) (g w)` THEN SIMP_TAC[TRI];
    ALL_TAC] THEN
  SUBGOAL_THEN `ADJ (FREE C) w v /\ ADJ (FREE C) w (NEXT (FREE C) w v)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_SYM; ROTATION_ADJ; GOOD_RIGID]; ALL_TAC] THEN
  SUBGOAL_THEN `NEXT (FREE C) w v = u` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP PROJ_INJ2) THEN
    DISCH_THEN(MP_TAC o SPECL
      [`w:num`; `NEXT (FREE C) w v`; `w:num`; `u:num`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `w:num`; `u:num`;
    `v:num`] NO_TWO) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the cyclic order of the ring *)

let RING_CYCLE = prove
 (`!C. MEM C GOOD
       ==> CYCLE (RING_SUCC (RING_SIZE C)) (RING C) /\
           CYCLE (RING_PRED (RING_SIZE C)) (RING C) /\ FINITE (RING C) /\
           ~(RING C = {}) /\ CARD (RING C) = RING_SIZE C`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `2 <= RING_SIZE C` ASSUME_TAC THENL
   [ASM_MESON_TAC[GOOD_FREE]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (RING C) /\ ~(RING C = {}) /\
                CARD (RING C) = RING_SIZE C` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `RING C = 1..RING_SIZE C` SUBST1_TAC THENL
     [REWRITE_TAC[RING; numseg]; ALL_TAC] THEN
    REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG_1; NUMSEG_EMPTY] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `CYCLE (RING_SUCC (RING_SIZE C)) (RING C)` ASSUME_TAC THENL
   [SUBGOAL_THEN `!k i. 1 <= i /\ i + k <= RING_SIZE C
        ==> FPOW (RING_SUCC (RING_SIZE C)) k i = i + k` ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[FPOW; ADD_CLAUSES] THEN
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `SUC(i + k) <= r ==> i + k <= r`] THEN
      REWRITE_TAC[RING_SUCC] THEN
      UNDISCH_TAC `SUC(i + k) <= RING_SIZE C` THEN ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[CYCLE] THEN CONJ_TAC THENL
     [REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN ARITH_TAC;
      REWRITE_TAC[RING; IN_ELIM_THM]] THEN
    REPEAT STRIP_TAC THEN
    EXISTS_TAC `(y - 1) + SUC(RING_SIZE C - x)` THEN
    REWRITE_TAC[FPOW_ADD; FPOW] THEN
    ASM_SIMP_TAC[ARITH_RULE `x <= r ==> x + r - x = r:num`; LE_REFL] THEN
    REWRITE_TAC[RING_SUCC] THEN
    ASM_SIMP_TAC[LE_REFL; ARITH_RULE `1 <= y ==> 1 + y - 1 = y`];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CYCLE_INVERSE THEN
  EXISTS_TAC `RING_SUCC (RING_SIZE C)` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[GOOD_RIGID]);;

let RING_EDGE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g i.
     MEM C GOOD /\ ROTATION G /\ PROJECTION C G f g /\ i IN RING C
     ==> ADJ (SUB G (VERT G DIFF IMAGE f (INNER C)))
           (g i) (g (RING_SUCC (RING_SIZE C) i)) /\
         ADJ (SUB G (VERT G DIFF IMAGE f (INNER C)))
           (g (RING_SUCC (RING_SIZE C) i)) (g i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[SUB_PARTS] THEN
  SUBGOAL_THEN `RING_SUCC (RING_SIZE C) i IN RING C` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_AT]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN RING C
     ==> g j IN VERT G DIFF IMAGE (f:num->A) (INNER C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[IN_WITHOUT; RING_FREE_VERT]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ G ((g:num->A) i) (g (RING_SUCC (RING_SIZE C) i))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ADJ (FREE C) i (RING_SUCC (RING_SIZE C) i)`
    ASSUME_TAC THENL
     [ASM_MESON_TAC[RING_CORNER; TRI; FREE_SYM];
      ASM_MESON_TAC[PROJ_ADJ]];
    ASM_MESON_TAC[ROTATION_ADJ]]);;

(* every neighbour of K is in the projection *)

let NEAR_K = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u x.
     MEM C GOOD /\ TRIANGULAR G /\ PROJECTION C G f g /\ u IN INNER C /\
     ADJ G x (f u) /\ ~(x IN IMAGE f (INNER C))
     ==> ?i. i IN RING C /\ x = g i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `TRI G x (f u) (NEXT G ((f:num->A) u) x)` ASSUME_TAC THENL
   [MATCH_MP_TAC TRIANGULAR_TRI THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [PROJECTION]) THEN
  DISCH_THEN(MP_TAC o SPECL
    [`x:A`; `(f:num->A) u`; `NEXT G ((f:num->A) u) x`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY] THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    (X_CHOOSE_THEN `c:num` STRIP_ASSUME_TAC))) THEN
  EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(a IN INNER C)` ASSUME_TAC THENL
   [ASM_MESON_TAC[PROJ_INNER; IN_IMAGE]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ (FREE C) a b` MP_TAC THENL
   [ASM_MESON_TAC[TRIANGLE; TRI; FREE_SYM]; ASM_MESON_TAC[FREE_CASES]]);;

let CONNECTED_REST = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     MEM C GOOD /\ TRIANGULAR G /\ PLANE G /\ CONNECTED G /\
     PROJECTION C G f g
     ==> CONNECTED (SUB G (VERT G DIFF IMAGE f (INNER C)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `H = SUB (G:(A->bool)#(A->A->bool)#(A->A->A))
                      (VERT G DIFF IMAGE f (INNER C))` THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
                ROTATION (H:(A->bool)#(A->A->bool)#(A->A->A))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[PLANE; PLANE_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i IN RING C /\ j IN RING C
                      ==> RTC (ADJ H) ((g:num->A) i) (g j)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `?k. FPOW (RING_SUCC (RING_SIZE C)) k i = j`
     (CHOOSE_THEN (SUBST1_TAC o SYM)) THENL
     [ASM_MESON_TAC[RING_CYCLE; CYCLE]; ALL_TAC] THEN
    SUBGOAL_THEN `FPOW (RING_SUCC (RING_SIZE C)) k i IN RING C /\
      RTC (ADJ H) ((g:num->A) i) (g (FPOW (RING_SUCC (RING_SIZE C)) k i))`
     (fun th -> REWRITE_TAC[th]) THEN
    SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[FPOW; RTC_REFL] THEN POP_ASSUM STRIP_ASSUME_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RING_AT]; ALL_TAC] THEN
    MATCH_MP_TAC RTC_TRANS THEN
    EXISTS_TAC `(g:num->A) (FPOW (RING_SUCC (RING_SIZE C)) k i)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RTC_INC THEN
    ASM_MESON_TAC[RING_EDGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. RTC (ADJ G) x y
     ==> y IN IMAGE (f:num->A) (INNER C) /\ x IN VERT G
         ==> x IN IMAGE f (INNER C) \/
             ?i. i IN RING C /\ RTC (ADJ H) x (g i)` ASSUME_TAC THENL
   [MATCH_MP_TAC RTC_INDUCT_R THEN CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `x':A`; `y:A`] THEN STRIP_TAC THEN
    STRIP_TAC THEN
    ASM_CASES_TAC `x IN IMAGE (f:num->A) (INNER C)` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `x' IN IMAGE (f:num->A) (INNER C)` THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [IN_IMAGE]) THEN
      ASM_MESON_TAC[NEAR_K; RTC_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `x' IN VERT G /\ ADJ H x (x':A)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "H" THEN ASM_REWRITE_TAC[SUB_PARTS; IN_DIFF] THEN
      ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    ASM_MESON_TAC[RTC_INC; RTC_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `RING_SIZE C + 1 IN INNER C` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FIRST_INNER]; ALL_TAC] THEN
  SUBGOAL_THEN `1 IN RING C` ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP GOOD_FREE) THEN
    REWRITE_TAC[RING; IN_ELIM_THM] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN VERT H ==> COMP H x = COMP H ((g:num->A) 1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:A` THEN EXPAND_TAC "H" THEN
    REWRITE_TAC[SUB_PARTS; IN_INTER; IN_DIFF] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_SIMP_TAC[COMP_EQ] THEN
    SUBGOAL_THEN `RTC (ADJ G) x ((f:num->A) (RING_SIZE C + 1))` MP_TAC THENL
     [MATCH_MP_TAC CONNECTED_RTC THEN ASM_SIMP_TAC[ROTATION_FINITE_VERT] THEN
      SUBGOAL_THEN `(f:num->A) (RING_SIZE C + 1) = g (RING_SIZE C + 1) /\
                    RING_SIZE C + 1 IN VERT (FREE C)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [FIRST_ASSUM(MP_TAC o MATCH_MP PROJ_INNER) THEN ASM_SIMP_TAC[];
          FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP FREE_CASES) THEN
          ASM_SIMP_TAC[]];
        FIRST_ASSUM(MP_TAC o MATCH_MP PROJ_VERT) THEN ASM_SIMP_TAC[]];
      DISCH_THEN(MP_TAC o MATCH_MP (ASSUME
       `!x y. RTC (ADJ G) x y
          ==> y IN IMAGE (f:num->A) (INNER C) /\ x IN VERT G
              ==> x IN IMAGE f (INNER C) \/
                  ?i. i IN RING C /\ RTC (ADJ H) x (g i)`)) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM SET_TAC[]; ASM_MESON_TAC[RTC_TRANS]]];
    ALL_TAC] THEN
  REWRITE_TAC[CONNECTED; COMPONENTS_COMP] THEN
  SUBGOAL_THEN `IMAGE (COMP H) (VERT H) = {COMP H ((g:num->A) 1)}`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(g:num->A) 1 IN VERT H` MP_TAC THENL
     [EXPAND_TAC "H" THEN REWRITE_TAC[SUB_PARTS] THEN
      SUBGOAL_THEN `(g:num->A) 1 IN VERT G DIFF IMAGE f (INNER C)` MP_TAC THENL
       [MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `1`]
          RING_FREE_VERT) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
          `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
          `1`] IN_WITHOUT) THEN
        ASM_REWRITE_TAC[] THEN SIMP_TAC[]; SET_TAC[]];
      DISCH_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_SING] THEN
      ASM_MESON_TAC[]];
    SIMP_TAC[CARD_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY] THEN ARITH_TAC]);;

(* the walk along the ring: e i is a dart of the region out, and s i is the  *)
(* next one                                                                  *)

let RING_REGION = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     MEM C GOOD /\ TRIANGULAR G /\ PLANE G /\ CONNECTED G /\
     PROJECTION C G f g
     ==> ?b s. (s = RING_PRED (RING_SIZE C) /\
                b = (\i. g (RING_SUCC (RING_SIZE C) i),g i) \/
                s = RING_SUCC (RING_SIZE C) /\
                b = (\i. g i,g (RING_SUCC (RING_SIZE C) i))) /\
               (!i. i IN RING C
                    ==> b i IN DARTS (SUB G (VERT G DIFF IMAGE f (INNER C))) /\
                        FACE (SUB G (VERT G DIFF IMAGE f (INNER C))) (b i) =
                          b (s i) /\
                        ~(NEXT G (SND (b i)) (FST (b i)) IN
                          VERT G DIFF IMAGE f (INNER C))) /\
               (!x y. ADJ (SUB G (VERT G DIFF IMAGE f (INNER C))) x y /\
                      ~(NEXT G y x IN VERT G DIFF IMAGE f (INNER C))
                      ==> ?i. i IN RING C /\ (x,y) = b i)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PLANE]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIANGULAR_MIRROR) THEN
  ABBREV_TAC `W = VERT G DIFF IMAGE (f:num->A) (INNER C)` THEN
  SUBGOAL_THEN `!u. u IN VERT (FREE C)
                    ==> ((g:num->A) u IN W <=> ~(u IN INNER C))`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_WITHOUT]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:A. z IN W <=> z IN VERT G /\
                                 ~(z IN IMAGE f (INNER C))`
  ASSUME_TAC THENL [EXPAND_TAC "W" THEN REWRITE_TAC[IN_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN RING C
      ==> ADJ (SUB G W) ((g:num->A) i) (g (RING_SUCC (RING_SIZE C) i)) /\
          ADJ (SUB G W) (g (RING_SUCC (RING_SIZE C) i)) (g i)`
  ASSUME_TAC THENL [ASM_MESON_TAC[RING_EDGE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`]
    ORIENTED_EITHER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
   [EXISTS_TAC `\i. (g:num->A) (RING_SUCC (RING_SIZE C) i),g i` THEN
    EXISTS_TAC `RING_PRED (RING_SIZE C)` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `RING_SUCC (RING_SIZE C) (RING_PRED (RING_SIZE C) i) = i`
      ASSUME_TAC THENL
       [FIRST_ASSUM(MP_TAC o SPEC `i:num` o el 3 o CONJUNCTS o
          MATCH_MP GOOD_RIGID) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[IN_DARTS; FACE; PAIR_EQ] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUB_PARTS] THEN MATCH_MP_TAC RING_WALK_IMAGE THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
          `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
          `i:num`] RING_THIRD) THEN
        ASM_REWRITE_TAC[]];
      REPEAT GEN_TAC THEN REWRITE_TAC[SUB_PARTS; PAIR_EQ] THEN STRIP_TAC THEN
      MATCH_MP_TAC RING_DARTS THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `NEXT G y (x:A) IN VERT G` ASSUME_TAC THENL
       [ASM_MESON_TAC[ROTATION_ADJ]; ASM_MESON_TAC[]]];
    EXISTS_TAC `\i. (g:num->A) i,g (RING_SUCC (RING_SIZE C) i)` THEN
    EXISTS_TAC `RING_SUCC (RING_SIZE C)` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `PROJECTION C (MIRROR G) (f:num->A) g` ASSUME_TAC THENL
     [ASM_SIMP_TAC[PROJECTION_MIRROR]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[IN_DARTS; FACE; PAIR_EQ] THEN CONJ_TAC THENL
       [ABBREV_TAC `j = RING_SUCC (RING_SIZE C) i` THEN
        SUBGOAL_THEN `j IN RING C /\ RING_PRED (RING_SIZE C) j = i`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[RING_AT]; ALL_TAC] THEN
        REWRITE_TAC[SUB_PARTS] THEN MATCH_MP_TAC FIRST_PREV THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
          `MIRROR (G:(A->bool)#(A->A->bool)#(A->A->A))`; `g:num->A`;
          `j:num`] RING_WALK_IMAGE) THEN
        ASM_REWRITE_TAC[MIRROR_PARTS] THEN ASM_MESON_TAC[SUB_PARTS;
          TRIANGULAR];
        MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
          `MIRROR (G:(A->bool)#(A->A->bool)#(A->A->A))`; `f:num->A`;
          `g:num->A`; `i:num`] RING_THIRD) THEN
        ASM_REWRITE_TAC[MIRROR_PARTS] THEN
        ASM_MESON_TAC[SUB_PARTS; TRI_PREV]];
      REPEAT GEN_TAC THEN REWRITE_TAC[SUB_PARTS; PAIR_EQ] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
        `MIRROR (G:(A->bool)#(A->A->bool)#(A->A->A))`; `f:num->A`; `g:num->A`;
        `y:A`; `x:A`] RING_DARTS) THEN
      ANTS_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      ASM_REWRITE_TAC[MIRROR_PARTS] THEN
      SUBGOAL_THEN `PREV G x y = NEXT G y (x:A)` SUBST1_TAC THENL
       [ASM_MESON_TAC[TRI_PREV]; ALL_TAC] THEN
      SUBGOAL_THEN `NEXT G y (x:A) IN VERT G /\ ADJ G y x`
      STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[ROTATION_ADJ]; ASM_MESON_TAC[]]]]);;

let RING_DARTS_CARD = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g b.
     MEM C GOOD /\ TRIANGULAR G /\ PROJECTION C G f g /\
     (b = (\i. g (RING_SUCC (RING_SIZE C) i),g i) \/
      b = (\i. g i,g (RING_SUCC (RING_SIZE C) i)))
     ==> CARD (IMAGE b (RING C)) = RING_SIZE C`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_CYCLE) THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [SYM th] THEN
    ASSUME_TAC th) THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:num->A) i = g j /\
    g (RING_SUCC (RING_SIZE C) i) = g (RING_SUCC (RING_SIZE C) j)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_eq o concl) o check (mentions
      `(b:num->A#A) i`)) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[PAIR_EQ] THEN SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_disj o concl)) THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i:num`]
    RING_CORNER) THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `j:num`]
    RING_CORNER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `t':num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(g:num->A) t = g t'` ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIANGULAR_MIRROR) THEN
    MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
      `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`]
      ORIENTED_EITHER) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ORIENTED] THEN
    DISCH_THEN(DISJ_CASES_THEN (fun th ->
      MP_TAC(SPECL [`i:num`; `t:num`; `RING_SUCC (RING_SIZE C) i`] th) THEN
      MP_TAC(SPECL [`j:num`; `t':num`; `RING_SUCC (RING_SIZE C) j`]
        th))) THEN
    (SUBGOAL_THEN `~((i,t) IN OUTER C) /\ ~((j,t') IN OUTER C)`
      STRIP_ASSUME_TAC THENL
      [ASM_MESON_TAC[FREE_TRIANGLES]; ASM_REWRITE_TAC[]]) THEN
    REWRITE_TAC[TRI; MIRROR_PARTS] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `t':num = t` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[PROJ_INJ; FREE_CASES]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o el 4 o CONJUNCTS o
    GEN_REWRITE_RULE I [PROJECTION]) THEN
  DISCH_THEN(MP_TAC o SPECL [`t:num`; `i:num`; `t:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TRI; FREE_SYM]);;

(* what is left of G without K, and the ring in it; the last part of (3.4)   *)
(* says that the finite regions of the rest are the regions of G in it      *)

let WITHOUT = new_definition
 `WITHOUT C (G:(A->bool)#(A->A->bool)#(A->A->A)) f =
    SUB G (VERT G DIFF IMAGE f (INNER C))`;;

let RING_DART = new_definition
 `RING_DART C (g:num->A) i = (g (i + 1),g (RING_NEXT C i))`;;

let RING_WRAPS = prove
 (`!C (H:(A->bool)#(A->A->bool)#(A->A->A)) g b s.
     MEM C GOOD /\ CARD (IMAGE b (RING C)) = RING_SIZE C /\
     (s = RING_PRED (RING_SIZE C) /\
      b = (\i. g (RING_SUCC (RING_SIZE C) i),g i) \/
      s = RING_SUCC (RING_SIZE C) /\
      b = (\i. g i,g (RING_SUCC (RING_SIZE C) i))) /\
     (!i. i IN RING C ==> FACE H (b i) = b (s i))
     ==> WRAPS (RING_SIZE C) (RING_DART C g) H (IMAGE b (RING C))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!i. i < RING_SIZE C
     ==> i + 1 IN RING C /\
         (i + 1) MOD RING_SIZE C + 1 = RING_SUCC (RING_SIZE C) (i + 1) /\
         RING_PRED (RING_SIZE C) (RING_SUCC (RING_SIZE C) (i + 1)) = i + 1 /\
         RING_SUCC (RING_SIZE C) (i + 1) IN RING C`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ q /\ (p ==> r) ==> p /\ q /\ r`) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[RING; IN_ELIM_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[RING_AT]] THEN
    REWRITE_TAC[RING_SUCC] THEN COND_CASES_TAC THENL
     [ASM_REWRITE_TAC[MOD_REFL] THEN ARITH_TAC;
      SUBGOAL_THEN `i + 1 < RING_SIZE C` MP_TAC THENL
       [ASM_ARITH_TAC; SIMP_TAC[MOD_LT]]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[WRAPS] THEN
  REWRITE_TAC[RING_DART; RING_NEXT_SUCC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [DISJ2_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!j. g (RING_SUCC (RING_SIZE C) j),g j = (b:num->A#A) j`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC];
    DISJ1_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `!j. g j,g (RING_SUCC (RING_SIZE C) j) = (b:num->A#A) j`
    MP_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> lhand(concl th) = `b:num->A#A`))
  THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (mentions `(MOD)`)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC FUN_IN_IMAGE THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  ASM_SIMP_TAC[]);;

let RSST_3_4 = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     MEM C GOOD /\ TRIANGULATION G /\ APPEARS C G f /\ PROJECTION C G f g
     ==> ?out. NEAR_TRIANGULATION (WITHOUT C G f) out /\
               WRAPS (RING_SIZE C) (RING_DART C g) (WITHOUT C G f) out /\
               !u v w. TRI (WITHOUT C G f) u v w /\ ~((u,v) IN out) <=>
                       TRI G u v w /\ u IN VERT (WITHOUT C G f) /\
                       v IN VERT (WITHOUT C G f) /\
                       w IN VERT (WITHOUT C G f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WITHOUT] THEN
  SUBGOAL_THEN `PLANE (G:(A->bool)#(A->A->bool)#(A->A->A)) /\ CONNECTED G /\
                TRIANGULAR G` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TRIANGULAR] THEN
    ASM_MESON_TAC[TRIANGULATION; PLANE; TRIANGULATION_TRI]; ALL_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`]
    CONNECTED_REST) THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`]
    RING_REGION) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `W = VERT G DIFF IMAGE (f:num->A) (INNER C)` THEN
  DISCH_THEN(X_CHOOSE_THEN `b:num->A#A` (X_CHOOSE_THEN `s:num->num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN ASSUME_TAC)))) THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP RING_CYCLE) THEN
  EXISTS_TAC `IMAGE (b:num->A#A) (RING C)` THEN
  MATCH_MP_TAC(TAUT `(p /\ r) /\ q ==> p /\ q /\ r`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC NEAR_SUB THEN EXISTS_TAC `s:num->num`;
    MATCH_MP_TAC RING_WRAPS THEN EXISTS_TAC `s:num->num` THEN
    MATCH_MP_TAC(TAUT `(p /\ r /\ s) /\ q ==> p /\ q /\ r /\ s`) THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[] THEN FIRST_ASSUM ACCEPT_TAC;
      MATCH_MP_TAC RING_DARTS_CARD THEN
      MAP_EVERY EXISTS_TAC [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
        `f:num->A`; `g:num->A`]]] THEN
  REPEAT CONJ_TAC THEN (FIRST_ASSUM ACCEPT_TAC ORELSE ASM_MESON_TAC[]));;

type_invention_error := false;;
