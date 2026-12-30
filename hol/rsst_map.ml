(* ========================================================================= *)
(* The topological versions of the four colour theorem, from the one for     *)
(* PLANE graphs in rsst_main.ml:                                             *)
(*                                                                           *)
(*   FOUR_COLOR_MAP: a map of open connected regions in the plane can be     *)
(*   coloured with four colours (the statement of Gonthier)                  *)
(*                                                                           *)
(*   FOUR_COLOR_PLANAR_GRAPH: a finite graph that is drawn in the plane with *)
(*   arcs can be coloured with four colours                                  *)
(*                                                                           *)
(* The statements and definitions are those of 4CT/ in                       *)
(* https://github.com/CakeML/candle (see plane_map.ml, plane_graph.ml).      *)
(* The first follows because the map gives a minor of a grid; the second     *)
(* from the first: cut each edge in the middle, so that each vertex gets a   *)
(* star of half edges; the points that are nearer to one star than to the    *)
(* others are the region of that vertex.                                     *)
(* ========================================================================= *)

needs "rsst_main.ml";;
needs "rsst_minor.ml";;

type_invention_error := true;;

let MINOR_COLOURABLE = prove_arm
 (`!(V:A->bool) E.
     grid_minor V E
     ==> ?c:A->num. (!v. v IN V ==> c v < 4) /\
                    (!u v. {u,v} IN E ==> ~(c u = c v))`,
  REWRITE_TAC[grid_minor] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DRAWN_MINOR) THEN
  REWRITE_TAC[DRAWN_GRID; DRAWN] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `G:(num#num->bool)#(num#num->num#num->bool)#(num#num->num#num->num#num)`
    STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FOUR_COLOUR_THEOREM) THEN
  ASM_REWRITE_TAC[COLOURABLE; COLOURING] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num#num->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `(c:num#num->num) o (d:A->num#num)` THEN
  REWRITE_TAC[o_THM] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `{u:A,v}` THEN
    ASM_REWRITE_TAC[IMAGE_CLAUSES]]);;

let FOUR_COLOR_FINITE_MAP = prove_arm
 (`!M. plane_map M /\ FINITE M ==> map_colorable 4 M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `M DELETE ({}:real^2->bool)` ADJACENCY_GRAPH_MINOR) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[PLANE_MAP_SUBSET; DELETE_SUBSET; FINITE_DELETE; IN_DELETE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP MINOR_COLOURABLE) THEN
  REWRITE_TAC[map_colorable; adjacency_graph; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:(real^2->bool)->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\r:real^2->bool. if r = {} then 0 else c r` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[IN_DELETE; ARITH_RULE `0 < 4`];
    MAP_EVERY X_GEN_TAC [`r1:real^2->bool`; `r2:real^2->bool`] THEN
    DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ADJACENT_REGIONS_NONEMPTY) THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`r1:real^2->bool`; `r2:real^2->bool`] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC ADJACENT_REGIONS_SUBSET THEN
    EXISTS_TAC `M:(real^2->bool)->bool` THEN
    ASM_REWRITE_TAC[DELETE_SUBSET; IN_DELETE] THEN
    ASM_MESON_TAC[adjacent_regions]]);;

(* ------------------------------------------------------------------------- *)
(* The four colour theorem for maps in the plane.                            *)
(* ------------------------------------------------------------------------- *)

let FOUR_COLOR_MAP = prove_arm
 (`!M. plane_map M ==> map_colorable 4 M`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MAP_COLORABLE_COMPACTNESS THEN
  ASM_MESON_TAC[FOUR_COLOR_FINITE_MAP; PLANE_MAP_SUBSET]);;

(* ------------------------------------------------------------------------- *)
(* The points that are nearer to K u than to the other sets K w: open, and   *)
(* connected when the part of K u in it is.                                  *)
(* ------------------------------------------------------------------------- *)

let NEARER = new_definition
 `NEARER (V:A->bool) (K:A->real^N->bool) u =
    {x | !w. w IN V /\ ~(w = u) ==> setdist({x},K u) < setdist({x},K w)}`;;

let NEARER_OPEN = prove
 (`!V (K:A->real^N->bool) u. FINITE V ==> open (NEARER V K u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `NEARER V (K:A->real^N->bool) u =
    INTERS (IMAGE (\w. {x | setdist({x},K u) < setdist({x},K w)})
                  (V DELETE u))` SUBST1_TAC THENL
   [REWRITE_TAC[NEARER; INTERS_IMAGE; EXTENSION; IN_ELIM_THM; IN_DELETE];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTERS THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_DELETE; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `w:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x | setdist({x},K u) < setdist({x},(K:A->real^N->bool) w)} =
    {x | (lift(setdist({x},K w)) - lift(setdist({x},K u))) IN
         {y | &0 < drop y}}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; DROP_SUB; LIFT_DROP] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_SUB THEN
    REWRITE_TAC[CONTINUOUS_AT_LIFT_SETDIST];
    REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NEARER_IN = prove
 (`!V (K:A->real^N->bool) u x.
     (!w. w IN V ==> closed (K w) /\ ~(K w = {})) /\ u IN V /\ x IN K u
     ==> (x IN NEARER V K u <=> !w. w IN V /\ ~(w = u) ==> ~(x IN K w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NEARER; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[SETDIST_SING_IN_SET; SETDIST_POS_LT; SETDIST_EQ_0_CLOSED]);;

let NEARER_CONNECTED = prove
 (`!V (K:A->real^N->bool) u.
     (!w. w IN V ==> closed (K w) /\ ~(K w = {})) /\ u IN V /\
     connected {x | x IN K u /\ !w. w IN V /\ ~(w = u) ==> ~(x IN K w)}
     ==> connected (NEARER V K u)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `H = {x:real^N | x IN K (u:A) /\
                   !w. w IN V /\ ~(w = u) ==> ~(x IN K w)}` THEN
  SUBGOAL_THEN `H SUBSET NEARER V (K:A->real^N->bool) u` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    ASM_MESON_TAC[NEARER_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN NEARER V (K:A->real^N->bool) u
     ==> ?y. y IN H /\ segment[x,y] SUBSET NEARER V K u`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?y. y IN (K:A->real^N->bool) u /\
                      dist(x,y) = setdist({x},K u)` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [`{x:real^N}`; `(K:A->real^N->bool) u`]
        SETDIST_COMPACT_CLOSED) THEN
      ASM_SIMP_TAC[COMPACT_SING; NOT_INSERT_EMPTY; IN_SING] THEN
      MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `y:real^N` THEN
    SUBGOAL_THEN `segment[x,y] SUBSET NEARER V (K:A->real^N->bool) u`
    ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `z:real^N` THEN
      REWRITE_TAC[GSYM BETWEEN_IN_SEGMENT; between] THEN DISCH_TAC THEN
      REWRITE_TAC[NEARER; IN_ELIM_THM] THEN X_GEN_TAC `w:A` THEN
      STRIP_TAC THEN
      UNDISCH_TAC `x IN NEARER V (K:A->real^N->bool) u` THEN
      REWRITE_TAC[NEARER; IN_ELIM_THM] THEN
      DISCH_THEN(MP_TAC o SPEC `w:A`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`{z:real^N}`; `(K:A->real^N->bool) u`; `z:real^N`;
        `y:real^N`] SETDIST_LE_DIST) THEN
      MP_TAC(ISPECL [`(K:A->real^N->bool) w`; `x:real^N`; `z:real^N`]
        SETDIST_SING_TRIANGLE) THEN
      ASM_REWRITE_TAC[IN_SING] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `y IN NEARER V (K:A->real^N->bool) u` MP_TAC THENL
     [ASM_MESON_TAC[ENDS_IN_SEGMENT; SUBSET]; ALL_TAC] THEN
    EXPAND_TAC "H" THEN REWRITE_TAC[IN_ELIM_THM] THEN
    ASM_MESON_TAC[NEARER_IN]; ALL_TAC] THEN
  REWRITE_TAC[CONNECTED_IFF_CONNECTED_COMPONENT] THEN
  SUBGOAL_THEN `!x. x IN NEARER V (K:A->real^N->bool) u
     ==> ?y. y IN H /\ connected_component (NEARER V K u) x y`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^N`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `y:real^N` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[connected_component] THEN
    EXISTS_TAC `segment[x:real^N,y]` THEN
    ASM_REWRITE_TAC[CONNECTED_SEGMENT; ENDS_IN_SEGMENT]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN H /\ y IN H
     ==> connected_component (NEARER V (K:A->real^N->bool) u) x y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[connected_component] THEN
    EXISTS_TAC `H:real^N->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[CONNECTED_COMPONENT_TRANS; CONNECTED_COMPONENT_SYM]);;

let NEARER_CLOSURE = prove
 (`!V (K:A->real^N->bool) u w x.
     (!w. w IN V ==> closed (K w) /\ ~(K w = {})) /\
     u IN V /\ w IN V /\ ~(u = w) /\ x IN K u /\ x IN closure (NEARER V K w)
     ==> x IN K w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `closure (NEARER V (K:A->real^N->bool) w) SUBSET
    {x | (lift(setdist({x},K u)) - lift(setdist({x},K w))) IN
         {y | &0 <= drop y}}` MP_TAC THENL
   [MATCH_MP_TAC CLOSURE_MINIMAL THEN CONJ_TAC THENL
     [REWRITE_TAC[NEARER; SUBSET; IN_ELIM_THM; DROP_SUB; LIFT_DROP] THEN
      ASM_MESON_TAC[REAL_ARITH `a < b ==> &0 <= b - a`];
      MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_SUB THEN
        REWRITE_TAC[CONTINUOUS_AT_LIFT_SETDIST];
        REWRITE_TAC[drop; GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE]]];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; DROP_SUB; LIFT_DROP] THEN
    DISCH_THEN(MP_TAC o SPEC `x:real^N`) THEN
    ASM_SIMP_TAC[SETDIST_SING_IN_SET] THEN
    MP_TAC(ISPECL [`{x:real^N}`; `(K:A->real^N->bool) w`]
      SETDIST_POS_LE) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `setdist({x},(K:A->real^N->bool) w) = &0` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[SETDIST_EQ_0_CLOSED]]]);;

(* ------------------------------------------------------------------------- *)
(* An arc is cut at its middle m in a half S a for each end a.               *)
(* ------------------------------------------------------------------------- *)

let HALF_LEMMA = prove
 (`!g:real^1->real^N c m s.
     arc g /\ s SUBSET interval[vec 0,vec 1] /\ m IN s /\ c IN s /\
     ~(c = m) /\ compact s /\ connected (s DELETE m) /\
     m IN closure (s DELETE m)
     ==> compact (IMAGE g s) /\ IMAGE g s SUBSET path_image g /\
         g c IN IMAGE g s /\ g m IN IMAGE g s /\ ~(g c = g m) /\
         connected (IMAGE g s DELETE g m) /\
         g m IN closure (IMAGE g s DELETE g m)`,
  REWRITE_TAC[arc; path; path_image] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(g:real^1->real^N) continuous_on s` ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE g s DELETE g m = IMAGE (g:real^1->real^N) (s DELETE m)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_DELETE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUBSET]) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[COMPACT_CONTINUOUS_IMAGE; IMAGE_SUBSET; FUN_IN_IMAGE] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET];
    MATCH_MP_TAC CONNECTED_CONTINUOUS_IMAGE THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; DELETE_SUBSET];
    SUBGOAL_THEN `IMAGE (g:real^1->real^N) (closure (s DELETE m)) SUBSET
                  closure (IMAGE g (s DELETE m))` MP_TAC THENL
     [MATCH_MP_TAC IMAGE_CLOSURE_SUBSET THEN
      REWRITE_TAC[CLOSED_CLOSURE; CLOSURE_SUBSET] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `s:real^1->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CLOSURE_MINIMAL THEN
      ASM_SIMP_TAC[COMPACT_IMP_CLOSED; DELETE_SUBSET];
      ASM SET_TAC[]]]);;

let HALVES = prove
 (`!g:real^1->real^N. arc g
     ==> ?m S. S (pathstart g) INTER S (pathfinish g) = {m} /\
               !a. a = pathstart g \/ a = pathfinish g
                   ==> compact (S a) /\ S a SUBSET path_image g /\
                       a IN S a /\ m IN S a /\ ~(a = m) /\
                       connected (S a DELETE m) /\
                       m IN closure (S a DELETE m)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `h = lift(&1 / &2)` THEN
  SUBGOAL_THEN `drop h = &1 / &2` ASSUME_TAC THENL
   [ASM_MESON_TAC[LIFT_DROP]; ALL_TAC] THEN
  EXISTS_TAC `(g:real^1->real^N) h` THEN
  EXISTS_TAC `\a. if a = pathstart g then IMAGE (g:real^1->real^N)
                    (interval[vec 0,h]) else IMAGE g (interval[h,vec 1])` THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ARC_DISTINCT_ENDS) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_IMAGE; IN_SING] THEN
    X_GEN_TAC `y:real^N` THEN EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2
        (X_CHOOSE_THEN `s:real^1` STRIP_ASSUME_TAC)
        (X_CHOOSE_THEN `t:real^1` STRIP_ASSUME_TAC)) THEN
      SUBGOAL_THEN `s:real^1 = t` ASSUME_TAC THENL
       [UNDISCH_TAC `arc (g:real^1->real^N)` THEN REWRITE_TAC[arc] THEN
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1; DROP_VEC]) THEN
        ASM_REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[]];
        SUBGOAL_THEN `s:real^1 = h` (fun th -> ASM_MESON_TAC[th]) THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1; DROP_VEC]) THEN
        REWRITE_TAC[GSYM DROP_EQ] THEN ASM_MESON_TAC[REAL_LE_ANTISYM]];
      DISCH_THEN SUBST1_TAC THEN CONJ_TAC THEN EXISTS_TAC `h:real^1` THEN
      ASM_REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `a:real^N` THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[pathstart]; REWRITE_TAC[pathfinish]] THEN
  MATCH_MP_TAC HALF_LEMMA THEN ASM_REWRITE_TAC[COMPACT_INTERVAL] THEN
  ASM_REWRITE_TAC[SUBSET_INTERVAL_1; IN_INTERVAL_1; DROP_VEC;
                  GSYM DROP_EQ] THEN
  REPEAT(CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THENL
   [SUBGOAL_THEN `interval[vec 0,h] DELETE h = {t:real^1 | &0 <= drop t /\
      drop t < &1 / &2}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_DELETE; IN_INTERVAL_1; IN_ELIM_THM;
                  GSYM DROP_EQ; DROP_VEC] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN `interval[h,vec 1] DELETE h = {t:real^1 | &1 / &2 < drop t /\
      drop t <= &1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_DELETE; IN_INTERVAL_1; IN_ELIM_THM;
                  GSYM DROP_EQ; DROP_VEC] THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC]] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[GSYM IS_INTERVAL_CONNECTED_1; IS_INTERVAL_1; IN_ELIM_THM] THEN
     REAL_ARITH_TAC; ALL_TAC]) THEN
  REWRITE_TAC[CLOSURE_APPROACHABLE; IN_ELIM_THM] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THENL
   [EXISTS_TAC `lift(max (&0) (&1 / &2 - e / &2))`;
    EXISTS_TAC `lift(min (&1) (&1 / &2 + e / &2))`] THEN
  ASM_REWRITE_TAC[DIST_REAL; GSYM drop; LIFT_DROP] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* A drawing gives a star K v for each vertex v: v and the halves at v of    *)
(* its edges.  Two stars meet only in the middle M e of an edge e.           *)
(* ------------------------------------------------------------------------- *)

let PAIR_OF = prove
 (`!e a b x v:A. e = {a,b} /\ x IN e /\ v IN e /\ ~(x = v) ==> e = {x,v}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x:A = a /\ v = b \/ x = b /\ v = a` STRIP_ASSUME_TAC THENL
   [REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_binary "IN" o concl))) THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC INSERT_COMM]);;

let STARS = prove
 (`!V (E:(A->bool)->bool) p c.
     finite_simple_graph V E /\ plane_graph_embedding V E p c
     ==> ?K:A->real^2->bool M:(A->bool)->real^2.
               (!v. v IN V ==> closed (K v) /\ ~(K v = {}) /\
                  connected {x | x IN K v /\
                                 !w. w IN V /\ ~(w = v) ==> ~(x IN K w)}) /\
               (!u v. {u,v} IN E ==> u IN V /\ v IN V /\ ~(u = v)) /\
               !u v. {u,v} IN E
                     ==> M {u,v} IN K u /\ M {u,v} IN K v /\
                         (!w. w IN V /\ M {u,v} IN K w ==> w = u \/ w = v) /\
                         M {u,v} IN closure {x | x IN K u /\
                                  !w. w IN V /\ ~(w = u) ==> ~(x IN K w)}`,
  REWRITE_TAC[plane_graph_embedding; INJ; IN_UNIV] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u v:A. {u,v} IN E ==> u IN V /\ v IN V /\ ~(u = v)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SIMPLE_GRAPH_DART; IN_GRAPH_DARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `!e:A->bool. e IN E
     ==> ?u v. u IN V /\ v IN V /\ ~(u = v) /\ e = {u,v}`
  ASSUME_TAC THENL [ASM_MESON_TAC[FINITE_SIMPLE_GRAPH_EDGE]; ALL_TAC] THEN
  SUBGOAL_THEN `!e:A->bool. ?m S. e IN E
     ==> (!u v. e = {u,v} ==> S (p u) INTER S (p v) = {m:real^2}) /\
         !a. a IN e
             ==> compact (S (p a)) /\ S (p a) SUBSET c e /\
                 p a IN S (p a) /\ m IN S (p a) /\ ~(p a = m) /\
                 connected (S (p a) DELETE m) /\
                 m IN closure (S (p a) DELETE m)`
  MP_TAC THENL
   [X_GEN_TAC `e:A->bool` THEN ASM_CASES_TAC `(e:A->bool) IN E` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `?g:real^1->real^2. arc g /\ path_image g = c (e:A->bool) /\
                    {pathstart g,pathfinish g} = IMAGE p e`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPEC `g:real^1->real^2` HALVES) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:real^2` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `S:real^2->real^2->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `!a. a = pathstart g \/ a = pathfinish g <=>
                      a IN IMAGE (p:A->real^2) e`
     (fun th -> REWRITE_TAC[th; FORALL_IN_IMAGE]) THENL
     [UNDISCH_TAC `{pathstart g,pathfinish g} = IMAGE (p:A->real^2) e` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN SET_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `{pathstart g,pathfinish g} = IMAGE (p:A->real^2) e` THEN
      ASM_REWRITE_TAC[IMAGE_CLAUSES] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (can (find_term
        (fun t -> t = `(INTER):(real^2->bool)->(real^2->bool)->real^2->bool`))
        o concl)) THEN
      REWRITE_TAC[SET_RULE `{a:real^2,b} = {c,d} <=> a = c /\ b = d \/
                                              a = d /\ b = c`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_ACCEPT_TAC INTER_COMM;
      ASM_REWRITE_TAC[]];
    REWRITE_TAC[SKOLEM_THM; LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC
   [`M:(A->bool)->real^2`; `S:(A->bool)->real^2->real^2->bool`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(!u v:A. {u,v} IN E
             ==> S {u,v} (p u) INTER S {u,v} (p v) = {M {u,v}:real^2}) /\
    (!e a:A. e IN E /\ a IN e ==> compact (S e (p a):real^2->bool)) /\
    (!e a:A x:real^2. e IN E /\ a IN e /\ x IN S e (p a) ==> x IN c e) /\
    (!e a:A. e IN E /\ a IN e ==> (p a):real^2 IN S e (p a)) /\
    (!e a:A. e IN E /\ a IN e ==> M e:real^2 IN S e (p a)) /\
    (!e a:A. e IN E /\ a IN e ==> ~((p a):real^2 = M e)) /\
    (!e a:A. e IN E /\ a IN e
             ==> connected (S e (p a) DELETE M e:real^2)) /\
    (!e a:A. e IN E /\ a IN e
             ==> M e:real^2 IN closure (S e (p a) DELETE M e))`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `{u:A,v}`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN REWRITE_TAC[];
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:A->bool`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `a:A` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM SET_TAC[];
    FIRST_X_ASSUM(K ALL_TAC o SPEC `e:A->bool`) THEN STRIP_TAC] THEN
  SUBGOAL_THEN `!e:A->bool. e IN E ==> M e:real^2 IN c e` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN SUBGOAL_THEN `?a:A. a IN e` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `?u v:A. e = {u,v}` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[IN_INSERT] THEN MESON_TAC[]];
      ASM_MESON_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `!e x v:A. e IN E /\ x IN e /\ v IN e /\
                          (p:A->real^2) x IN S e (p v)
                          ==> x = v`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `x:A = v` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `e = {x:A,v}` ASSUME_TAC THENL
     [MATCH_MP_TAC PAIR_OF THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `{x:A,v} IN E` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `S {x:A,v} (p x) INTER S {x,v} (p v) = {M {x,v}:real^2} /\
                  p x IN S {x,v} (p x) /\ ~(p x = M {x,v})` MP_TAC THENL
     [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    UNDISCH_TAC `(p:A->real^2) x IN S (e:A->bool) (p v)` THEN
    ASM_REWRITE_TAC[EXTENSION; IN_INTER; IN_SING] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e e'. e IN E /\ e' IN E /\ (M:(A->bool)->real^2) e IN c e'
                       ==> e = e'`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `e:A->bool = e'` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(M:(A->bool)->real^2) e IN IMAGE p (e INTER e')` MP_TAC THENL
     [SUBGOAL_THEN `c e INTER c e' = IMAGE (p:A->real^2) (e INTER e')`
       (SUBST1_TAC o SYM) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_INTER] THEN ASM_MESON_TAC[];
      REWRITE_TAC[IN_IMAGE; IN_INTER] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  ABBREV_TAC `K = \v:A. (p:A->real^2) v INSERT
                    UNIONS {S e (p v) | e | e IN E /\ v IN e}` THEN
  SUBGOAL_THEN `!v x. x IN K v <=> x = (p:A->real^2) v \/
                  ?e:A->bool. e IN E /\ v IN e /\ x:real^2 IN S e (p v)`
  ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN REWRITE_TAC[IN_INSERT; UNIONS_GSPEC; IN_ELIM_THM] THEN
    MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!e v:A. e IN E /\ v IN e
                        ==> S e ((p:A->real^2) v):real^2->bool SUBSET c e`
  ASSUME_TAC THENL [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!e v:A. e IN E /\ v IN V /\ p v:real^2 IN c e ==> v IN e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(p:A->real^2) v IN IMAGE p (e:A->bool)` MP_TAC THENL
     [SUBGOAL_THEN `c e INTER IMAGE p V = IMAGE (p:A->real^2) e`
       (SUBST1_TAC o SYM) THENL [ASM_MESON_TAC[]; ASM SET_TAC[]];
      REWRITE_TAC[IN_IMAGE] THEN
      SUBGOAL_THEN `!x:A. x IN e ==> x IN V` MP_TAC THENL
       [ASM_MESON_TAC[finite_simple_graph; SUBSET]; ASM_MESON_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!e v:A. e IN E /\ v IN e ==> v IN V` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_simple_graph; SUBSET]; ALL_TAC] THEN
  (* where two stars meet *)
  SUBGOAL_THEN `!v w:A x:real^2. v IN V /\ w IN V /\ ~(v = w) /\
     x IN K v /\ x IN K w ==> {v,w} IN E /\ x = M {v,w}`
  (LABEL_TAC "meet") THENL
   [SUBGOAL_THEN `!v w e:A->bool. v IN V /\ e IN E /\ w IN e /\ ~(v = w)
        ==> ~(p v:real^2 IN S e ((p:A->real^2) w))` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    SUBGOAL_THEN
     `(?e:A->bool. e IN E /\ v IN e /\ x:real^2 IN S e ((p:A->real^2) v)) /\
      (?e:A->bool. e IN E /\ w IN e /\ x IN S e (p w))`
     (CONJUNCTS_THEN2 (X_CHOOSE_THEN `e:A->bool` STRIP_ASSUME_TAC)
                      (X_CHOOSE_THEN `f:A->bool` STRIP_ASSUME_TAC)) THENL
     [UNDISCH_TAC `(x:real^2) IN K (v:A)` THEN
      UNDISCH_TAC `(x:real^2) IN K (w:A)` THEN
      SUBGOAL_THEN `~((p:A->real^2) v = p w)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THEN
      DISCH_THEN(DISJ_CASES_THEN ASSUME_TAC) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `e:A->bool = f` THENL
     [SUBGOAL_THEN `e = {v:A,w}` ASSUME_TAC THENL
       [MATCH_MP_TAC PAIR_OF THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `{v:A,w} IN E` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN
       `S {v:A,w} ((p:A->real^2) v) INTER S {v,w} (p w) = {M {v,w}:real^2}`
      MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[EXTENSION; IN_INTER; IN_SING] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `x IN IMAGE (p:A->real^2) (e INTER f)` MP_TAC THENL
       [SUBGOAL_THEN `c e INTER c f = IMAGE (p:A->real^2) (e INTER f)`
         (SUBST1_TAC o SYM) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        REWRITE_TAC[IN_INTER] THEN ASM_MESON_TAC[SUBSET];
        REWRITE_TAC[IN_IMAGE; IN_INTER] THEN ASM_MESON_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v:A. {u,v} IN E ==> M {u,v}:real^2 IN K u`
  (LABEL_TAC "middle") THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN
    EXISTS_TAC `{u:A,v}` THEN ASM_REWRITE_TAC[IN_INSERT] THEN
    ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v w:A. {u,v} IN E /\ w IN V /\ M {u,v}:real^2 IN K w
                          ==> w = u \/ w = v` (LABEL_TAC "two") THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `w:A = u` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{u:A,w} IN E /\ M {u,v}:real^2 = M {u,w}`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(M:(A->bool)->real^2) {u,w} IN c {u,w}` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; IN_INSERT]; ALL_TAC] THEN
    SUBGOAL_THEN `{u:A,v} = {u,w}` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM SET_TAC[]]; ALL_TAC] THEN
  (* the star without the middles *)
  SUBGOAL_THEN `!v:A. v IN V
     ==> {x:real^2 | x IN K v /\ !w. w IN V /\ ~(w = v) ==> ~(x IN K w)} =
         (p:A->real^2) v INSERT
         UNIONS {S e (p v) DELETE M e | e | e IN E /\ v IN e}`
  (LABEL_TAC "rest") THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN GEN_REWRITE_TAC I [EXTENSION] THEN
    X_GEN_TAC `x:real^2` THEN
    REWRITE_TAC[IN_INSERT; UNIONS_GSPEC; IN_ELIM_THM; IN_DELETE] THEN
    SUBGOAL_THEN `!e:A->bool. e IN E /\ v IN e
        ==> ?w. w IN V /\ ~(w = v) /\ e = {v,w}` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `?a b:A. a IN V /\ b IN V /\ ~(a = b) /\ e = {a,b}`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `(v:A) IN e` THEN
      ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[INSERT_COMM]; ALL_TAC] THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_OR THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:A->bool` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `?w:A. w IN V /\ ~(w = v) /\ e = {v,w}`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_MESON_TAC[INSERT_COMM];
      STRIP_TAC THENL
       [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `w:A` THEN REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `{v:A,w} IN E /\ p v:real^2 = M {v,w}` MP_TAC THENL
         [ASM_MESON_TAC[]; ASM_MESON_TAC[IN_INSERT]];
        CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        X_GEN_TAC `w:A` THEN REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `{v:A,w} IN E /\ x:real^2 = M {v,w}`
        STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_MESON_TAC[SUBSET]]]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`K:A->real^2->bool`; `M:(A->bool)->real^2`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_IMP_CLOSED THEN EXPAND_TAC "K" THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC COMPACT_INSERT THEN
      MATCH_MP_TAC COMPACT_UNIONS THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[SIMPLE_IMAGE_GEN] THEN
        MATCH_MP_TAC FINITE_IMAGE THEN MATCH_MP_TAC FINITE_RESTRICT THEN
        ASM_MESON_TAC[finite_simple_graph];
        REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_MESON_TAC[]];
      ASM_MESON_TAC[NOT_IN_EMPTY];
      USE_THEN "rest" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(v:A) IN V`)]) THEN
      SUBGOAL_THEN
       `(p:A->real^2) v INSERT
        UNIONS {S e (p v) DELETE M e | e | e:A->bool IN E /\ v IN e} =
        UNIONS ({p v} INSERT {S e (p v) DELETE M e | e | e IN E /\ v IN e})`
      SUBST1_TAC THENL
       [REWRITE_TAC[UNIONS_INSERT] THEN SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC CONNECTED_UNIONS THEN
      REWRITE_TAC[FORALL_IN_INSERT; CONNECTED_SING; FORALL_IN_GSPEC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTERS] THEN
      EXISTS_TAC `(p:A->real^2) v` THEN
      REWRITE_TAC[FORALL_IN_INSERT; IN_SING; FORALL_IN_GSPEC; IN_DELETE] THEN
      ASM_MESON_TAC[]];
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[INSERT_COMM]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(u:A) IN V` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    USE_THEN "rest" (fun th ->
        REWRITE_TAC[MATCH_MP th (ASSUME `(u:A) IN V`)]) THEN
    SUBGOAL_THEN
     `M {u:A,v}:real^2 IN closure (S {u,v} ((p:A->real^2) u) DELETE M {u,v})`
    MP_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> x:real^2 IN s ==> x IN t`) THEN
    MATCH_MP_TAC SUBSET_CLOSURE THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET u ==> s SUBSET x:real^2 INSERT u`) THEN
    MATCH_MP_TAC(SET_RULE `s:real^2->bool IN f ==> s SUBSET UNIONS f`) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN EXISTS_TAC `{u:A,v}` THEN
    ASM_REWRITE_TAC[IN_INSERT]]);;

(* ------------------------------------------------------------------------- *)
(* The four colour theorem for planar graphs, drawn with arcs.               *)
(* ------------------------------------------------------------------------- *)

let FOUR_COLOR_PLANAR_GRAPH = prove_arm
 (`!V:A->bool E. planar_graph V E
                 ==> ?c:A->num. (!v. v IN V ==> c v < 4) /\
                                (!u v. {u,v} IN E ==> ~(c u = c v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[planar_graph] THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (V:A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[finite_simple_graph]; ALL_TAC] THEN
  MP_TAC(ISPECL [`V:A->bool`; `E:(A->bool)->bool`; `p:A->real^2`;
    `c:(A->bool)->real^2->bool`] STARS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `K:A->real^2->bool`
    (X_CHOOSE_THEN `M:(A->bool)->real^2` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!w. w IN V ==> closed ((K:A->real^2->bool) w) /\ ~(K w = {})`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `IMAGE (NEARER (V:A->bool) (K:A->real^2->bool)) V`
    FOUR_COLOR_MAP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[plane_map; pairwise; IMP_CONJ; RIGHT_FORALL_IMP_THM;
                FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[NEARER_OPEN; NEARER_CONNECTED]; ALL_TAC] THEN
    X_GEN_TAC `u:A` THEN DISCH_TAC THEN X_GEN_TAC `v:A` THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(u:A = v)` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; NEARER;
                IN_ELIM_THM] THEN
    ASM_MESON_TAC[REAL_LT_ANTISYM];
    REWRITE_TAC[map_colorable; FORALL_IN_IMAGE]] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:(real^2->bool)->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\v. k (NEARER (V:A->bool) (K:A->real^2->bool) v):num` THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `(u:A) IN V /\ v IN V /\ ~(u = v)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v:A. {u,v} IN E ==> M {u,v} IN closure (NEARER V K u) /\
                          ~(NEARER V (K:A->real^2->bool) u = {})`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN DISCH_TAC THEN
    MATCH_MP_TAC(MESON[NOT_IN_EMPTY; CLOSURE_EMPTY]
      `x:real^2 IN closure s ==> x IN closure s /\ ~(s = {})`) THEN
    SUBGOAL_THEN `(a:A) IN V` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `M {a:A,b} IN closure {x:real^2 | x IN K a /\
      !w. w IN V /\ ~(w = a) ==> ~(x IN K w)}` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(SET_RULE `s SUBSET t ==> x:real^2 IN s ==> x IN t`) THEN
    MATCH_MP_TAC SUBSET_CLOSURE THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^2` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`V:A->bool`; `K:A->real^2->bool`; `a:A`; `x:real^2`]
      NEARER_IN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[adjacent_regions] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[FUN_IN_IMAGE];
    ASM_MESON_TAC[FUN_IN_IMAGE];
    DISCH_TAC THEN
    SUBGOAL_THEN `~(NEARER V (K:A->real^2->bool) u = {})` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `x:real^2` o
      REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
    SUBGOAL_THEN `x IN NEARER V (K:A->real^2->bool) v` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `x IN NEARER V (K:A->real^2->bool) u` THEN
    REWRITE_TAC[NEARER; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_LT_ANTISYM];
    EXISTS_TAC `(M:(A->bool)->real^2) {u,v}` THEN REWRITE_TAC[IN_INTER] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[INSERT_COMM]; ALL_TAC] THEN
    REWRITE_TAC[IMP_CONJ; FORALL_IN_IMAGE] THEN X_GEN_TAC `w:A` THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `w:A = u \/ w = v` (fun th -> ASM_MESON_TAC[th]) THEN
    ASM_CASES_TAC `w:A = u` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(M:(A->bool)->real^2) {u,v} IN K (w:A)`
     (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC NEARER_CLOSURE THEN
    MAP_EVERY EXISTS_TAC [`V:A->bool`; `u:A`] THEN ASM_MESON_TAC[]]);;

type_invention_error := false;;

(* again only the hypothesis of the rule and the axioms of HOL Light *)

if hyp FOUR_COLOR_MAP <> [`ARM_COMPUTATION`] ||
   hyp FOUR_COLOR_PLANAR_GRAPH <> [`ARM_COMPUTATION`] ||
   length (axioms()) <> 3
then failwith "FOUR_COLOR_MAP: not proved";;
