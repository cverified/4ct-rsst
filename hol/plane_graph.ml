(* ========================================================================= *)
(* Finite simple graphs, their minors, and planar graphs drawn with arcs.    *)
(*                                                                           *)
(* This is not ours: these are the definitions and lemmas that we need from  *)
(* Autoformalization/planar_graph.ml in https://github.com/CakeML/candle     *)
(* (version of 2026-11-05), copied unchanged, 1300 of its 95000 lines.  The  *)
(* license of HOL Light applies.  Its theorems about planarity are not used. *)
(*                                                                           *)
(* The original is in https://github.com/jrh13/hol-light, under the same name. *)
(* ========================================================================= *)

(* the order of a new session: codes.ml leaves int before real *)

prioritize_real();;
prioritize_num();;

needs "Multivariate/paths.ml";;
needs "Library/rstc.ml";;

type_invention_error := false;;
prioritize_real();;

let finite_simple_graph = new_definition
 `finite_simple_graph (V:A->bool) (E:(A->bool)->bool) <=>
        FINITE V /\
        FINITE E /\
        !e. e IN E ==> e SUBSET V /\ e HAS_SIZE 2`;;

let FINITE_SIMPLE_GRAPH_EDGE = prove
 (`!V E e.
        finite_simple_graph (V:A->bool) E /\ e IN E
        ==> ?u v. u IN V /\ v IN V /\ ~(u = v) /\ e = {u,v}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_simple_graph] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(e:A->bool) SUBSET V` (LABEL_TAC "subset") THENL
   [ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e:A->bool) HAS_SIZE 2` MP_TAC THENL
   [ASM_MESON_TAC[];
    REWRITE_TAC[HAS_SIZE_CONV `(e:A->bool) HAS_SIZE 2`]] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A`
   (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`u:A`; `v:A`] THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "subset" MP_TAC THEN ASM SET_TAC[]);;

let induced_subgraph_edges = new_definition
 `induced_subgraph_edges (E:(A->bool)->bool) W =
        {e | e IN E /\ e SUBSET W}`;;

let IN_INDUCED_SUBGRAPH_EDGES = prove
 (`!E W e:A->bool.
        e IN induced_subgraph_edges E W <=> e IN E /\ e SUBSET W`,
  REWRITE_TAC[induced_subgraph_edges; IN_ELIM_THM]);;

let FINITE_SIMPLE_GRAPH_INDUCED_SUBGRAPH = prove
 (`!V E W.
        finite_simple_graph (V:A->bool) E /\ W SUBSET V
        ==> finite_simple_graph W (induced_subgraph_edges E W)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[finite_simple_graph] THEN
  INTRO_TAC "(finite_vertices finite_edges edge) subset" THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `V:A->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `E:(A->bool)->bool` THEN
    ASM_REWRITE_TAC[SUBSET; IN_INDUCED_SUBGRAPH_EDGES] THEN MESON_TAC[];
    X_GEN_TAC `e:A->bool` THEN
    REWRITE_TAC[IN_INDUCED_SUBGRAPH_EDGES] THEN
    INTRO_TAC "old_edge edge_subset" THEN
    SUBGOAL_THEN `(e:A->bool) SUBSET V /\ e HAS_SIZE 2`
    (CONJUNCTS_THEN2 (LABEL_TAC "old_subset") (LABEL_TAC "size")) THENL
     [USE_THEN "edge" MATCH_MP_TAC THEN USE_THEN "old_edge" ACCEPT_TAC;
      ASM_REWRITE_TAC[]]]);;

let complete_graph_edges = new_definition
 `complete_graph_edges (V:A->bool) =
        {e | e SUBSET V /\ e HAS_SIZE 2}`;;

let IN_COMPLETE_GRAPH_EDGES = prove
 (`!V e:A->bool.
        e IN complete_graph_edges V <=> e SUBSET V /\ e HAS_SIZE 2`,
  REWRITE_TAC[complete_graph_edges; IN_ELIM_THM]);;

let FINITE_COMPLETE_GRAPH_EDGES = prove
 (`!V:A->bool. FINITE V ==> FINITE(complete_graph_edges V)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{e:A->bool | e SUBSET V}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_POWERSET THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[complete_graph_edges; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]]);;

let FINITE_SIMPLE_GRAPH_EQ = prove
 (`!V E.
        finite_simple_graph (V:A->bool) E <=>
        FINITE V /\ E SUBSET complete_graph_edges V`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[finite_simple_graph] THEN
    INTRO_TAC "finite_vertices finite_edges edge" THEN CONJ_TAC THENL
     [USE_THEN "finite_vertices" ACCEPT_TAC;
      REWRITE_TAC[SUBSET] THEN X_GEN_TAC `e:A->bool` THEN
      DISCH_THEN(LABEL_TAC "in_edges") THEN
      REWRITE_TAC[IN_COMPLETE_GRAPH_EDGES] THEN
      USE_THEN "edge" (fun th ->
        MATCH_MP_TAC(SPEC `e:A->bool` th)) THEN
      USE_THEN "in_edges" ACCEPT_TAC];
    INTRO_TAC "finite subset" THEN REWRITE_TAC[finite_simple_graph] THEN
    CONJ_TAC THENL
     [USE_THEN "finite" ACCEPT_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `complete_graph_edges (V:A->bool)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_COMPLETE_GRAPH_EDGES THEN
        USE_THEN "finite" ACCEPT_TAC;
        USE_THEN "subset" ACCEPT_TAC];
      X_GEN_TAC `e:A->bool` THEN DISCH_THEN(LABEL_TAC "edge") THEN
      SUBGOAL_THEN `e IN complete_graph_edges (V:A->bool)` MP_TAC THENL
       [USE_THEN "subset" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
        DISCH_THEN MATCH_MP_TAC THEN USE_THEN "edge" ACCEPT_TAC;
        REWRITE_TAC[IN_COMPLETE_GRAPH_EDGES] THEN
        DISCH_THEN ACCEPT_TAC]]]);;

let dart_edge = new_definition
 `dart_edge (d:A#A) = {FST d,SND d}`;;

let graph_darts = new_definition
 `graph_darts (E:(A->bool)->bool) = {d | dart_edge d IN E}`;;

let graph_neighbors = new_definition
 `graph_neighbors (E:(A->bool)->bool) u = {v | {u,v} IN E}`;;

let DART_EDGE_PAIR = prove
 (`!u v:A. dart_edge(u,v) = {u,v}`,
  REWRITE_TAC[dart_edge; FST; SND]);;

let IN_GRAPH_DARTS = prove
 (`!E u v.
        (u:A,v) IN graph_darts E <=> {u,v} IN E`,
  REWRITE_TAC[graph_darts; IN_ELIM_THM; DART_EDGE_PAIR]);;

let FINITE_SIMPLE_GRAPH_DART = prove
 (`!V E u v.
        finite_simple_graph (V:A->bool) E /\
        (u,v) IN graph_darts E
        ==> u IN V /\ v IN V /\ ~(u = v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_GRAPH_DARTS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{u:A,v} SUBSET V` (LABEL_TAC "subset") THENL
   [ASM_MESON_TAC[finite_simple_graph];
    ALL_TAC] THEN
  SUBGOAL_THEN `({u:A,v}:A->bool) HAS_SIZE 2` MP_TAC THENL
   [ASM_MESON_TAC[finite_simple_graph];
    REWRITE_TAC[HAS_SIZE_CONV `({u:A,v}:A->bool) HAS_SIZE 2`]] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A`
   (X_CHOOSE_THEN `b:A` STRIP_ASSUME_TAC)) THEN
  USE_THEN "subset" MP_TAC THEN ASM SET_TAC[]);;

let IN_GRAPH_NEIGHBORS = prove
 (`!E u v:A.
        v IN graph_neighbors E u <=> {u,v} IN E`,
  REWRITE_TAC[graph_neighbors; IN_ELIM_THM]);;

let FINITE_SIMPLE_GRAPH_NEIGHBOR = prove
 (`!V E u v.
        finite_simple_graph (V:A->bool) E /\
        v IN graph_neighbors E u
        ==> u IN V /\ v IN V /\ ~(u = v)`,
  REWRITE_TAC[IN_GRAPH_NEIGHBORS; GSYM IN_GRAPH_DARTS] THEN
  MESON_TAC[FINITE_SIMPLE_GRAPH_DART]);;

let plane_graph_embedding = new_definition
 `plane_graph_embedding
      (V:A->bool) (E:(A->bool)->bool)
      (p:A->real^2) (c:(A->bool)->real^2->bool) <=>
        INJ p V UNIV /\
        (!e. e IN E
             ==> ?g:real^1->real^2.
                    arc g /\
                    path_image g = c e /\
                    {pathstart g,pathfinish g} = IMAGE p e) /\
        (!e. e IN E
             ==> c e INTER IMAGE p V = IMAGE p e) /\
        (!e e'. e IN E /\ e' IN E /\ ~(e = e')
                 ==> c e INTER c e' = IMAGE p (e INTER e'))`;;

let planar_graph = new_definition
 `planar_graph (V:A->bool) (E:(A->bool)->bool) <=>
        finite_simple_graph V E /\
        ?p c. plane_graph_embedding V E p c`;;

let outgoing_darts = new_definition
 `outgoing_darts (E:(A->bool)->bool) u =
        {d | d IN graph_darts E /\ FST d = u}`;;

let IN_OUTGOING_DARTS = prove
 (`!E u d:A#A.
        d IN outgoing_darts E u <=>
        d IN graph_darts E /\ FST d = u`,
  REWRITE_TAC[outgoing_darts; IN_ELIM_THM]);;

let IN_OUTGOING_DARTS_PAIR = prove
 (`!E u v:A.
        (u,v) IN outgoing_darts E u <=> {u,v} IN E`,
  REWRITE_TAC[IN_OUTGOING_DARTS; IN_GRAPH_DARTS; FST]);;

let graph_reachable = new_definition
 `graph_reachable (E:(A->bool)->bool) u v <=>
        RTC (\x y. {x,y} IN E) u v`;;

let connected_graph = new_definition
 `connected_graph (V:A->bool) (E:(A->bool)->bool) <=>
        !u v. u IN V /\ v IN V ==> graph_reachable E u v`;;

let GRAPH_REACHABLE_REFL = prove
 (`!E u:A. graph_reachable E u u`,
  REWRITE_TAC[graph_reachable; RTC_REFL]);;

let GRAPH_EDGE_IMP_REACHABLE = prove
 (`!E u v:A. {u,v} IN E ==> graph_reachable E u v`,
  REWRITE_TAC[graph_reachable] THEN MESON_TAC[RTC_INC]);;

let GRAPH_REACHABLE_TRANS = prove
 (`!E u v w:A.
        graph_reachable E u v /\ graph_reachable E v w
        ==> graph_reachable E u w`,
  REWRITE_TAC[graph_reachable] THEN MESON_TAC[RTC_TRANS]);;

let GRAPH_REACHABLE_SYM = prove
 (`!E u v:A. graph_reachable E u v ==> graph_reachable E v u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[graph_reachable] THEN
  DISCH_TAC THEN
  MATCH_MP_TAC
   (SPECL [`u:A`; `v:A`]
    (MATCH_MP (REWRITE_RULE[]
      (ISPEC `\x y:A. {x,y} IN E` RTC_SYM))
     (prove
       (`!x y:A. {x,y} IN E ==> {y,x} IN E`,
        MESON_TAC[SET_RULE `{x:A,y} = {y,x}`])))) THEN
  ASM_REWRITE_TAC[]);;

let GRAPH_REACHABLE_CLOSED = prove
 (`!E W u v:A.
        (!x y. x IN W /\ {x,y} IN E ==> y IN W) /\
        graph_reachable E u v /\
        u IN W
        ==> v IN W`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "closed")
   (CONJUNCTS_THEN2 (LABEL_TAC "reachable") (LABEL_TAC "member"))) THEN
  SUBGOAL_THEN
   `RTC (\x y:A. {x,y} IN E) u v`
  (LABEL_TAC "rtc") THENL
   [USE_THEN "reachable"
     (ACCEPT_TAC o REWRITE_RULE[graph_reachable]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y:A. RTC (\x y. {x,y} IN E) x y
             ==> (x IN W ==> y IN W)`
  (fun induction_th ->
    MP_TAC(SPECL [`u:A`; `v:A`] induction_th) THEN
    ASM_REWRITE_TAC[]) THEN
  MATCH_MP_TAC RTC_INDUCT THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "edge") THEN
    DISCH_THEN(LABEL_TAC "x_member") THEN
    USE_THEN "closed" (MATCH_MP_TAC o SPECL [`x:A`; `y:A`]) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[];
    MESON_TAC[]]);;

let CONNECTED_GRAPH_CROSSING_EDGE = prove
 (`!V E W u:A.
        finite_simple_graph V E /\
        connected_graph V E /\
        W SUBSET V /\
        u IN W /\
        ~(W = V)
        ==> ?x y. x IN V DIFF W /\ y IN W /\ {x,y} IN E`,
  REPEAT GEN_TAC THEN INTRO_TAC "graph connected subset root proper" THEN
  SUBGOAL_THEN `?v:A. v IN V /\ ~(v IN W)`
  (X_CHOOSE_THEN `v:A`
   (CONJUNCTS_THEN2 (LABEL_TAC "v_vertex") (LABEL_TAC "v_outside"))) THENL
   [ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `graph_reachable E (u:A) v`
  (LABEL_TAC "reachable") THENL
   [USE_THEN "connected" MP_TAC THEN
    REWRITE_TAC[connected_graph] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    USE_THEN "subset" MP_TAC THEN REWRITE_TAC[SUBSET] THEN
    DISCH_THEN(MP_TAC o SPEC `u:A`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_THEN(LABEL_TAC "no_crossing") THEN
  SUBGOAL_THEN
   `!x y:A. x IN W /\ {x,y} IN E ==> y IN W`
  (LABEL_TAC "closed") THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    INTRO_TAC "x_inside edge" THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(LABEL_TAC "y_outside") THEN
    USE_THEN "no_crossing" (MATCH_MP_TAC o NOT_ELIM) THEN
    MAP_EVERY EXISTS_TAC [`y:A`; `x:A`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(y:A) IN V` (LABEL_TAC "y_vertex") THENL
     [MP_TAC(ISPECL
       [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `y:A`]
      FINITE_SIMPLE_GRAPH_DART) THEN
      ASM_REWRITE_TAC[IN_GRAPH_DARTS] THEN MESON_TAC[];
      ASM_REWRITE_TAC[IN_DIFF] THEN
      SUBGOAL_THEN `{y:A,x} = {x,y}` SUBST1_TAC THENL
       [SET_TAC[];
        USE_THEN "edge" ACCEPT_TAC]];
    ALL_TAC] THEN
  USE_THEN "v_outside" (MATCH_MP_TAC o NOT_ELIM) THEN
  MATCH_MP_TAC(ISPECL
   [`E:(A->bool)->bool`; `W:A->bool`; `u:A`; `v:A`]
   GRAPH_REACHABLE_CLOSED) THEN
  ASM_REWRITE_TAC[]);;

let GRAPH_REACHABLE_EMPTY = prove
 (`!u v:A.
        graph_reachable ({}:(A->bool)->bool) u v <=> u = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[graph_reachable] THEN
  ONCE_REWRITE_TAC[RTC_CASES_R] THEN
  REWRITE_TAC[NOT_IN_EMPTY]);;

let GRAPH_REACHABLE_MONO = prove
  (`!E E' u v:A.
        E SUBSET E' /\ graph_reachable E u v
        ==> graph_reachable E' u v`,
  REPEAT GEN_TAC THEN INTRO_TAC "subset reachable" THEN
  USE_THEN "reachable" MP_TAC THEN
  REWRITE_TAC[graph_reachable] THEN
  DISCH_THEN(LABEL_TAC "rtc") THEN
  REWRITE_TAC[graph_reachable] THEN
  MP_TAC(ISPECL
   [`\x y:A. {x,y} IN E`; `\x y:A. {x,y} IN E'`]
   RTC_MONO) THEN
  ANTS_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(LABEL_TAC "edge") THEN
    USE_THEN "subset" MP_TAC THEN
    USE_THEN "edge" MP_TAC THEN SET_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`u:A`; `v:A`]) THEN
    ASM_REWRITE_TAC[]]);;

let CONNECTED_GRAPH_MONO = prove
 (`!V E E'.
        connected_graph (V:A->bool) E /\ E SUBSET E'
        ==> connected_graph V E'`,
  REPEAT GEN_TAC THEN INTRO_TAC "connected subset" THEN
  REWRITE_TAC[connected_graph] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
  INTRO_TAC "u_vertex v_vertex" THEN
  MATCH_MP_TAC(ISPECL
   [`E:(A->bool)->bool`; `E':(A->bool)->bool`; `u:A`; `v:A`]
   GRAPH_REACHABLE_MONO) THEN
  CONJ_TAC THENL
   [USE_THEN "subset" ACCEPT_TAC;
    USE_THEN "connected" MP_TAC THEN
    REWRITE_TAC[connected_graph] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:A`; `v:A`]) THEN
    ASM_REWRITE_TAC[]]);;

let CONNECTED_GRAPH_EMPTY_EDGES_SINGLETON = prove
 (`!W u:A.
        connected_graph W {} /\ u IN W
        ==> W = {u}`,
  REPEAT GEN_TAC THEN INTRO_TAC "connected root" THEN
  REWRITE_TAC[EXTENSION; IN_SING] THEN X_GEN_TAC `v:A` THEN
  EQ_TAC THENL
   [DISCH_THEN(LABEL_TAC "vertex") THEN
    USE_THEN "connected" MP_TAC THEN
    REWRITE_TAC[connected_graph] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:A`; `v:A`]) THEN
    ASM_REWRITE_TAC[GRAPH_REACHABLE_EMPTY] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN USE_THEN "root" ACCEPT_TAC]);;

let FINITE_SIMPLE_GRAPH_SINGLETON_EDGES_EMPTY = prove
 (`!E:(A->bool)->bool. !u:A.
        finite_simple_graph {u} E
        ==> E = {}`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "graph") THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
  X_GEN_TAC `e:A->bool` THEN DISCH_THEN(LABEL_TAC "edge") THEN
  MP_TAC(ISPECL
   [`{u:A}:A->bool`; `E:(A->bool)->bool`; `e:A->bool`]
   FINITE_SIMPLE_GRAPH_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  INTRO_TAC "@a b. a_vertex b_vertex distinct edge_pair" THEN
  ASM_MESON_TAC[IN_SING]);;

let PAIR_HAS_SIZE_2 = prove
 (`!u v:A. ({u,v}:A->bool) HAS_SIZE 2 <=> ~(u = v)`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `u:A = v` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[HAS_SIZE; FINITE_INSERT; FINITE_EMPTY;
               CARD_CLAUSES; IN_SING; NOT_IN_EMPTY] THEN
  ARITH_TAC);;

let GRAPH_REACHABLE_CHAIN_FROM_FIRST = prove
 (`!E:(A->bool)->bool. !w:num->A. !m.
        (!i. i + 1 < m ==> {w i,w(i + 1)} IN E)
        ==> !i. i < m ==> graph_reachable E (w 0) (w i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "chain") THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN MATCH_ACCEPT_TAC GRAPH_REACHABLE_REFL;
    DISCH_THEN(LABEL_TAC "index") THEN
    MATCH_MP_TAC(ISPECL
     [`E:(A->bool)->bool`; `(w:num->A) 0`; `(w:num->A) i`;
      `(w:num->A) (SUC i)`]
     GRAPH_REACHABLE_TRANS) THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      REWRITE_TAC[graph_reachable] THEN
      MATCH_MP_TAC(CONJUNCT1(SPEC
       `(\(x:A) (y:A). {x,y} IN E)` RTC_RULES)) THEN
      BETA_TAC THEN ASM_MESON_TAC[ADD1]]]);;

let graph_contract_vertex = new_definition
 `graph_contract_vertex (u:A) v x = if x = u then v else x`;;

let graph_contract_edges = new_definition
 `graph_contract_edges
    (V:A->bool) (E:(A->bool)->bool) u v =
      induced_subgraph_edges E (V DELETE u) UNION
      IMAGE (\w:A. {v,w}) (graph_neighbors E u DELETE v)`;;

let IN_GRAPH_CONTRACT_EDGES = prove
 (`!V E u v e:A->bool.
        e IN graph_contract_edges V E u v <=>
        (e IN E /\ e SUBSET V DELETE u) \/
        ?w. w IN graph_neighbors E u /\ ~(w = v) /\ e = {v,w}`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[graph_contract_edges; IN_UNION;
              IN_INDUCED_SUBGRAPH_EDGES; IN_IMAGE; IN_DELETE] THEN
  MESON_TAC[]);;

let FINITE_SIMPLE_GRAPH_CONTRACT = prove
 (`!V E u v:A.
        finite_simple_graph V E /\
        u IN V /\ v IN V /\ ~(u = v)
        ==> finite_simple_graph
             (V DELETE u) (graph_contract_edges V E u v)`,
  REPEAT GEN_TAC THEN INTRO_TAC "graph u_vertex v_vertex distinct" THEN
  REWRITE_TAC[FINITE_SIMPLE_GRAPH_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[FINITE_DELETE] THEN
    USE_THEN "graph" MP_TAC THEN
    REWRITE_TAC[finite_simple_graph] THEN MESON_TAC[];
    REWRITE_TAC[graph_contract_edges; UNION_SUBSET] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INDUCED_SUBGRAPH_EDGES;
                  IN_COMPLETE_GRAPH_EDGES] THEN
      X_GEN_TAC `e:A->bool` THEN INTRO_TAC "edge subset" THEN
      CONJ_TAC THENL
       [USE_THEN "subset" ACCEPT_TAC;
        USE_THEN "graph" MP_TAC THEN
        REWRITE_TAC[finite_simple_graph] THEN ASM_MESON_TAC[]];
      REWRITE_TAC[SUBSET; IN_IMAGE; IN_COMPLETE_GRAPH_EDGES] THEN
      X_GEN_TAC `e:A->bool` THEN
      INTRO_TAC "@w. edge_value neighbor" THEN
      USE_THEN "edge_value" SUBST1_TAC THEN
      USE_THEN "neighbor" MP_TAC THEN REWRITE_TAC[IN_DELETE] THEN
      INTRO_TAC "u_neighbor not_v" THEN
      MP_TAC(ISPECL
       [`V:A->bool`; `E:(A->bool)->bool`; `u:A`; `w:A`]
       FINITE_SIMPLE_GRAPH_NEIGHBOR) THEN
      ASM_REWRITE_TAC[] THEN
      INTRO_TAC "w_vertex not_u" THEN CONJ_TAC THENL
       [ASM SET_TAC[];
        REWRITE_TAC[PAIR_HAS_SIZE_2] THEN ASM_MESON_TAC[]]]]);;

let GRAPH_CONTRACT_EDGE_HOMOMORPHISM = prove
 (`!V E u v x y:A.
        finite_simple_graph V E /\
        u IN V /\ v IN V /\ ~(u = v) /\
        {x,y} IN E
        ==> graph_contract_vertex u v x =
            graph_contract_vertex u v y \/
            {graph_contract_vertex u v x,
             graph_contract_vertex u v y}
            IN graph_contract_edges V E u v`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "graph u_vertex v_vertex distinct edge" THEN
  MP_TAC(ISPECL
   [`V:A->bool`; `E:(A->bool)->bool`; `x:A`; `y:A`]
   FINITE_SIMPLE_GRAPH_DART) THEN
  ASM_REWRITE_TAC[IN_GRAPH_DARTS] THEN
  INTRO_TAC "x_vertex y_vertex xy_distinct" THEN
  ASM_CASES_TAC `(x:A) = u` THENL
   [SUBGOAL_THEN `~((y:A) = u)` (LABEL_TAC "y_not_u") THENL
     [ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[graph_contract_vertex] THEN
    ASM_CASES_TAC `(y:A) = v` THENL
     [ASM_REWRITE_TAC[];
      DISJ2_TAC THEN REWRITE_TAC[IN_GRAPH_CONTRACT_EDGES] THEN
      DISJ2_TAC THEN EXISTS_TAC `y:A` THEN
      ASM_REWRITE_TAC[IN_GRAPH_NEIGHBORS] THEN ASM_MESON_TAC[]];
    ASM_CASES_TAC `(y:A) = u` THENL
     [ASM_REWRITE_TAC[graph_contract_vertex] THEN
      ASM_CASES_TAC `(x:A) = v` THENL
       [ASM_REWRITE_TAC[];
        DISJ2_TAC THEN REWRITE_TAC[IN_GRAPH_CONTRACT_EDGES] THEN
        DISJ2_TAC THEN EXISTS_TAC `x:A` THEN
        ASM_REWRITE_TAC[IN_GRAPH_NEIGHBORS] THEN
        ASM_MESON_TAC[SET_RULE `{u:A,x} = {x,u}`]];
      ASM_REWRITE_TAC[graph_contract_vertex] THEN
      REWRITE_TAC[IN_GRAPH_CONTRACT_EDGES] THEN
      DISJ1_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[]]]);;

let GRAPH_REACHABLE_HOMOMORPHISM = prove
 (`!E:(A->bool)->bool. !D:(B->bool)->bool. !f:A->B. !x y.
        (!a b. {a,b} IN E ==> f a = f b \/ {f a,f b} IN D) /\
        graph_reachable E x y
        ==> graph_reachable D (f x) (f y)`,
  REPEAT GEN_TAC THEN INTRO_TAC "homomorphism reachable" THEN
  USE_THEN "reachable" (MP_TAC o REWRITE_RULE[graph_reachable]) THEN
  SPEC_TAC(`y:A`,`y:A`) THEN SPEC_TAC(`x:A`,`x:A`) THEN
  MATCH_MP_TAC RTC_INDUCT THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
    DISCH_THEN(LABEL_TAC "edge") THEN
    USE_THEN "homomorphism" (fun h ->
     USE_THEN "edge" (fun eth ->
      MP_TAC(MATCH_MP (SPECL [`a:A`; `b:A`] h)
                      (REWRITE_RULE[] eth)))) THEN
    DISCH_THEN(DISJ_CASES_THEN2 (LABEL_TAC "same")
      (LABEL_TAC "mapped_edge")) THENL
     [ASM_REWRITE_TAC[GRAPH_REACHABLE_REFL];
      MATCH_MP_TAC GRAPH_EDGE_IMP_REACHABLE THEN
      USE_THEN "mapped_edge" ACCEPT_TAC];
    X_GEN_TAC `a:A` THEN MATCH_ACCEPT_TAC GRAPH_REACHABLE_REFL;
    MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `c:A`] THEN
    MATCH_ACCEPT_TAC GRAPH_REACHABLE_TRANS]);;

let CONNECTED_GRAPH_CONTRACT = prove
 (`!V E u v:A.
        finite_simple_graph V E /\
        connected_graph V E /\
        u IN V /\ v IN V /\ ~(u = v)
        ==> connected_graph
             (V DELETE u) (graph_contract_edges V E u v)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "graph connected u_vertex v_vertex distinct" THEN
  REWRITE_TAC[connected_graph] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  INTRO_TAC "x_vertex y_vertex" THEN
  SUBGOAL_THEN `graph_reachable (E:(A->bool)->bool) x y`
  (LABEL_TAC "reachable") THENL
   [USE_THEN "connected" MP_TAC THEN REWRITE_TAC[connected_graph] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY (fun name -> USE_THEN name MP_TAC)
     ["x_vertex"; "y_vertex"] THEN
    REWRITE_TAC[IN_DELETE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`E:(A->bool)->bool`;
    `graph_contract_edges (V:A->bool) E u v`;
    `graph_contract_vertex (u:A) v`; `x:A`; `y:A`]
   GRAPH_REACHABLE_HOMOMORPHISM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`a:A`; `b:A`] THEN
      DISCH_THEN(LABEL_TAC "edge") THEN
      MATCH_MP_TAC(ISPECL
       [`V:A->bool`; `E:(A->bool)->bool`; `u:A`; `v:A`;
        `a:A`; `b:A`]
       GRAPH_CONTRACT_EDGE_HOMOMORPHISM) THEN
      ASM_REWRITE_TAC[];
      USE_THEN "reachable" ACCEPT_TAC];
    MAP_EVERY (fun name -> USE_THEN name MP_TAC)
     ["x_vertex"; "y_vertex"] THEN
    SIMP_TAC[graph_contract_vertex; IN_DELETE]]);;

let CONNECTED_GRAPH_NONEMPTY_EDGE_OUTGOING_DART = prove
 (`!V:A->bool. !E:(A->bool)->bool. !u:A.
        finite_simple_graph V E /\
        connected_graph V E /\
        u IN V /\
        ~(E = {})
        ==> ?d:A#A. d IN outgoing_darts E u`,
  REPEAT GEN_TAC THEN INTRO_TAC "graph connected vertex edges_nonempty" THEN
  SUBGOAL_THEN `{u:A} SUBSET V` (LABEL_TAC "singleton_subset") THENL
   [ASM_REWRITE_TAC[SING_SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `~({u:A} = V)` (LABEL_TAC "singleton_proper") THENL
   [DISCH_THEN(LABEL_TAC "singleton") THEN
    USE_THEN "edges_nonempty" (MATCH_MP_TAC o NOT_ELIM) THEN
    MATCH_MP_TAC(ISPECL
     [`E:(A->bool)->bool`; `u:A`]
     FINITE_SIMPLE_GRAPH_SINGLETON_EDGES_EMPTY) THEN
    USE_THEN "graph" MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP
   (ISPECL
    [`V:A->bool`; `E:(A->bool)->bool`; `{u:A}:A->bool`; `u:A`]
    CONNECTED_GRAPH_CROSSING_EDGE)
   (end_itlist CONJ
    [ASSUME `finite_simple_graph (V:A->bool) E`;
     ASSUME `connected_graph (V:A->bool) E`;
     ASSUME `{u:A} SUBSET V`;
     SET_RULE `(u:A) IN {u}`;
     ASSUME `~({u:A} = V)`])) THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A`
   (X_CHOOSE_THEN `y:A`
    (CONJUNCTS_THEN2 (LABEL_TAC "x_outside")
     (CONJUNCTS_THEN2 (LABEL_TAC "y_singleton")
      (LABEL_TAC "edge"))))) THEN
  EXISTS_TAC `(u:A,x:A)` THEN
  REWRITE_TAC[IN_OUTGOING_DARTS_PAIR] THEN
  USE_THEN "y_singleton" MP_TAC THEN
  REWRITE_TAC[IN_SING] THEN DISCH_THEN SUBST_ALL_TAC THEN
  SUBGOAL_THEN `{u:A,x} = {x,u}` SUBST1_TAC THENL
   [SET_TAC[];
    USE_THEN "edge" ACCEPT_TAC]);;

let graph_minor_RULES,
    graph_minor_INDUCT,
    graph_minor_CASES = new_inductive_definition
 `(!V E.
        finite_simple_graph (V:A->bool) E
        ==> graph_minor V E V E) /\
  (!V E W F W' F'.
        graph_minor (V:A->bool) E W F /\
        W' SUBSET W /\
        F' SUBSET induced_subgraph_edges F W'
        ==> graph_minor V E W' F') /\
  (!V E W F u v.
        graph_minor (V:A->bool) E W F /\
        {u,v} IN F
        ==> graph_minor
             V E (W DELETE u) (graph_contract_edges W F u v))`;;

let GRAPH_MINOR_REFL = prove
 (`!V E.
        finite_simple_graph (V:A->bool) E
        ==> graph_minor V E V E`,
  MESON_TAC[graph_minor_RULES]);;

let GRAPH_MINOR_SUBGRAPH = prove
 (`!V E W F W' F'.
        graph_minor (V:A->bool) E W F /\
        W' SUBSET W /\
        F' SUBSET induced_subgraph_edges F W'
        ==> graph_minor V E W' F'`,
  MESON_TAC[graph_minor_RULES]);;

let GRAPH_MINOR_CONTRACT = prove
 (`!V E W F u v.
        graph_minor (V:A->bool) E W F /\
        {u,v} IN F
        ==> graph_minor
             V E (W DELETE u) (graph_contract_edges W F u v)`,
  MESON_TAC[graph_minor_RULES]);;

let GRAPH_MINOR_TRANS = prove
 (`!V E W F X H.
        graph_minor (V:A->bool) E W F /\
        graph_minor W F X H
        ==> graph_minor V E X H`,
  SUBGOAL_THEN
   `!W F X H.
        graph_minor (W:A->bool) F X H
        ==> !V E. graph_minor V E W F ==> graph_minor V E X H`
  MP_TAC THENL
   [MATCH_MP_TAC graph_minor_INDUCT THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC
       [`S:A->bool`; `G:(A->bool)->bool`] THEN
      DISCH_TAC THEN
      MAP_EVERY X_GEN_TAC
       [`V:A->bool`; `E:(A->bool)->bool`] THEN
      DISCH_THEN ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
       [`S:A->bool`; `G:(A->bool)->bool`;
        `W:A->bool`; `D:(A->bool)->bool`;
        `W':A->bool`; `D':(A->bool)->bool`] THEN
      INTRO_TAC "induction vertices edges" THEN
      MAP_EVERY X_GEN_TAC
       [`V:A->bool`; `E:(A->bool)->bool`] THEN
      DISCH_THEN(LABEL_TAC "left_minor") THEN
      MATCH_MP_TAC(ISPECL
       [`V:A->bool`; `E:(A->bool)->bool`;
        `W:A->bool`; `D:(A->bool)->bool`;
        `W':A->bool`; `D':(A->bool)->bool`]
       GRAPH_MINOR_SUBGRAPH) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "induction" MATCH_MP_TAC THEN
      USE_THEN "left_minor" ACCEPT_TAC;
      MAP_EVERY X_GEN_TAC
       [`S:A->bool`; `G:(A->bool)->bool`;
        `W:A->bool`; `D:(A->bool)->bool`; `u:A`; `v:A`] THEN
      INTRO_TAC "induction edge" THEN
      MAP_EVERY X_GEN_TAC
       [`V:A->bool`; `E:(A->bool)->bool`] THEN
      DISCH_THEN(LABEL_TAC "left_minor") THEN
      MATCH_MP_TAC(ISPECL
       [`V:A->bool`; `E:(A->bool)->bool`;
        `W:A->bool`; `D:(A->bool)->bool`; `u:A`; `v:A`]
       GRAPH_MINOR_CONTRACT) THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "induction" MATCH_MP_TAC THEN
      USE_THEN "left_minor" ACCEPT_TAC];
    MESON_TAC[]]);;

let graph_branch_model = new_definition
 `graph_branch_model
    (V:A->bool) (E:(A->bool)->bool)
    (W:A->bool) (D:(A->bool)->bool) (B:A->A->bool) <=>
      (!x. x IN W
           ==> x IN B x /\
               B x SUBSET V /\
               connected_graph
                (B x) (induced_subgraph_edges E (B x))) /\
      (!x y. x IN W /\ y IN W /\ ~(x = y)
             ==> DISJOINT (B x) (B y)) /\
      (!x y. {x,y} IN D
             ==> ?a b. a IN B x /\ b IN B y /\ {a,b} IN E)`;;

let INDUCED_SUBGRAPH_EDGES_VERTEX_MONO = prove
 (`!E:(A->bool)->bool. !S U:A->bool.
        S SUBSET U
        ==> induced_subgraph_edges E S SUBSET
            induced_subgraph_edges E U`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[SUBSET; IN_INDUCED_SUBGRAPH_EDGES] THEN
  MESON_TAC[SUBSET_TRANS]);;

let GRAPH_CONTRACT_EDGES_INDUCED_SUBSET = prove
 (`!V E S u v:A.
        finite_simple_graph V E /\
        S SUBSET V /\
        u IN S /\
        v IN S /\
        ~(u = v)
        ==> graph_contract_edges S (induced_subgraph_edges E S) u v
            SUBSET
            induced_subgraph_edges
             (graph_contract_edges V E u v) (S DELETE u)`,
  REPEAT GEN_TAC THEN INTRO_TAC "graph subset u_member v_member distinct" THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `e:A->bool` THEN
  REWRITE_TAC[IN_GRAPH_CONTRACT_EDGES] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (CONJUNCTS_THEN2 (LABEL_TAC "old_edge")
    (LABEL_TAC "old_endpoints"))
   (X_CHOOSE_THEN `w:A`
    (CONJUNCTS_THEN2 (LABEL_TAC "local_neighbor")
     (CONJUNCTS_THEN2 (LABEL_TAC "w_not_v")
      (LABEL_TAC "edge_value"))))) THEN
  REWRITE_TAC[IN_INDUCED_SUBGRAPH_EDGES] THENL
   [USE_THEN "old_edge" MP_TAC THEN
    REWRITE_TAC[IN_INDUCED_SUBGRAPH_EDGES] THEN
    INTRO_TAC "edge _" THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_GRAPH_CONTRACT_EDGES] THEN DISJ1_TAC THEN
      CONJ_TAC THENL
       [USE_THEN "edge" ACCEPT_TAC;
        REWRITE_TAC[SUBSET; IN_DELETE] THEN X_GEN_TAC `z:A` THEN
        DISCH_THEN(LABEL_TAC "z_edge") THEN CONJ_TAC THENL
         [USE_THEN "subset" (fun subset_th ->
           USE_THEN "old_endpoints" (fun endpoints_th ->
            USE_THEN "z_edge" (fun z_th ->
             ACCEPT_TAC(MATCH_MP
              (SPEC `z:A` (REWRITE_RULE[SUBSET] subset_th))
              (CONJUNCT1(REWRITE_RULE[IN_DELETE]
               (MATCH_MP
                (SPEC `z:A` (REWRITE_RULE[SUBSET] endpoints_th))
                z_th)))))));
          USE_THEN "old_endpoints" (fun endpoints_th ->
           USE_THEN "z_edge" (fun z_th ->
            ACCEPT_TAC(CONJUNCT2(REWRITE_RULE[IN_DELETE]
             (MATCH_MP
              (SPEC `z:A` (REWRITE_RULE[SUBSET] endpoints_th))
              z_th)))))]];
      USE_THEN "old_endpoints" ACCEPT_TAC];
    USE_THEN "local_neighbor" MP_TAC THEN
    REWRITE_TAC[IN_GRAPH_NEIGHBORS; IN_INDUCED_SUBGRAPH_EDGES] THEN
    INTRO_TAC "edge edge_endpoints" THEN
    SUBGOAL_THEN `(w:A) IN graph_neighbors E u`
    (LABEL_TAC "global_neighbor") THENL
     [REWRITE_TAC[IN_GRAPH_NEIGHBORS] THEN USE_THEN "edge" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((w:A) = u)` (LABEL_TAC "w_not_u") THENL
     [MP_TAC(ISPECL
       [`V:A->bool`; `E:(A->bool)->bool`; `u:A`; `w:A`]
       FINITE_SIMPLE_GRAPH_NEIGHBOR) THEN
      ASM_REWRITE_TAC[] THEN MESON_TAC[];
      ALL_TAC] THEN
    USE_THEN "edge_value" SUBST1_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_GRAPH_CONTRACT_EDGES] THEN DISJ2_TAC THEN
      EXISTS_TAC `w:A` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SET_RULE
       `{v:A,w} SUBSET S DELETE u <=>
        v IN S /\ ~(v = u) /\ w IN S /\ ~(w = u)`] THEN
      REPEAT CONJ_TAC THENL
       [USE_THEN "v_member" ACCEPT_TAC;
        USE_THEN "distinct" MP_TAC THEN MESON_TAC[];
        USE_THEN "edge_endpoints" MP_TAC THEN SET_TAC[];
        USE_THEN "w_not_u" ACCEPT_TAC]]]);;

let INDUCED_SUBGRAPH_EDGES_CONTRACT_AWAY_SUBSET = prove
 (`!V E S u v:A.
        S SUBSET V /\
        ~(u IN S)
        ==> induced_subgraph_edges E S SUBSET
            induced_subgraph_edges
             (graph_contract_edges V E u v) S`,
  REPEAT GEN_TAC THEN INTRO_TAC "subset away" THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `e:A->bool` THEN
  REWRITE_TAC[IN_INDUCED_SUBGRAPH_EDGES] THEN
  INTRO_TAC "edge endpoints" THEN
  REWRITE_TAC[IN_INDUCED_SUBGRAPH_EDGES] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_GRAPH_CONTRACT_EDGES] THEN DISJ1_TAC THEN
    CONJ_TAC THENL
     [USE_THEN "edge" ACCEPT_TAC;
      REWRITE_TAC[SUBSET; IN_DELETE] THEN X_GEN_TAC `z:A` THEN
      DISCH_THEN(LABEL_TAC "z_edge") THEN CONJ_TAC THENL
       [USE_THEN "subset" (fun subset_th ->
         USE_THEN "endpoints" (fun endpoints_th ->
          USE_THEN "z_edge" (fun z_th ->
           ACCEPT_TAC(MATCH_MP
            (SPEC `z:A` (REWRITE_RULE[SUBSET] subset_th))
            (MATCH_MP
             (SPEC `z:A` (REWRITE_RULE[SUBSET] endpoints_th))
             z_th)))));
        DISCH_THEN(LABEL_TAC "z_eq_u") THEN
        USE_THEN "away" (MATCH_MP_TAC o NOT_ELIM) THEN
        USE_THEN "z_eq_u" SUBST_ALL_TAC THEN
        USE_THEN "endpoints" (fun endpoints_th ->
         USE_THEN "z_edge" (fun z_th ->
          ACCEPT_TAC(MATCH_MP
           (SPEC `u:A` (REWRITE_RULE[SUBSET] endpoints_th))
           z_th)))]];
    USE_THEN "endpoints" ACCEPT_TAC]);;

let CONNECTED_GRAPH_INDUCED_CONTRACT = prove
 (`!V E S u v:A.
        finite_simple_graph V E /\
        S SUBSET V /\
        connected_graph S (induced_subgraph_edges E S) /\
        u IN S /\
        v IN S /\
        ~(u = v)
        ==> connected_graph
             (S DELETE u)
             (induced_subgraph_edges
               (graph_contract_edges V E u v) (S DELETE u))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "graph subset connected u_member v_member distinct" THEN
  MATCH_MP_TAC CONNECTED_GRAPH_MONO THEN
  EXISTS_TAC
   `graph_contract_edges
     (S:A->bool) (induced_subgraph_edges E S) u v` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONNECTED_GRAPH_CONTRACT THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC FINITE_SIMPLE_GRAPH_INDUCED_SUBGRAPH THEN
    EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC GRAPH_CONTRACT_EDGES_INDUCED_SUBSET THEN
    ASM_REWRITE_TAC[]]);;

let CONNECTED_GRAPH_INDUCED_CONTRACT_AWAY = prove
 (`!V E S u v:A.
        S SUBSET V /\
        connected_graph S (induced_subgraph_edges E S) /\
        ~(u IN S)
        ==> connected_graph
             S
             (induced_subgraph_edges
               (graph_contract_edges V E u v) S)`,
  REPEAT GEN_TAC THEN INTRO_TAC "subset connected away" THEN
  MATCH_MP_TAC CONNECTED_GRAPH_MONO THEN
  EXISTS_TAC `induced_subgraph_edges (E:(A->bool)->bool) S` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC INDUCED_SUBGRAPH_EDGES_CONTRACT_AWAY_SUBSET THEN
  ASM_REWRITE_TAC[]);;

let GRAPH_CONTRACT_VERTEX_BRANCH_MEMBER = prove
 (`!V E W D B x z u v a:A.
        graph_branch_model V E W D B /\
        x IN W /\
        z IN W /\
        u IN B x /\
        v IN B x /\
        ~(u = v) /\
        a IN B z
        ==> graph_contract_vertex u v a IN B z DELETE u`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[graph_branch_model] THEN
  INTRO_TAC
   "(_ disjoint_model _) x_vertex z_vertex u_member v_member distinct \
    a_member" THEN
  ASM_CASES_TAC `(a:A) = u` THENL
   [SUBGOAL_THEN `(z:A) = x` (LABEL_TAC "same_branch") THENL
     [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
      DISCH_THEN(LABEL_TAC "different_branch") THEN
      USE_THEN "disjoint_model" (MP_TAC o SPECL [`x:A`; `z:A`]) THEN
      ASM_REWRITE_TAC[DISJOINT] THEN
      USE_THEN "a_member" MP_TAC THEN
      USE_THEN "u_member" MP_TAC THEN
      ASM SET_TAC[];
      USE_THEN "same_branch" SUBST_ALL_TAC THEN
      ASM_REWRITE_TAC[graph_contract_vertex; IN_DELETE]];
    ASM_REWRITE_TAC[graph_contract_vertex; IN_DELETE]]);;

let GRAPH_BRANCH_MODEL_CONTRACT_SOURCE = prove
 (`!V E W D B x u v:A.
        finite_simple_graph V E /\
        finite_simple_graph W D /\
        graph_branch_model V E W D B /\
        x IN W /\
        u IN B x /\
        ~(u = x) /\
        v IN B x /\
        {u,v} IN E
        ==> graph_branch_model
             (V DELETE u) (graph_contract_edges V E u v) W D
             (\z:A. B z DELETE u)`,
  REPEAT GEN_TAC THEN
  INTRO_TAC
   "source_graph target_graph model \
    x_vertex u_member u_not_root v_member contracted_edge" THEN
  USE_THEN "model" MP_TAC THEN
  REWRITE_TAC[graph_branch_model] THEN
  INTRO_TAC "vertices_model disjoint_model edge_model" THEN
  SUBGOAL_THEN
   `(u:A) IN V /\ (v:A) IN V /\ ~(u = v)`
  (CONJUNCTS_THEN2 (LABEL_TAC "u_vertex")
   (CONJUNCTS_THEN2 (LABEL_TAC "v_vertex")
    (LABEL_TAC "distinct"))) THENL
   [MP_TAC(ISPECL
     [`V:A->bool`; `E:(A->bool)->bool`; `u:A`; `v:A`]
     FINITE_SIMPLE_GRAPH_DART) THEN
    ASM_REWRITE_TAC[IN_GRAPH_DARTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((u:A) IN W)` (LABEL_TAC "u_not_target") THENL
   [DISCH_THEN(LABEL_TAC "u_target") THEN
    USE_THEN "vertices_model" (fun th ->
     USE_THEN "u_target" (fun uth ->
      MP_TAC(MATCH_MP (SPEC `u:A` th) uth))) THEN
    INTRO_TAC "u_root _ _" THEN
    USE_THEN "disjoint_model" (MP_TAC o SPECL [`x:A`; `u:A`]) THEN
    ANTS_TAC THENL
     [ASM_MESON_TAC[];
      REWRITE_TAC[DISJOINT] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[graph_branch_model] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `z:A` THEN DISCH_THEN(LABEL_TAC "z_vertex") THEN
    USE_THEN "vertices_model" (fun th ->
     USE_THEN "z_vertex" (fun zth ->
      MP_TAC(MATCH_MP (SPEC `z:A` th) zth))) THEN
    INTRO_TAC "z_root z_subset z_connected" THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[IN_DELETE] THEN CONJ_TAC THENL
       [USE_THEN "z_root" ACCEPT_TAC;
        DISCH_THEN(LABEL_TAC "z_eq_u") THEN
        USE_THEN "u_not_target" (MATCH_MP_TAC o NOT_ELIM) THEN
        USE_THEN "z_eq_u" (fun th -> REWRITE_TAC[GSYM th]) THEN
        USE_THEN "z_vertex" ACCEPT_TAC];
      REWRITE_TAC[SUBSET; IN_DELETE] THEN X_GEN_TAC `a:A` THEN
      INTRO_TAC "a_member a_not_u" THEN CONJ_TAC THENL
       [USE_THEN "z_subset" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        USE_THEN "a_member" ACCEPT_TAC;
        USE_THEN "a_not_u" ACCEPT_TAC];
      ASM_CASES_TAC `(z:A) = x` THENL
       [UNDISCH_TAC `(z:A) = x` THEN DISCH_THEN SUBST_ALL_TAC THEN
        MATCH_MP_TAC CONNECTED_GRAPH_INDUCED_CONTRACT THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "source_graph" ACCEPT_TAC;
          USE_THEN "z_subset" ACCEPT_TAC;
          USE_THEN "z_connected" ACCEPT_TAC;
          USE_THEN "u_member" ACCEPT_TAC;
          USE_THEN "v_member" ACCEPT_TAC;
          USE_THEN "distinct" ACCEPT_TAC];
        SUBGOAL_THEN `~((u:A) IN B (z:A))`
        (LABEL_TAC "u_not_in_z") THENL
         [DISCH_THEN(LABEL_TAC "u_in_z") THEN
          USE_THEN "disjoint_model" (MP_TAC o SPECL [`x:A`; `z:A`]) THEN
          ANTS_TAC THENL
           [ASM_MESON_TAC[];
            ALL_TAC] THEN
          DISCH_THEN(LABEL_TAC "xz_disjoint") THEN
          USE_THEN "xz_disjoint" MP_TAC THEN
          USE_THEN "u_member" MP_TAC THEN
          USE_THEN "u_in_z" MP_TAC THEN
          POP_ASSUM_LIST(K ALL_TAC) THEN
          REWRITE_TAC[DISJOINT] THEN SET_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `((B:A->A->bool) (z:A)) DELETE (u:A) = B z`
        (fun th -> REWRITE_TAC[th]) THENL
         [MATCH_MP_TAC(SET_RULE `~((u:A) IN s) ==> s DELETE u = s`) THEN
          USE_THEN "u_not_in_z" ACCEPT_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC CONNECTED_GRAPH_INDUCED_CONTRACT_AWAY THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "z_subset" ACCEPT_TAC;
          USE_THEN "z_connected" ACCEPT_TAC;
          USE_THEN "u_not_in_z" ACCEPT_TAC]]];
    MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN
    INTRO_TAC "p_vertex q_vertex different" THEN
    MATCH_MP_TAC(SET_RULE
     `DISJOINT (s:A->bool) t
      ==> DISJOINT (s DELETE u) (t DELETE u)`) THEN
    USE_THEN "disjoint_model" (fun th ->
     MATCH_MP_TAC(SPECL [`p:A`; `q:A`] th)) THEN
    REPEAT CONJ_TAC THENL
     [USE_THEN "p_vertex" ACCEPT_TAC;
      USE_THEN "q_vertex" ACCEPT_TAC;
      USE_THEN "different" ACCEPT_TAC];
    MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN
    DISCH_THEN(LABEL_TAC "target_edge") THEN
    SUBGOAL_THEN
     `(p:A) IN W /\ (q:A) IN W /\ ~(p = q)`
    (CONJUNCTS_THEN2 (LABEL_TAC "p_vertex")
     (CONJUNCTS_THEN2 (LABEL_TAC "q_vertex")
      (LABEL_TAC "pq_distinct"))) THENL
     [MP_TAC(ISPECL
       [`W:A->bool`; `D:(A->bool)->bool`; `p:A`; `q:A`]
       FINITE_SIMPLE_GRAPH_DART) THEN
      ASM_REWRITE_TAC[IN_GRAPH_DARTS];
      ALL_TAC] THEN
    USE_THEN "edge_model" (fun th ->
     USE_THEN "target_edge" (fun eth ->
      MP_TAC(MATCH_MP (SPECL [`p:A`; `q:A`] th) eth))) THEN
    INTRO_TAC "@a b. a_member b_member edge" THEN
    SUBGOAL_THEN
     `graph_contract_vertex (u:A) v a IN
        (B:A->A->bool) (p:A) DELETE u /\
      graph_contract_vertex u v b IN B (q:A) DELETE u`
    (CONJUNCTS_THEN2 (LABEL_TAC "a_mapped")
     (LABEL_TAC "b_mapped")) THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC GRAPH_CONTRACT_VERTEX_BRANCH_MEMBER THEN
        MAP_EVERY EXISTS_TAC
         [`V:A->bool`; `E:(A->bool)->bool`;
          `W:A->bool`; `D:(A->bool)->bool`; `x:A`] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "model" ACCEPT_TAC;
          USE_THEN "x_vertex" ACCEPT_TAC;
          USE_THEN "p_vertex" ACCEPT_TAC;
          USE_THEN "u_member" ACCEPT_TAC;
          USE_THEN "v_member" ACCEPT_TAC;
          USE_THEN "distinct" ACCEPT_TAC;
          USE_THEN "a_member" ACCEPT_TAC];
        MATCH_MP_TAC GRAPH_CONTRACT_VERTEX_BRANCH_MEMBER THEN
        MAP_EVERY EXISTS_TAC
         [`V:A->bool`; `E:(A->bool)->bool`;
          `W:A->bool`; `D:(A->bool)->bool`; `x:A`] THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "model" ACCEPT_TAC;
          USE_THEN "x_vertex" ACCEPT_TAC;
          USE_THEN "q_vertex" ACCEPT_TAC;
          USE_THEN "u_member" ACCEPT_TAC;
          USE_THEN "v_member" ACCEPT_TAC;
          USE_THEN "distinct" ACCEPT_TAC;
          USE_THEN "b_member" ACCEPT_TAC]];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`V:A->bool`; `E:(A->bool)->bool`; `u:A`; `v:A`;
      `a:A`; `b:A`] GRAPH_CONTRACT_EDGE_HOMOMORPHISM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(DISJ_CASES_THEN2 (LABEL_TAC "same")
      (LABEL_TAC "mapped_edge")) THENL
     [SUBGOAL_THEN
       `DISJOINT
         (((B:A->A->bool) (p:A)) DELETE (u:A))
         (B (q:A) DELETE u)`
      (LABEL_TAC "mapped_disjoint") THENL
       [MATCH_MP_TAC(SET_RULE
         `DISJOINT (s:A->bool) t
          ==> DISJOINT (s DELETE u) (t DELETE u)`) THEN
        USE_THEN "disjoint_model" (fun th ->
         MATCH_MP_TAC(SPECL [`p:A`; `q:A`] th)) THEN
        REPEAT CONJ_TAC THENL
         [USE_THEN "p_vertex" ACCEPT_TAC;
          USE_THEN "q_vertex" ACCEPT_TAC;
          USE_THEN "pq_distinct" ACCEPT_TAC];
        USE_THEN "mapped_disjoint" MP_TAC THEN
        USE_THEN "a_mapped" MP_TAC THEN
        USE_THEN "b_mapped" MP_TAC THEN
        USE_THEN "same" MP_TAC THEN
        REWRITE_TAC[DISJOINT] THEN SET_TAC[]];
      MAP_EVERY EXISTS_TAC
       [`graph_contract_vertex (u:A) v a`;
        `graph_contract_vertex (u:A) v b`] THEN
      ASM_REWRITE_TAC[]]]);;

let CONNECTED_GRAPH_INDUCED_VERTEX_EDGE = prove
 (`!V E S x u:A.
        finite_simple_graph V E /\
        S SUBSET V /\
        connected_graph S (induced_subgraph_edges E S) /\
        x IN S /\
        u IN S /\
        ~(u = x)
        ==> ?v. v IN S /\ {u,v} IN E`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "graph subset connected root u_member u_not_root" THEN
  SUBGOAL_THEN
   `finite_simple_graph
     (S:A->bool) (induced_subgraph_edges E S)`
  (LABEL_TAC "induced_graph") THENL
   [MATCH_MP_TAC FINITE_SIMPLE_GRAPH_INDUCED_SUBGRAPH THEN
    EXISTS_TAC `V:A->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `~(induced_subgraph_edges (E:(A->bool)->bool) S = {})`
  (LABEL_TAC "edges_nonempty") THENL
   [DISCH_THEN(LABEL_TAC "edges_empty") THEN
    USE_THEN "connected" (fun cth ->
     USE_THEN "edges_empty" (fun eth ->
      MP_TAC(MATCH_MP
       (ISPECL [`S:A->bool`; `x:A`]
        CONNECTED_GRAPH_EMPTY_EDGES_SINGLETON)
       (CONJ (REWRITE_RULE[eth] cth)
             (ASSUME `(x:A) IN S`))))) THEN
    DISCH_THEN(LABEL_TAC "singleton") THEN
    USE_THEN "u_member" MP_TAC THEN
    USE_THEN "singleton" (fun th -> REWRITE_TAC[th; IN_SING]) THEN
    DISCH_THEN(LABEL_TAC "u_eq_x") THEN
    USE_THEN "u_not_root" (MATCH_MP_TAC o NOT_ELIM) THEN
    USE_THEN "u_eq_x" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`S:A->bool`; `induced_subgraph_edges E S:(A->bool)->bool`; `u:A`]
   CONNECTED_GRAPH_NONEMPTY_EDGE_OUTGOING_DART) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A#A` (LABEL_TAC "outgoing")) THEN
  MP_TAC(ISPEC `d:A#A` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:A`
   (X_CHOOSE_THEN `v:A` SUBST_ALL_TAC)) THEN
  USE_THEN "outgoing" MP_TAC THEN
  REWRITE_TAC[IN_OUTGOING_DARTS; IN_GRAPH_DARTS; FST] THEN
  INTRO_TAC "edge a_eq_u" THEN
  USE_THEN "a_eq_u" SUBST_ALL_TAC THEN
  USE_THEN "edge" MP_TAC THEN
  REWRITE_TAC[IN_INDUCED_SUBGRAPH_EDGES] THEN
  INTRO_TAC "edge endpoints" THEN
  EXISTS_TAC `v:A` THEN CONJ_TAC THENL
   [USE_THEN "endpoints"
     (ACCEPT_TAC o MATCH_MP
       (SET_RULE `{u:A,v} SUBSET S ==> v IN S`));
    USE_THEN "edge" ACCEPT_TAC]);;

let GRAPH_BRANCH_MODEL_IMP_MINOR = prove
 (`!V E W D B.
        finite_simple_graph (V:A->bool) E /\
        finite_simple_graph W D /\
        graph_branch_model V E W D B
        ==> graph_minor V E W D`,
  SUBGOAL_THEN
   `!n. !V E W D B.
        finite_simple_graph (V:A->bool) E /\
        finite_simple_graph W D /\
        graph_branch_model V E W D B /\
        CARD V = n
        ==> graph_minor V E W D`
  MP_TAC THENL
   [MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN
    DISCH_THEN(LABEL_TAC "induction") THEN
    REPEAT GEN_TAC THEN
    INTRO_TAC "source_graph target_graph model card" THEN
    USE_THEN "model" MP_TAC THEN
    REWRITE_TAC[graph_branch_model] THEN
    INTRO_TAC "vertices_model disjoint_model edge_model" THEN
    ASM_CASES_TAC `!x:A. x IN W ==> B x = {x}` THENL
     [FIRST_X_ASSUM(LABEL_TAC "singleton_model") THEN
      MATCH_MP_TAC GRAPH_MINOR_SUBGRAPH THEN
      MAP_EVERY EXISTS_TAC
       [`V:A->bool`; `E:(A->bool)->bool`] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC GRAPH_MINOR_REFL THEN
        USE_THEN "source_graph" ACCEPT_TAC;
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:A` THEN
        DISCH_THEN(LABEL_TAC "p_vertex") THEN
        USE_THEN "vertices_model" (fun th ->
         USE_THEN "p_vertex" (fun pth ->
          MP_TAC(MATCH_MP (SPEC `p:A` th) pth))) THEN
        INTRO_TAC "p_root p_subset _" THEN
        USE_THEN "p_subset" (MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
        USE_THEN "p_root" ACCEPT_TAC;
        REWRITE_TAC[SUBSET] THEN X_GEN_TAC `e:A->bool` THEN
        DISCH_THEN(LABEL_TAC "target_edge") THEN
        MP_TAC(ISPECL
         [`W:A->bool`; `D:(A->bool)->bool`; `e:A->bool`]
         FINITE_SIMPLE_GRAPH_EDGE) THEN
        ASM_REWRITE_TAC[] THEN
        INTRO_TAC "@p q. p_vertex q_vertex pq_distinct edge_value" THEN
        USE_THEN "edge_value" SUBST_ALL_TAC THEN
        REWRITE_TAC[IN_INDUCED_SUBGRAPH_EDGES] THEN CONJ_TAC THENL
         [USE_THEN "edge_model" (fun th ->
           USE_THEN "target_edge" (fun eth ->
            MP_TAC(MATCH_MP (SPECL [`p:A`; `q:A`] th) eth))) THEN
          INTRO_TAC "@a b. a_member b_member edge" THEN
          USE_THEN "singleton_model" (fun th ->
           USE_THEN "p_vertex" (fun pth ->
            MP_TAC(MATCH_MP (SPEC `p:A` th) pth))) THEN
          DISCH_THEN(LABEL_TAC "p_branch") THEN
          USE_THEN "singleton_model" (fun th ->
           USE_THEN "q_vertex" (fun qth ->
            MP_TAC(MATCH_MP (SPEC `q:A` th) qth))) THEN
          DISCH_THEN(LABEL_TAC "q_branch") THEN
          USE_THEN "a_member" MP_TAC THEN
          USE_THEN "b_member" MP_TAC THEN
          USE_THEN "p_branch" (fun th -> REWRITE_TAC[th; IN_SING]) THEN
          USE_THEN "q_branch" (fun th -> REWRITE_TAC[th; IN_SING]) THEN
          DISCH_THEN SUBST_ALL_TAC THEN
          DISCH_THEN SUBST_ALL_TAC THEN
          USE_THEN "edge" ACCEPT_TAC;
          USE_THEN "p_vertex" MP_TAC THEN
          USE_THEN "q_vertex" MP_TAC THEN SET_TAC[]]];
      UNDISCH_TAC `~(!x:A. x IN W ==> B x = {x})` THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
      INTRO_TAC "@x. x_vertex nontrivial" THEN
      USE_THEN "vertices_model" (fun th ->
       USE_THEN "x_vertex" (fun xth ->
        MP_TAC(MATCH_MP (SPEC `x:A` th) xth))) THEN
      INTRO_TAC "x_root x_subset x_connected" THEN
      SUBGOAL_THEN `?u:A. u IN B x /\ ~(u = x)`
      MP_TAC THENL
       [USE_THEN "nontrivial" MP_TAC THEN
        USE_THEN "x_root" MP_TAC THEN
        POP_ASSUM_LIST(K ALL_TAC) THEN SET_TAC[];
        INTRO_TAC "@u. u_member u_not_root"] THEN
      MP_TAC(ISPECL
       [`V:A->bool`; `E:(A->bool)->bool`; `B (x:A):A->bool`;
        `x:A`; `u:A`] CONNECTED_GRAPH_INDUCED_VERTEX_EDGE) THEN
      ASM_REWRITE_TAC[] THEN
      INTRO_TAC "@v. v_member contracted_edge" THEN
      SUBGOAL_THEN
       `(u:A) IN V /\ (v:A) IN V /\ ~(u = v)`
      (CONJUNCTS_THEN2 (LABEL_TAC "u_vertex")
       (CONJUNCTS_THEN2 (LABEL_TAC "v_vertex")
        (LABEL_TAC "distinct"))) THENL
       [MP_TAC(ISPECL
         [`V:A->bool`; `E:(A->bool)->bool`; `u:A`; `v:A`]
         FINITE_SIMPLE_GRAPH_DART) THEN
        ASM_REWRITE_TAC[IN_GRAPH_DARTS];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `finite_simple_graph
         ((V:A->bool) DELETE u) (graph_contract_edges V E u v)`
      (LABEL_TAC "contracted_graph") THENL
       [MATCH_MP_TAC FINITE_SIMPLE_GRAPH_CONTRACT THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `graph_branch_model
         ((V:A->bool) DELETE u) (graph_contract_edges V E u v) W D
         (\z:A. B z DELETE u)`
      (LABEL_TAC "contracted_model") THENL
       [MATCH_MP_TAC GRAPH_BRANCH_MODEL_CONTRACT_SOURCE THEN
        MAP_EVERY EXISTS_TAC [`x:A`] THEN
        ASM_REWRITE_TAC[] THEN
        USE_THEN "model" ACCEPT_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `CARD((V:A->bool) DELETE u) < n`
      (LABEL_TAC "decreases") THENL
       [USE_THEN "card" (fun th -> REWRITE_TAC[GSYM th]) THEN
        MATCH_MP_TAC CARD_PSUBSET THEN CONJ_TAC THENL
         [USE_THEN "u_vertex" MP_TAC THEN
          POP_ASSUM_LIST(K ALL_TAC) THEN SET_TAC[];
          USE_THEN "source_graph"
           (ACCEPT_TAC o CONJUNCT1 o
            REWRITE_RULE[finite_simple_graph])];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `graph_minor
         ((V:A->bool) DELETE u) (graph_contract_edges V E u v) W D`
      (LABEL_TAC "tail_minor") THENL
       [USE_THEN "induction" (fun th ->
         USE_THEN "decreases" (fun dth ->
          MATCH_MP_TAC
           (SPECL
             [`(V:A->bool) DELETE u`;
              `graph_contract_edges V E u v:(A->bool)->bool`;
              `W:A->bool`; `D:(A->bool)->bool`;
              `\z:A. (B:A->A->bool) z DELETE (u:A)`]
             (MATCH_MP
              (SPEC `CARD((V:A->bool) DELETE u)` th)
              dth)))) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC GRAPH_MINOR_TRANS THEN
      MAP_EVERY EXISTS_TAC
       [`(V:A->bool) DELETE u`;
        `graph_contract_edges V E u v:(A->bool)->bool`] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC GRAPH_MINOR_CONTRACT THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC GRAPH_MINOR_REFL THEN
        USE_THEN "source_graph" ACCEPT_TAC;
        USE_THEN "tail_minor" ACCEPT_TAC]];
    DISCH_THEN(LABEL_TAC "induction") THEN
    REPEAT GEN_TAC THEN INTRO_TAC "source_graph target_graph model" THEN
    USE_THEN "induction"
     (MATCH_MP_TAC o SPECL
       [`CARD(V:A->bool)`; `V:A->bool`; `E:(A->bool)->bool`;
        `W:A->bool`; `D:(A->bool)->bool`; `B:A->A->bool`]) THEN
    ASM_REWRITE_TAC[]]);;

let FINITE_SIMPLE_GRAPH_IMAGE_INJ = prove
 (`!f:A->B. !V E.
        INJ f V (:B) /\
        finite_simple_graph V E
        ==> finite_simple_graph
             (IMAGE f V) (IMAGE (IMAGE f) E)`,
  REPEAT GEN_TAC THEN INTRO_TAC "injective graph" THEN
  USE_THEN "graph" MP_TAC THEN
  REWRITE_TAC[finite_simple_graph] THEN
  INTRO_TAC "finite_vertices finite_edges edge" THEN
  REWRITE_TAC[finite_simple_graph] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_IMAGE THEN
    USE_THEN "finite_vertices" ACCEPT_TAC;
    MATCH_MP_TAC FINITE_IMAGE THEN
    USE_THEN "finite_edges" ACCEPT_TAC;
    X_GEN_TAC `d:B->bool` THEN
    REWRITE_TAC[IN_IMAGE] THEN
    INTRO_TAC "@e. edge_image old_edge" THEN
    USE_THEN "edge_image" SUBST1_TAC THEN
    SUBGOAL_THEN `(e:A->bool) SUBSET V /\ e HAS_SIZE 2`
    (CONJUNCTS_THEN2 (LABEL_TAC "edge_subset") (LABEL_TAC "edge_size")) THENL
     [USE_THEN "edge" MATCH_MP_TAC THEN
      USE_THEN "old_edge" ACCEPT_TAC;
      CONJ_TAC THENL
       [MATCH_MP_TAC IMAGE_SUBSET THEN
        USE_THEN "edge_subset" ACCEPT_TAC;
        MATCH_MP_TAC HAS_SIZE_IMAGE_INJ THEN
        CONJ_TAC THENL
         [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
          INTRO_TAC "x_edge y_edge same" THEN
          USE_THEN "injective" MP_TAC THEN
          REWRITE_TAC[INJ; IN_UNIV] THEN
          ASM_MESON_TAC[SUBSET];
          USE_THEN "edge_size" ACCEPT_TAC]]]]);;
