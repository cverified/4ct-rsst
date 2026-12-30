(* ========================================================================= *)
(* Graphs with a rotation system that is PLANE (rsst.ml): minors of them are *)
(* such graphs again (DRAWN_MINOR), and a grid is one (DRAWN_GRID).  Nothing *)
(* here is about the topology of the plane.                                  *)
(* ========================================================================= *)

needs "rsst_surgery.ml";;
needs "plane_map.ml";;

type_invention_error := true;;

(* the graph with vertices V and edges E has a rotation system as in rsst.ml *)

let DRAWN = new_definition
 `DRAWN (V:A->bool) (E:(A->bool)->bool) <=>
    ?G:(A->bool)#(A->A->bool)#(A->A->A).
      PLANE G /\ VERT G = V /\ !u v. ADJ G u v <=> {u,v} IN E`;;

(* ------------------------------------------------------------------------- *)
(* Subgraphs and contractions.                                               *)
(* ------------------------------------------------------------------------- *)

let DRAWN_SUBGRAPH = prove
 (`!V E W (D:(A->bool)->bool).
     DRAWN V E /\ W SUBSET V /\ D SUBSET induced_subgraph_edges E W
     ==> DRAWN W D`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[DRAWN; SUBSET; IN_INDUCED_SUBGRAPH_EDGES] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `G:(A->bool)#(A->A->bool)#(A->A->A)` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `SUB (RESTR (G:(A->bool)#(A->A->bool)#(A->A->A))
                         (\u v. {u,v} IN D)) W` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PLANE_SUB THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] PLANE_RESTR) THEN
    EXISTS_TAC `CARD {d | d IN DARTS G /\
                          ~(\u v:A. {u,v} IN D) (FST d) (SND d)}` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[INSERT_COMM];
    REWRITE_TAC[SUB_PARTS; RESTR_PARTS] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{u:A,v}`) THEN ASM_REWRITE_TAC[] THEN
    SET_TAC[]]);;

let DRAWN_CONTRACT = prove
 (`!V E u v:A. DRAWN V E /\ {u,v} IN E
     ==> DRAWN (V DELETE u) (graph_contract_edges V E u v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DRAWN] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `G:(A->bool)#(A->A->bool)#(A->A->A)` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL [ASM_MESON_TAC[PLANE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. {x,y} IN E ==> {y,x} IN E /\ ~(x = y) /\
                                       x IN V /\ y IN V`
  ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ABBREV_TAC `R = \x y:A. {x,y} IN E /\
     ~(x = u /\ {v,y} IN E) /\ ~(y = u /\ {v,x} IN E)` THEN
  SUBGOAL_THEN `!x y:A. R x y <=> {x,y} IN E /\
     ~(x = u /\ {v,y} IN E) /\ ~(y = u /\ {v,x} IN E)`
  ASSUME_TAC THENL [EXPAND_TAC "R" THEN REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_abs o rand o rator o concl)) THEN
  EXISTS_TAC `CON (RESTR (G:(A->bool)#(A->A->bool)#(A->A->A)) R) v u` THEN
  REWRITE_TAC[CON_PARTS; RESTR_PARTS] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PLANE_CON THEN REWRITE_TAC[RESTR_PARTS] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP]
        PLANE_RESTR) THEN
      EXISTS_TAC `CARD {d:A#A | d IN DARTS G /\ ~R (FST d) (SND d)}` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    REWRITE_TAC[IN_GRAPH_CONTRACT_EDGES; IN_GRAPH_NEIGHBORS; MERGE] THEN
    REWRITE_TAC[SET_RULE `{x:A,y} = {v,w} <=> x = v /\ y = w \/
                                              x = w /\ y = v`;
                SET_RULE `{x:A,y} SUBSET V DELETE u <=>
                          x IN V /\ y IN V /\ ~(x = u) /\ ~(y = u)`] THEN
    EQ_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
      REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
      MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN
      ASM_CASES_TAC `p:A = u` THEN ASM_CASES_TAC `q:A = u` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      STRIP_TAC THENL
       [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`x:A`; `y:A`] THEN ASM_MESON_TAC[];
        CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_CASES_TAC `{v:A,w} IN E` THENL
         [MAP_EVERY EXISTS_TAC [`v:A`; `w:A`] THEN ASM_MESON_TAC[];
          MAP_EVERY EXISTS_TAC [`u:A`; `w:A`] THEN ASM_MESON_TAC[]];
        CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
        ASM_CASES_TAC `{v:A,w} IN E` THENL
         [MAP_EVERY EXISTS_TAC [`w:A`; `v:A`] THEN ASM_MESON_TAC[];
          MAP_EVERY EXISTS_TAC [`w:A`; `u:A`] THEN ASM_MESON_TAC[]]]]]);;

let DRAWN_MINOR = prove
 (`!V E W (D:(A->bool)->bool).
     graph_minor V E W D ==> DRAWN V E ==> DRAWN W D`,
  MATCH_MP_TAC graph_minor_INDUCT THEN REPEAT CONJ_TAC THENL
   [MESON_TAC[]; MESON_TAC[DRAWN_SUBGRAPH]; MESON_TAC[DRAWN_CONTRACT]]);;

(* ------------------------------------------------------------------------- *)
(* The grid.  The neighbours of (i,j) in cyclic order: right, up, left,      *)
(* down, as far as they are there.                                           *)
(* ------------------------------------------------------------------------- *)

let GRID_ADJ = new_definition
 `GRID_ADJ N (p:num#num) q <=>
    FST p <= N /\ SND p <= N /\ FST q <= N /\ SND q <= N /\
    (q = (SUC (FST p),SND p) \/ q = (FST p,SUC (SND p)) \/
     p = (SUC (FST q),SND q) \/ p = (FST q,SUC (SND q)))`;;

let GRID_NEXT = new_definition
 `GRID_NEXT N (p:num#num) q =
    let i = FST p and j = SND p in
    let r = (SUC i,j) and u = (i,SUC j) and l = (PRE i,j) and d = (i,PRE j) in
    if q = r then if j < N then u else if 0 < i then l
                  else if 0 < j then d else r
    else if q = u then if 0 < i then l else if 0 < j then d
                       else if i < N then r else u
    else if q = l /\ 0 < i then if 0 < j then d else if i < N then r
                                else if j < N then u else l
    else if i < N then r else if j < N then u else if 0 < i then l else d`;;

let GRID = new_definition
 `GRID N = (grid_vertices N,GRID_ADJ N,GRID_NEXT N)`;;

let GRID_PARTS = prove
 (`!N. VERT (GRID N) = grid_vertices N /\ ADJ (GRID N) = GRID_ADJ N /\
       NEXT (GRID N) = GRID_NEXT N`,
  REWRITE_TAC[GRID; VERT; ADJ; NEXT]);;

let GRID_ADJ_EDGE = prove
 (`!N p q. GRID_ADJ N p q <=> {p,q} IN grid_edges N`,
  REWRITE_TAC[FORALL_PAIR_THM; IN_GRID_EDGES; GRID_ADJ; PAIR_EQ;
    SET_RULE `{a:A,b} = {c,d} <=> a = c /\ b = d \/ a = d /\ b = c`] THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `i:num`; `j:num`; `k:num`; `l:num`] THEN
  EQ_TAC THENL
   [STRIP_TAC THENL
     [DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`; `j:num`];
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`i:num`; `j:num`];
      DISJ1_TAC THEN MAP_EVERY EXISTS_TAC [`k:num`; `l:num`];
      DISJ2_TAC THEN MAP_EVERY EXISTS_TAC [`k:num`; `l:num`]] THEN
    ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* the possible neighbours, and the next one for each of them *)

let GRID_CASES = prove
 (`!N i j q. GRID_ADJ N (i,j) q <=>
     i <= N /\ j <= N /\
     (i < N /\ q = (SUC i,j) \/ j < N /\ q = (i,SUC j) \/
      0 < i /\ q = (PRE i,j) \/ 0 < j /\ q = (i,PRE j))`,
  REWRITE_TAC[FORALL_PAIR_THM; GRID_ADJ; PAIR_EQ] THEN REPEAT GEN_TAC THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_ARITH_TAC);;

let GRID_NEXTS = prove
 (`(!N i j. GRID_NEXT N (i,j) (SUC i,j) =
      if j < N then (i,SUC j) else if 0 < i then (PRE i,j)
      else if 0 < j then (i,PRE j) else (SUC i,j)) /\
   (!N i j. GRID_NEXT N (i,j) (i,SUC j) =
      if 0 < i then (PRE i,j) else if 0 < j then (i,PRE j)
      else if i < N then (SUC i,j) else (i,SUC j)) /\
   (!N i j. 0 < i ==> GRID_NEXT N (i,j) (PRE i,j) =
      if 0 < j then (i,PRE j) else if i < N then (SUC i,j)
      else if j < N then (i,SUC j) else (PRE i,j)) /\
   (!N i j. 0 < j ==> GRID_NEXT N (i,j) (i,PRE j) =
      if i < N then (SUC i,j) else if j < N then (i,SUC j)
      else if 0 < i then (PRE i,j) else (i,PRE j))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GRID_NEXT; PAIR_EQ] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[FST; SND; PAIR_EQ] THEN
  ASM_SIMP_TAC[ARITH_RULE `~(i = SUC i) /\ ~(SUC i = i)`;
    ARITH_RULE `0 < i ==> ~(PRE i = SUC i) /\ ~(PRE i = i) /\ ~(i = PRE i)`]);;

let GRID_CYCLE = prove
 (`!N i j. CYCLE (GRID_NEXT N (i,j)) {q | GRID_ADJ N (i,j) q}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CYCLE; IN_ELIM_THM; GRID_CASES] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GRID_NEXTS] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`p:num#num`; `q:num#num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC(MESON[] `P 0 \/ P (SUC 0) \/ P (SUC(SUC 0)) \/
      P (SUC(SUC(SUC 0))) ==> ?k. P k`) THEN
    ASM_REWRITE_TAC[FPOW] THEN
    MAP_EVERY ASM_CASES_TAC [`i < N`; `j < N`; `0 < i`; `0 < j`] THEN
    ASM_SIMP_TAC[GRID_NEXTS] THEN ASM_MESON_TAC[]]);;

let GRID_ROTATION = prove
 (`!N. ROTATION (GRID N)`,
  GEN_TAC THEN REWRITE_TAC[ROTATION_CYCLE; GRID_PARTS;
                           FINITE_GRID_VERTICES] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_GRID_VERTICES; GRID_ADJ; PAIR_EQ] THEN
    ARITH_TAC;
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REWRITE_TAC[GRID_CYCLE]]);;

(* a set of edges with an even number on the four sides of every square is a *)
(* cut: the side of (i,j) is the parity along (0,0) ... (i,0) ... (i,j)      *)

let GRID_SQUARE = prove
 (`!N s i j. EVEN_EDGES (GRID N) s /\ i < N /\ j < N
     ==> (({(i,j),(SUC i,j)} IN s <=> {(i,SUC j),(SUC i,SUC j)} IN s) <=>
          ({(i,j),(i,SUC j)} IN s <=> {(SUC i,j),(SUC i,SUC j)} IN s))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`GRID N`; `s:(num#num->bool)->bool`;
    `{((i,SUC j),(SUC i,SUC j)),((SUC i,SUC j),(SUC i,j)),
      ((SUC i,j),(i,j)),((i,j),(i,SUC j))}`] EVEN_CLOSED) THEN
  ASM_REWRITE_TAC[GRID_ROTATION] THEN ANTS_TAC THENL
   [REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_DARTS; GRID_PARTS] THEN
    REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY; FACE; GRID_PARTS] THEN
    MP_TAC(SPECL [`N:num`; `SUC i`; `SUC j`]
      (el 2 (CONJUNCTS GRID_NEXTS))) THEN
    MP_TAC(SPECL [`N:num`; `SUC i`; `j:num`]
      (el 1 (CONJUNCTS GRID_NEXTS))) THEN
    MP_TAC(SPECL [`N:num`; `i:num`; `j:num`]
      (el 0 (CONJUNCTS GRID_NEXTS))) THEN
    MP_TAC(SPECL [`N:num`; `i:num`; `SUC j`]
      (el 3 (CONJUNCTS GRID_NEXTS))) THEN
    ASM_REWRITE_TAC[PRE; LT_0] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; GRID_ADJ; FST; SND] THEN
    REPEAT CONJ_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[INSERT_RESTRICT; NOT_IN_EMPTY; EMPTY_GSPEC; EDGE_PAIR] THEN
  SUBGOAL_THEN
   `{(SUC i,SUC j),(SUC i,j)} = {(SUC i,j),(SUC i,SUC j)} /\
    {(SUC i,j),(i,j)} = {(i,j),(SUC i,j)}`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_ACCEPT_TAC INSERT_COMM; ALL_TAC] THEN
  MAP_EVERY BOOL_CASES_TAC
   [`{(i,SUC j),(SUC i,SUC j)} IN s`; `{(SUC i,j),(SUC i,SUC j)} IN s`;
    `{(i,j:num),(SUC i,j)} IN s`; `{(i:num,j),(i,SUC j)} IN s`] THEN
  REWRITE_TAC[CARD_CLAUSES] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT] THEN
  SIMP_TAC[NOT_IN_EMPTY; PAIR_EQ] THEN
  REWRITE_TAC[ARITH_RULE `~(SUC n = n) /\ ~(n = SUC n)`; ODD]);;

let GRID_ROW = define
 `(GRID_ROW s 0 <=> F) /\
  (GRID_ROW s (SUC i) <=> ~(GRID_ROW s i <=> {(i,0),(SUC i,0)} IN s))`;;

let GRID_SIDE = define
 `(GRID_SIDE s i 0 <=> GRID_ROW s i) /\
  (GRID_SIDE s i (SUC j) <=>
     ~(GRID_SIDE s i j <=> {(i,j),(i,SUC j)} IN s))`;;

let GRID_SIDE_RIGHT = prove
 (`!N s i j. EVEN_EDGES (GRID N) s /\ i < N /\ j <= N
     ==> (GRID_SIDE s (SUC i) j <=>
          ~(GRID_SIDE s i j <=> {(i,j),(SUC i,j)} IN s))`,
  REPLICATE_TAC 3 GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[GRID_SIDE; GRID_ROW] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  MP_TAC(SPECL [`N:num`; `s:(num#num->bool)->bool`; `i:num`; `j:num`]
    GRID_SQUARE) THEN
  SUBGOAL_THEN `j < N /\ j <= N` (fun th -> ASM_REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; CONV_TAC TAUT]);;

let GRID_PLANE = prove
 (`!N. PLANE (GRID N)`,
  GEN_TAC THEN REWRITE_TAC[PLANE_EVEN; GRID_ROTATION] THEN
  X_GEN_TAC `s:(num#num->bool)->bool` THEN DISCH_TAC THEN
  EXISTS_TAC `{(i,j) | i <= N /\ j <= N /\ GRID_SIDE s i j}` THEN
  REWRITE_TAC[GRID_PARTS] THEN CONJ_TAC THENL
   [REWRITE_TAC[grid_vertices] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!p q. GRID_ADJ N p q
     ==> ({p,q} IN s <=>
          ~(GRID_SIDE s (FST p) (SND p) <=> GRID_SIDE s (FST q) (SND q)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!i j. (i < N /\ j <= N
        ==> ({(i,j),(SUC i,j)} IN s <=>
             ~(GRID_SIDE s i j <=> GRID_SIDE s (SUC i) j))) /\
       ({(i,j),(i,SUC j)} IN s <=>
        ~(GRID_SIDE s i j <=> GRID_SIDE s i (SUC j)))`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN CONJ_TAC THENL
       [STRIP_TAC THEN
        MP_TAC(SPECL [`N:num`; `s:(num#num->bool)->bool`; `i:num`; `j:num`]
          GRID_SIDE_RIGHT) THEN ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
        REWRITE_TAC[GRID_SIDE] THEN CONV_TAC TAUT];
      DISCH_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; GRID_ADJ; PAIR_EQ; FST; SND] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `k:num`; `l:num`] THEN
    STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
      is_eq (concl th) && is_var (lhs (concl th))))) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LE_SUC_LT]) THENL
     [ASM_SIMP_TAC[]; ASM_SIMP_TAC[]; ALL_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [INSERT_COMM] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [EQ_SYM_EQ] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!p q. GRID_ADJ N p q
     ==> ((p IN {(i,j) | i <= N /\ j <= N /\ GRID_SIDE s i j} <=>
           q IN {(i,j) | i <= N /\ j <= N /\ GRID_SIDE s i j}) <=>
          (GRID_SIDE s (FST p) (SND p) <=> GRID_SIDE s (FST q) (SND q)))`
  MP_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_PAIR_THM] THEN
    SIMP_TAC[GRID_ADJ]; ALL_TAC] THEN
  SPEC_TAC(`{(i,j) | i <= N /\ j <= N /\ GRID_SIDE s i j}`,
           `P:num#num->bool`) THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `s SUBSET EDGES (GRID N)` MP_TAC THENL
   [ASM_MESON_TAC[EVEN_EDGES]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; EDGES; IN_IMAGE; EXISTS_PAIR_THM; IN_DARTS; GRID_PARTS;
              EDGE_PAIR] THEN DISCH_TAC THEN
  GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `e:num#num->bool` THEN
  REWRITE_TAC[CUT; IN_ELIM_THM; GRID_PARTS; EDGE_PAIR] THEN EQ_TAC THENL
   [DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `e:num#num->bool`) THEN
    ASM_REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `k:num`; `l:num`] THEN
    STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`(i:num,j:num)`; `(k:num,l:num)`] THEN
    ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_THEN `p:num#num`
      (X_CHOOSE_THEN `q:num#num` STRIP_ASSUME_TAC)) THEN
    ASM_MESON_TAC[]]);;

let DRAWN_GRID = prove
 (`!N. DRAWN (grid_vertices N) (grid_edges N)`,
  GEN_TAC THEN REWRITE_TAC[DRAWN] THEN EXISTS_TAC `GRID N` THEN
  REWRITE_TAC[GRID_PLANE; GRID_PARTS; GRID_ADJ_EDGE]);;

type_invention_error := false;;
