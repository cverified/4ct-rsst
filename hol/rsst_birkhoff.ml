(* ========================================================================= *)
(* RSST (2.1), after Birkhoff: a minimal counterexample is an internally     *)
(* 6-connected triangulation.                                                *)
(* ========================================================================= *)

needs "rsst_short.ml";;

type_invention_error := true;;

let gG = `G:(A->bool)#(A->A->bool)#(A->A->A)`;;

(* ------------------------------------------------------------------------- *)
(* A new edge u w across the corner u v w of a region.                       *)
(* ------------------------------------------------------------------------- *)

let CHORD = new_definition
 `CHORD (G:(A->bool)#(A->A->bool)#(A->A->A)) u v w =
    (VERT G,
     (\x y. ADJ G x y \/ x = u /\ y = w \/ x = w /\ y = u),
     (\x. if x = u
          then JOIN {y | ADJ G u y} w (PREV G u v) (NEXT G u) (\z. z)
          else if x = w then JOIN {y | ADJ G w y} u v (NEXT G w) (\z. z)
          else NEXT G x))`;;

let CHORD_PARTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     VERT (CHORD G u v w) = VERT G /\
     (!x y. ADJ (CHORD G u v w) x y <=>
            ADJ G x y \/ x = u /\ y = w \/ x = w /\ y = u) /\
     (!x. NEXT (CHORD G u v w) x =
          if x = u then JOIN {y | ADJ G u y} w (PREV G u v) (NEXT G u) (\z. z)
          else if x = w then JOIN {y | ADJ G w y} u v (NEXT G w) (\z. z)
          else NEXT G x)`,
  REWRITE_TAC[CHORD; VERT; ADJ; NEXT]);;

let CORNER = new_definition
 `CORNER (G:(A->bool)#(A->A->bool)#(A->A->A)) u v w <=>
    ROTATION G /\ ADJ G u v /\ NEXT G v u = w /\ ~(u = w) /\ ~ADJ G u w`;;

let CORNER_FACTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     CORNER G u v w
     ==> ROTATION G /\ ADJ G u v /\ ADJ G v u /\ ADJ G v w /\ ADJ G w v /\
         ~ADJ G u w /\ ~ADJ G w u /\ ~(u = v) /\ ~(v = w) /\ ~(u = w) /\
         u IN VERT G /\ w IN VERT G /\ NEXT G v u = w /\
         ADJ G u (PREV G u v) /\ NEXT G u (PREV G u v) = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CORNER] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [gG; `u:A`; `v:A`] PREV_WORKS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ROTATION]) THEN
  ASM_MESON_TAC[]);;

let CYCLE_SING = prove
 (`!a:B. CYCLE (\z. z) {a}`,
  REWRITE_TAC[CYCLE; IN_SING] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `0` THEN ASM_REWRITE_TAC[FPOW]);;

let ROTATION_CHORD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     CORNER G u v w ==> ROTATION (CHORD G u v w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CORNER_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ROTATION_CYCLE]) THEN
  REWRITE_TAC[ROTATION_CYCLE; CHORD_PARTS] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN X_GEN_TAC `x:A` THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{y:A | ADJ G u y \/ y = w} = {y | ADJ G u y} UNION {w}`
    SUBST1_TAC THENL [SET_TAC[]; MATCH_MP_TAC CYCLE_JOIN] THEN
    ASM_REWRITE_TAC[CYCLE_SING; IN_ELIM_THM; IN_SING] THEN
    ASM SET_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{y:A | ADJ G w y \/ y = u} = {y | ADJ G w y} UNION {u}`
    SUBST1_TAC THENL [SET_TAC[]; MATCH_MP_TAC CYCLE_JOIN] THEN
    ASM_REWRITE_TAC[CYCLE_SING; IN_ELIM_THM; IN_SING] THEN
    ASM SET_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let FACE_CHORD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     CORNER G u v w
     ==> FACE (CHORD G u v w) (w,u) = (u,v) /\
         FACE (CHORD G u v w) (u,w) = FACE G (v,w) /\
         !x y. ADJ G x y
               ==> FACE (CHORD G u v w) (x,y) =
                     if FACE G (x,y) = (u,v) then (u,w)
                     else if (x,y) = (v,w) then (w,u) else FACE G (x,y)`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP CORNER_FACTS) THEN
  SUBGOAL_THEN `~(w:A = PREV G u v)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FACE; CHORD_PARTS; PAIR_EQ] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[JOIN]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[JOIN]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `y:A = u` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ADJ G u (x:A) /\ ~(x = w) /\
                  (NEXT G u x = v <=> x = PREV G u v)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ROTATION_ADJ; NEXT_INJ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[JOIN; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ]; ALL_TAC] THEN
  ASM_CASES_TAC `y:A = w` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ADJ G w (x:A) /\ ~(x = u)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[JOIN; IN_ELIM_THM] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[PAIR_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

let CHORD_REGIONS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     CORNER G u v w
     ==> ~(REGION (CHORD G u v w) (u,w) = REGION (CHORD G u v w) (w,u))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CORNER_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FACE_CHORD) THEN
  SUBGOAL_THEN `TRI (CHORD G u v w) w u (v:A)` ASSUME_TAC THENL
   [REWRITE_TAC[TRI; CHORD_PARTS] THEN ASM_REWRITE_TAC[JOIN] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP TRI_REGION) THEN
  MP_TAC(ISPECL [`CHORD (G:(A->bool)#(A->A->bool)#(A->A->A)) u v w`;
    `(u:A,w:A)`] REGION_REFL) THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

let EDGES_CHORD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     EDGES (CHORD G u v w) = EDGE (u,w) INSERT EDGES G`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[EDGES; EXTENSION; IN_INSERT; IN_IMAGE; EXISTS_PAIR_THM;
              IN_DARTS; CHORD_PARTS] THEN
  REWRITE_TAC[GSYM EXTENSION] THEN X_GEN_TAC `e:A->bool` THEN
  SUBGOAL_THEN `EDGE (w:A,u) = EDGE (u,w)` ASSUME_TAC THENL
   [REWRITE_TAC[EDGE_EQ]; ASM_MESON_TAC[]]);;

let CUT_CHORD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w p.
     ~ADJ G u w /\ ~ADJ G w u
     ==> CUT (CHORD G u v w) p DELETE EDGE (u,w) = CUT G p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CUT; EXTENSION; IN_DELETE; IN_ELIM_THM; CHORD_PARTS] THEN
  REWRITE_TAC[GSYM EXTENSION] THEN X_GEN_TAC `e:A->bool` THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[EDGE_EQ] THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[EDGE_EQ]; ASM_MESON_TAC[EDGE_EQ];
    CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]]]);;

let FACE_REGION = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) d.
     ROTATION G /\ d IN DARTS G
     ==> FACE G d IN DARTS G /\ REGION G (FACE G d) = REGION G d`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; IN_DARTS] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [REWRITE_TAC[FACE; IN_DARTS] THEN ASM_MESON_TAC[ROTATION]; DISCH_TAC] THEN
  MATCH_MP_TAC REGION_EQ THEN ASM_REWRITE_TAC[IN_DARTS] THEN
  REWRITE_TAC[REGION; IN_ELIM_THM; IN_UNIV] THEN EXISTS_TAC `SUC 0` THEN
  REWRITE_TAC[FPOW]);;

(* a set that is even in the new graph is even in the old one, without the   *)
(* new edge                                                                  *)

let EVEN_CHORD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w s.
     CORNER G u v w /\ EVEN_EDGES (CHORD G u v w) s
     ==> EVEN_EDGES G (s DELETE EDGE (u,w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CORNER_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP FACE_CHORD) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ROTATION_CHORD) THEN
  SUBGOAL_THEN `s SUBSET EDGE (u:A,w) INSERT EDGES G` ASSUME_TAC THENL
   [ASM_MESON_TAC[EVEN_EDGES; EDGES_CHORD]; ALL_TAC] THEN
  REWRITE_TAC[EVEN_EDGES] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_BDRY] THEN
  X_GEN_TAC `r:A#A->bool` THEN
  REWRITE_TAC[TAUT `~(p /\ q) <=> p ==> ~q`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `FINITE (r:A#A->bool) /\ r SUBSET DARTS G /\
                (!d. d IN r ==> FACE G d IN r)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REGION_FINITE; REGION_FACE]; ALL_TAC] THEN
  SUBGOAL_THEN `(v:A,w:A) IN r <=> (u,v) IN r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [gG; `r:A#A->bool`] REGION_IN) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> ASM_SIMP_TAC[th; IN_DARTS]) THEN
    MP_TAC(ISPECL [gG; `(u:A,v:A)`] FACE_REGION) THEN
    ASM_REWRITE_TAC[IN_DARTS; FACE] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. (x:A,y:A) IN r
                  ==> ADJ G x y /\ ~(EDGE (x,y) = EDGE (u,w)) /\
                      ~((x,y) = (u,w)) /\ ~((x,y) = (w,u))` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `ADJ G (x:A) y` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET; IN_DARTS];
      ASM_REWRITE_TAC[EDGE_EQ; PAIR_EQ] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  ABBREV_TAC `E = if (u:A,v:A) IN r then {(u,w),(w,u)} else {}` THEN
  SUBGOAL_THEN `!d. d IN E <=> (u:A,v:A) IN r /\ (d = (u,w) \/ d = (w,u))`
  ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY]; ALL_TAC] THEN
  MP_TAC(ISPECL [`CHORD (G:(A->bool)#(A->A->bool)#(A->A->A)) u v w`;
    `s:(A->bool)->bool`; `r UNION E:A#A->bool`] EVEN_CLOSED) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_UNION; IN_DARTS;
                  CHORD_PARTS] THEN
      ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FORALL_PAIR_THM; IN_UNION] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THENL
     [SUBGOAL_THEN `ADJ G (x:A) y /\ FACE G (x,y) IN r`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      COND_CASES_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
      ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `{d | d IN r UNION E /\ EDGE d IN s} =
     {d:A#A | d IN r /\ EDGE d IN s DELETE EDGE (u,w)} UNION
     {d | d IN E /\ EDGE d IN s}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_UNION;
                IN_DELETE] THEN
    REWRITE_TAC[GSYM EXTENSION] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`{d:A#A | d IN r /\ EDGE d IN s DELETE EDGE (u,w)}`;
    `{d:A#A | d IN E /\ EDGE d IN s}`] ODD_UNION) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_RESTRICT THEN EXPAND_TAC "E" THEN
      COND_CASES_TAC THEN REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY];
      REWRITE_TAC[DISJOINT; EXTENSION; FORALL_PAIR_THM; IN_INTER;
                  IN_ELIM_THM; NOT_IN_EMPTY; IN_DELETE] THEN
      REWRITE_TAC[GSYM EXTENSION] THEN ASM_MESON_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `~ODD (CARD {d:A#A | d IN E /\ EDGE d IN s})`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_CASES_TAC `(u:A,v:A) IN r /\ EDGE (u,w) IN s` THENL
   [SUBGOAL_THEN `{d:A#A | d IN E /\ EDGE d IN s} = {(u,w),(w,u)}`
    SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
      REWRITE_TAC[GSYM EXTENSION] THEN
      SUBGOAL_THEN `EDGE (w:A,u) = EDGE (u,w)` ASSUME_TAC THENL
       [REWRITE_TAC[EDGE_EQ]; ASM_MESON_TAC[]];
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
                   NOT_IN_EMPTY; PAIR_EQ] THEN
      CONV_TAC NUM_REDUCE_CONV];
    SUBGOAL_THEN `{d:A#A | d IN E /\ EDGE d IN s} = {}` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
      REWRITE_TAC[GSYM EXTENSION] THEN
      SUBGOAL_THEN `EDGE (w:A,u) = EDGE (u,w)` ASSUME_TAC THENL
       [REWRITE_TAC[EDGE_EQ]; ALL_TAC] THEN
      GEN_TAC THEN DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN
        CONJUNCTS_THEN2 ASSUME_TAC (DISJ_CASES_THEN SUBST1_TAC)
          (CONJUNCT1 th)) THEN
      UNDISCH_TAC `~((u:A,v:A) IN r /\ EDGE (u,w) IN s)` THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
      REWRITE_TAC[CARD_CLAUSES] THEN CONV_TAC NUM_REDUCE_CONV]]);;

let PLANE_CHORD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     PLANE G /\ CORNER G u v w ==> PLANE (CHORD G u v w)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CORNER_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ROTATION_CHORD) THEN
  ASM_REWRITE_TAC[PLANE_EVEN; CHORD_PARTS] THEN
  X_GEN_TAC `s:(A->bool)->bool` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [gG; `u:A`; `v:A`; `w:A`; `s:(A->bool)->bool`]
    EVEN_CHORD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s DELETE EDGE (u:A,w)` o CONJUNCT2 o
    GEN_REWRITE_RULE I [PLANE_EVEN]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `H = CHORD (G:(A->bool)#(A->A->bool)#(A->A->A)) u v w` THEN
  SUBGOAL_THEN `CUT H p DELETE EDGE (u:A,w) = CUT G p` ASSUME_TAC THENL
   [ASM_MESON_TAC[CUT_CHORD]; ALL_TAC] THEN
  ASM_CASES_TAC `EDGE (u:A,w) IN s <=> EDGE (u,w) IN CUT H p` THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SDIFF s (CUT H p) = {EDGE (u:A,w)}` ASSUME_TAC THENL
   [SUBGOAL_THEN `!e. ~(e = EDGE (u:A,w)) ==> (e IN s <=> e IN CUT H p)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `e IN s DELETE EDGE (u:A,w) <=>
                    e IN CUT H p DELETE EDGE (u,w)` MP_TAC THENL
       [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[IN_DELETE]]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [EXTENSION] THEN X_GEN_TAC `e:A->bool` THEN
    REWRITE_TAC[IN_SDIFF; IN_SING] THEN
    ASM_CASES_TAC `e = EDGE (u:A,w)` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `BDRY H {EDGE (u:A,w)} = {}` MP_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPEC `H:(A->bool)#(A->A->bool)#(A->A->A)` BDRY_ADDITIVE) THEN
    ASM_REWRITE_TAC[ADDITIVE] THEN DISCH_THEN(MP_TAC o SPECL
      [`s:(A->bool)->bool`; `CUT H (p:A->bool)`]) THEN
    SUBGOAL_THEN `s SUBSET EDGES H /\ BDRY H (s:(A->bool)->bool) = {}`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[EVEN_EDGES]; ALL_TAC] THEN
    ASM_SIMP_TAC[CUT_SUBSET; CUT_EVEN; SDIFF_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ H (u:A) w` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[CHORD_PARTS]; ALL_TAC] THEN
  ASM_SIMP_TAC[BDRY_EDGE] THEN
  MP_TAC(ISPECL [gG; `u:A`; `v:A`; `w:A`] CHORD_REGIONS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `(q ==> p) ==> ~p ==> q ==> r`) THEN
  SPEC_TAC(`REGION H (w:A,u:A)`,`b:A#A->bool`) THEN
  SPEC_TAC(`REGION H (u:A,w:A)`,`a:A#A->bool`) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `a:A#A->bool` o
    GEN_REWRITE_RULE I [EXTENSION]) THEN
  REWRITE_TAC[IN_SDIFF; IN_SING; NOT_IN_EMPTY]);;

(* ------------------------------------------------------------------------- *)
(* The two sides of a circuit are different: a way from region to region     *)
(* that crosses only one edge of c, and that once, would with this edge be a *)
(* cut that c crosses once.                                                  *)
(* ------------------------------------------------------------------------- *)

let ON_CIRCUIT_SYM = prove
 (`!(c:A list) x y. ON_CIRCUIT c (x,y) <=> ON_CIRCUIT c (y,x)`,
  REWRITE_TAC[ON_CIRCUIT; PAIR_EQ] THEN MESON_TAC[]);;

let ON_CIRCUIT_MEM = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c x y.
     CIRCUIT G c /\ ON_CIRCUIT c (x,y) ==> MEM x c /\ MEM y c /\ ADJ G x y \/
                                          MEM x c /\ MEM y c /\ ADJ G y x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CIRCUIT; ON_CIRCUIT; PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `i:num`
    (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  SUBGOAL_THEN `MEM (EL i c:A) c /\ MEM (SUCC c i) c` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[MEM_EL; SUCC] THEN MATCH_MP_TAC MEM_EL THEN
    REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC;
    STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let SIDE_FACE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d x y.
     SIDE G c d (x,y) ==> SIDE G c d (y,NEXT G y x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [gG; `c:A list`] SIDE_RULES) THEN
  DISCH_THEN(MP_TAC o SPECL [`d:A#A`; `(x:A,y:A)`] o el 1 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[FACE]);;

let SIDE_FLIP = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d x y.
     SIDE G c d (x,y) /\ ~ON_CIRCUIT c (x,y) ==> SIDE G c d (y,x)`,
  MESON_TAC[SIDE_RULES]);;

let BDRY_EMPTY = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). BDRY G {} = {}`,
  REWRITE_TAC[BDRY; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[EMPTY_GSPEC]);;

let SIDE_BDRY = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c.
     ROTATION G
     ==> !d e. SIDE G c d e
               ==> d IN DARTS G
                   ==> e IN DARTS G /\
                       ?s. s SUBSET EDGES G /\
                           (!x. ON_CIRCUIT c x ==> ~(EDGE x IN s)) /\
                           BDRY G s = SDIFF {REGION G d} {REGION G e}`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[SIDE] THEN
  MATCH_MP_TAC RTC_INDUCT THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[] THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `e:A#A`] THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN REWRITE_TAC[] THEN DISCH_TAC THENL
     [MP_TAC(ISPECL [gG; `(x:A,y:A)`] FACE_REGION) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN DISCH_TAC THEN
      EXISTS_TAC `{}:(A->bool)->bool` THEN
      REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY; BDRY_EMPTY; SDIFF_SELF];
      RULE_ASSUM_TAC(REWRITE_RULE[IN_DARTS]) THEN
      SUBGOAL_THEN `ADJ G (y:A) x` ASSUME_TAC THENL
       [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
      ASM_REWRITE_TAC[IN_DARTS] THEN EXISTS_TAC `{EDGE (x:A,y)}` THEN
      ASM_SIMP_TAC[SING_SUBSET; EDGE_IN; BDRY_EDGE; IN_SING] THEN
      REWRITE_TAC[FORALL_PAIR_THM; EDGE_EQ] THEN
      ASM_MESON_TAC[ON_CIRCUIT_SYM]];
    GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    EXISTS_TAC `{}:(A->bool)->bool` THEN
    REWRITE_TAC[EMPTY_SUBSET; NOT_IN_EMPTY; BDRY_EMPTY; SDIFF_SELF];
    MAP_EVERY X_GEN_TAC [`d:A#A`; `e:A#A`; `f:A#A`] THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC(CONJUNCT2 th) THEN
      MP_TAC(CONJUNCT1 th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
      `s:(A->bool)->bool` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN
      `t:(A->bool)->bool` STRIP_ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[] THEN EXISTS_TAC `SDIFF s t:(A->bool)->bool` THEN
    ASM_SIMP_TAC[SDIFF_SUBSET; IN_SDIFF] THEN
    MP_TAC(ISPEC gG BDRY_ADDITIVE) THEN
    ASM_REWRITE_TAC[ADDITIVE] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    REWRITE_TAC[EXTENSION; IN_SDIFF] THEN CONV_TAC TAUT]);;

let CIRCUIT_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c i.
     PLANE G /\ CIRCUIT G c /\ i < LENGTH c
     ==> ROTATION G /\ ADJ G (EL i c) (SUCC c i) /\ ADJ G (SUCC c i) (EL i c)`,
  REWRITE_TAC[CIRCUIT; PLANE] THEN MESON_TAC[ROTATION_ADJ]);;

let CIRCUIT_CUT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c i s.
     PLANE G /\ CIRCUIT G c /\ i < LENGTH c /\ s SUBSET EDGES G /\
     (!x. ON_CIRCUIT c x ==> ~(EDGE x IN s)) /\
     BDRY G s = SDIFF {REGION G (EL i c,SUCC c i)}
                      {REGION G (SUCC c i,EL i c)}
     ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [gG; `c:A list`; `i:num`] CIRCUIT_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CIRCUIT]) THEN
  MP_TAC(ISPEC gG BDRY_ADDITIVE) THEN
  ASM_REWRITE_TAC[ADDITIVE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [gG; `SDIFF s {EDGE (EL i c:A,SUCC c i)}`] EVEN_CUT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SDIFF_SUBSET; SING_SUBSET; EDGE_IN; BDRY_EDGE;
                 SDIFF_SELF]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` (ASSUME_TAC o SYM o CONJUNCT2)) THEN
  MP_TAC(ISPECL [gG; `p:A->bool`] IN_CUT) THEN
  ASM_REWRITE_TAC[IN_SDIFF; IN_SING] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. j < LENGTH c
     ==> (((EL j c:A) IN p <=> SUCC c j IN p) <=> ~(j:num = i))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`EL j c:A`; `SUCC c j:A`]) THEN
    SUBGOAL_THEN `ON_CIRCUIT c (EL j c:A,SUCC c j)` ASSUME_TAC THENL
     [REWRITE_TAC[ON_CIRCUIT] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `EDGE (EL j c:A,SUCC c j) = EDGE (EL i c,SUCC c i) <=>
                  j = i` SUBST1_TAC THENL
     [EQ_TAC THENL [ALL_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC] THEN
      REWRITE_TAC[EDGE_EQ] THEN DISCH_TAC THEN
      MATCH_MP_TAC EDGES_DISTINCT THEN EXISTS_TAC `c:A list` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; CONV_TAC TAUT]; ALL_TAC] THEN
  ABBREV_TAC `n = LENGTH (c:A list)` THEN
  SUBGOAL_THEN `!k. k < n ==> (EL ((i + 1 + k) MOD n) c IN p <=>
                               (SUCC c i:A) IN p)` MP_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES; SUCC]; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(i + 1 + k) MOD n` o check (is_forall o
      concl) o check (mentions `SUCC (c:A list)`) o check (mentions
      `p:A->bool`)) THEN
    SUBGOAL_THEN `(i + 1 + k) MOD n < n /\ ~((i + 1 + k) MOD n = i) /\
      ((i + 1 + k) MOD n + 1) MOD n = (i + 1 + SUC k) MOD n`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL
       [ASM_CASES_TAC `i + 1 + k < n` THENL
         [ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC;
          SUBGOAL_THEN `(i + 1 + k) MOD n = (i + 1 + k) - n` SUBST1_TAC THENL
           [ALL_TAC; ASM_ARITH_TAC] THEN
          MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC];
        CONV_TAC MOD_DOWN_CONV THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        ARITH_TAC];
      ASM_REWRITE_TAC[SUCC] THEN MESON_TAC[]]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `n - 1`) THEN
  SUBGOAL_THEN `n - 1 < n /\ (i + 1 + n - 1) MOD n = i` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_ARITH_TAC; MATCH_MP_TAC MOD_UNIQ] THEN
    EXISTS_TAC `1` THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (is_forall o
    concl) o check (mentions `SUCC (c:A list)`) o check (mentions
    `p:A->bool`)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC TAUT);;

(* ways from d to e and from d' to e, off c                                  *)

let SIDE_CUT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d d' e.
     ROTATION G /\ d IN DARTS G /\ d' IN DARTS G /\
     SIDE G c d e /\ SIDE G c d' e
     ==> ?s. s SUBSET EDGES G /\ (!x. ON_CIRCUIT c x ==> ~(EDGE x IN s)) /\
             BDRY G s = SDIFF {REGION G d} {REGION G d'}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC gG BDRY_ADDITIVE) THEN
  ASM_REWRITE_TAC[ADDITIVE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [gG; `c:A list`] SIDE_BDRY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`d:A#A`; `e:A#A`] th) THEN
                       MP_TAC(SPECL [`d':A#A`; `e:A#A`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(A->bool)->bool` STRIP_ASSUME_TAC o
    CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(A->bool)->bool` STRIP_ASSUME_TAC o
    CONJUNCT2) THEN
  EXISTS_TAC `SDIFF s t:(A->bool)->bool` THEN
  ASM_SIMP_TAC[SDIFF_SUBSET; IN_SDIFF] THEN
  REWRITE_TAC[EXTENSION; IN_SDIFF] THEN CONV_TAC TAUT);;

let JORDAN_2 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c i e.
     PLANE G /\ CIRCUIT G c /\ i < LENGTH c
     ==> ~(SIDE G c (EL i c,SUCC c i) e /\ SIDE G c (SUCC c i,EL i c) e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [gG; `c:A list`; `i:num`] CIRCUIT_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [gG; `c:A list`; `(EL i c:A,SUCC c i:A)`;
    `(SUCC c i:A,EL i c:A)`; `e:A#A`] SIDE_CUT) THEN
  ASM_REWRITE_TAC[IN_DARTS] THEN ASM_MESON_TAC[CIRCUIT_CUT]);;

let JORDAN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c i d.
     PLANE G /\ CIRCUIT G c /\ i < LENGTH c /\ d IN DARTS G
     ==> ~(SIDE G c d (EL i c,SUCC c i) /\ SIDE G c d (SUCC c i,EL i c))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [gG; `c:A list`; `i:num`] CIRCUIT_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPEC gG BDRY_ADDITIVE) THEN
  ASM_REWRITE_TAC[ADDITIVE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [gG; `c:A list`] SIDE_BDRY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `d:A#A`) THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `(EL i c:A,SUCC c i:A)` th) THEN
    MP_TAC(SPEC `(SUCC c i:A,EL i c:A)` th)) THEN
  ASM_REWRITE_TAC[IN_DARTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `t:(A->bool)->bool` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC(ISPECL [gG; `c:A list`; `i:num`;
    `SDIFF s t:(A->bool)->bool`] CIRCUIT_CUT) THEN
  ASM_SIMP_TAC[SDIFF_SUBSET; IN_SDIFF] THEN
  REWRITE_TAC[EXTENSION; IN_SDIFF] THEN CONV_TAC TAUT);;

(* a vertex that is not on c is at one side                                  *)

let SIDE_VERTEX = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d x y z.
     ROTATION G /\ CIRCUIT G c /\ ~MEM x c /\ ADJ G x y /\ ADJ G x z /\
     (SIDE G c d (x,y) \/ SIDE G c d (y,x))
     ==> SIDE G c d (x,z) /\ SIDE G c d (z,x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!w:A. ~ON_CIRCUIT c (x,w)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ON_CIRCUIT_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:A. ~ON_CIRCUIT c (w,x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ON_CIRCUIT_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. SIDE G c d (x,FPOW (NEXT G x) k (y:A)) /\
                    SIDE G c d (FPOW (NEXT G x) k y,x)` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[SIDE_FLIP]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [REWRITE_TAC[FPOW] THEN MATCH_MP_TAC SIDE_FACE THEN ASM_REWRITE_TAC[];
      DISCH_TAC THEN MATCH_MP_TAC SIDE_FLIP THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?k. FPOW (NEXT G x) k y = (z:A)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION]; ASM_MESON_TAC[]]);;

(* around b, as long as the edges are not on c                               *)

let SIDE_ROUND = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d a b m.
     SIDE G c d (a,b) /\
     (!j. j < m ==> ~ON_CIRCUIT c (b,FPOW (NEXT G b) (SUC j) a))
     ==> !j. j <= m ==> SIDE G c d (b,FPOW (NEXT G b) (SUC j) a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[FPOW] THEN MATCH_MP_TAC SIDE_FACE THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[FPOW] THEN MATCH_MP_TAC SIDE_FACE THEN
    MATCH_MP_TAC SIDE_FLIP THEN
    SUBGOAL_THEN `j < m /\ j <= m` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* A minimal counterexample is a triangulation.                              *)
(* ------------------------------------------------------------------------- *)

let MINIMAL_FACTS = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G
     ==> PLANE G /\ ROTATION G /\ ~COLOURABLE G /\ FINITE (VERT G) /\
         FINITE (DARTS G) /\
         (!H:(A->bool)#(A->A->bool)#(A->A->A).
            PLANE H /\ SIZE H < SIZE G ==> COLOURABLE H)`,
  REWRITE_TAC[MINIMAL_COUNTEREXAMPLE; PLANE] THEN
  SIMP_TAC[ROTATION_FINITE_VERT; ROTATION_FINITE_DARTS]);;

let SIZE_SUB = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W x.
     ROTATION G /\ x IN VERT G /\ ~(x IN W) ==> SIZE (SUB G W) < SIZE G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SIZE] THEN
  MATCH_MP_TAC(ARITH_RULE `a < b /\ c <= d ==> 2 * a + c < 2 * b + d`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN
    ASM_SIMP_TAC[ROTATION_FINITE_VERT; SUB_PARTS] THEN ASM SET_TAC[];
    MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[ROTATION_FINITE_DARTS] THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_DARTS; SUB_PARTS] THEN
    MESON_TAC[]]);;

let MIN_SUB = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W x.
     MINIMAL_COUNTEREXAMPLE G /\ x IN VERT G /\ ~(x IN W)
     ==> ?c. (!v. v IN VERT G /\ v IN W ==> c v < 4) /\
             !u v. ADJ G u v /\ u IN W /\ v IN W ==> ~(c u = c v)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `SUB (G:(A->bool)#(A->A->bool)#(A->A->A)) W`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[PLANE_SUB; SIZE_SUB]; ALL_TAC] THEN
  REWRITE_TAC[COLOURABLE; COLOURING; SUB_PARTS; IN_INTER]);;

let MIN_JOIN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W x y.
     MINIMAL_COUNTEREXAMPLE G /\ x IN VERT G /\ ~(x IN W) /\
     y IN VERT G /\ y IN W
     ==> ?u v. ADJ G u v /\ u IN W /\ ~(v IN W)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [gG; `W:A->bool`; `x:A`] MIN_SUB) THEN
  MP_TAC(ISPECL [gG; `(:A) DIFF W`; `y:A`] MIN_SUB) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->num` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `c':A->num` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  UNDISCH_TAC `~COLOURABLE (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  REWRITE_TAC[COLOURABLE; COLOURING] THEN
  EXISTS_TAC `\v:A. if v IN W then c' v else (c v:num)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(u:A) IN W <=> v IN W` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let MIN_NONEMPTY = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G ==> 5 <= CARD (VERT G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ARITH_RULE `5 <= n <=> ~(n <= 4)`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  UNDISCH_TAC `~COLOURABLE (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  REWRITE_TAC[COLOURABLE; COLOURING] THEN
  MP_TAC(ISPECL [`VERT (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `{i | i < 4}`] CARD_LE_INJ) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:A->num` THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ROTATION_ADJ]);;

let RTC_CONNECTED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) x.
     ROTATION G /\ x IN VERT G /\ (!y. y IN VERT G ==> RTC (ADJ G) y x)
     ==> CONNECTED G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONNECTED] THEN
  SUBGOAL_THEN `COMPONENTS G = {{v:A | RTC (ADJ G) x v}}` SUBST1_TAC THENL
   [ALL_TAC; SIMP_TAC[CARD_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY] THEN
             ARITH_TAC] THEN
  REWRITE_TAC[COMPONENTS] THEN GEN_REWRITE_TAC I [EXTENSION] THEN
  X_GEN_TAC `s:A->bool` THEN REWRITE_TAC[IN_ELIM_THM; IN_SING] THEN
  EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `u:A` (CONJUNCTS_THEN2 ASSUME_TAC
      SUBST1_TAC)) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RTC_TRANS; RTC_SYM_ADJ];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[]]);;

let MIN_CONNECTED = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G
     ==> CONNECTED G /\ !x y. x IN VERT G /\ y IN VERT G ==> RTC (ADJ G) x y`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MIN_NONEMPTY) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  MATCH_MP_TAC(TAUT `q /\ (q ==> p) ==> p /\ q`) THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(ISPECL [gG; `{v:A | RTC (ADJ G) x v}`; `y:A`; `x:A`]
      MIN_JOIN) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; RTC_REFL] THEN
    ASM_MESON_TAC[RTC_TRANS; RTC_INC];
    DISCH_TAC THEN
    SUBGOAL_THEN `?x:A. x IN VERT G` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[MEMBER_NOT_EMPTY] THEN DISCH_TAC THEN
      UNDISCH_TAC
        `5 <= CARD (VERT (G:(A->bool)#(A->A->bool)#(A->A->A)))` THEN
      ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RTC_CONNECTED THEN EXISTS_TAC `x:A` THEN ASM_SIMP_TAC[]]);;

let MIN_NEXT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     MINIMAL_COUNTEREXAMPLE G /\ ADJ G u v ==> ~(NEXT G v u = u)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  SUBGOAL_THEN `ADJ G v (u:A) /\ v IN VERT G /\ ~(u = v)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. ADJ G v x ==> x = u` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!k. FPOW (NEXT G v) k u = (u:A)` ASSUME_TAC THENL
     [INDUCT_TAC THEN ASM_REWRITE_TAC[FPOW]; ALL_TAC] THEN
    ASM_MESON_TAC[ROTATION]; ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `(:A) DELETE v`; `v:A`] MIN_SUB) THEN
  ASM_REWRITE_TAC[IN_DELETE; IN_UNIV] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~COLOURABLE (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  REWRITE_TAC[COLOURABLE; COLOURING] THEN
  SUBGOAL_THEN `?a. a < 4 /\ ~(a = (c:A->num) u)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `(c:A->num) u = 0` THENL
     [EXISTS_TAC `1`; EXISTS_TAC `0`] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `\x:A. if x = v then a else (c x:num)` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_MESON_TAC[ROTATION_ADJ]);;

(* u and w could be made equal in a smaller graph                            *)

let SIZE_FLIP = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     CORNER G u v w ==> SIZE (DEL (CHORD G u v w) v w) <= SIZE G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CORNER_FACTS) THEN
  REWRITE_TAC[SIZE; DEL_PARTS; CHORD_PARTS] THEN
  MATCH_MP_TAC(ARITH_RULE `c <= d ==> 2 * a + c <= 2 * a + d`) THEN
  SUBGOAL_THEN `FINITE (DARTS (G:(A->bool)#(A->A->bool)#(A->A->A)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[ROTATION_FINITE_DARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `DARTS (DEL (CHORD G u v w) v w) =
    (u:A,w:A) INSERT (w,u) INSERT ((DARTS G DELETE (v,w)) DELETE (w,v))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_INSERT; IN_DELETE; IN_DARTS;
                DEL_PARTS; CHORD_PARTS; PAIR_EQ] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    ASM_CASES_TAC `x:A = v /\ y:A = w` THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:A = w /\ y:A = v` THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT; ALL_TAC] THEN
  ABBREV_TAC `D = DARTS (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  SUBGOAL_THEN `(v:A,w:A) IN D /\ (w,v) IN D /\ ~((w,v) = (v,w))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_REWRITE_TAC[IN_DARTS; PAIR_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD ((D DELETE (v:A,w:A)) DELETE (w,v)) + 2 <= CARD D`
  MP_TAC THENL
   [MP_TAC(ISPECL [`(v:A,w:A)`; `D:A#A->bool`] CARD_DELETE) THEN
    MP_TAC(ISPECL [`(w:A,v:A)`; `D DELETE (v:A,w:A)`] CARD_DELETE) THEN
    ASM_REWRITE_TAC[FINITE_DELETE; IN_DELETE] THEN
    SUBGOAL_THEN `~(CARD (D DELETE (v:A,w:A)) = 0) /\ ~(CARD D = 0)` MP_TAC
    THENL
     [ASM_SIMP_TAC[CARD_EQ_0; FINITE_DELETE] THEN
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_DELETE] THEN ASM_MESON_TAC[];
      ARITH_TAC]; ALL_TAC] THEN
  MATCH_MP_TAC(ARITH_RULE
    `x <= SUC(SUC a) ==> a + 2 <= b ==> x <= b`) THEN
  MATCH_MP_TAC(ARITH_RULE
    `!m. x <= SUC m /\ m <= SUC a ==> x <= SUC(SUC a)`) THEN
  EXISTS_TAC `CARD ((w:A,u:A) INSERT ((D DELETE (v,w)) DELETE (w,v)))` THEN
  CONJ_TAC THEN MATCH_MP_TAC(MESON[CARD_CLAUSES; LE_REFL; ARITH_RULE
      `n <= SUC n`]
    `FINITE s ==> CARD ((x:B) INSERT s) <= SUC(CARD s)`) THEN
  ASM_REWRITE_TAC[FINITE_INSERT; FINITE_DELETE]);;

let MIN_CORNER = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     MINIMAL_COUNTEREXAMPLE G ==> ~CORNER G u v w`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP CORNER_FACTS) THEN
  ABBREV_TAC `H = DEL (CHORD (G:(A->bool)#(A->A->bool)#(A->A->A)) u v w)
                      v w` THEN
  SUBGOAL_THEN `PLANE (H:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC PLANE_DEL THEN
    ASM_SIMP_TAC[PLANE_CHORD; CHORD_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `VERT H = VERT (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
    !x y. ADJ H x y <=>
          (ADJ G x y \/ x = u /\ y = w \/ x = w /\ y = u) /\
          ~(x = v /\ y = w) /\ ~(x = w /\ y = v)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[DEL_PARTS; CHORD_PARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `SIZE (H:(A->bool)#(A->A->bool)#(A->A->A)) <=
                SIZE (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC SIZE_FLIP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`SIZE (H:(A->bool)#(A->A->bool)#(A->A->A))`;
    `H:(A->bool)#(A->A->bool)#(A->A->A)`;
    `\x y:A. x = u /\ y = w \/ x = w /\ y = u`] CONTRACT_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!x y:A. RTC (\x y. x = u /\ y = w \/ x = w /\ y = u) x y
      ==> x = y \/ (x = u \/ x = w) /\ (y = u \/ y = w)` MP_TAC THENL
     [MATCH_MP_TAC RTC_INDUCT THEN REWRITE_TAC[] THEN
      REPEAT CONJ_TAC THEN MESON_TAC[];
      DISCH_THEN(fun th -> REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o MATCH_MP th))) THEN
      ASM_MESON_TAC[ROTATION_ADJ]]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H2:(A->bool)#(A->A->bool)#(A->A->A)`
    (X_CHOOSE_THEN `m:A->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `COLOURABLE (H2:(A->bool)#(A->A->bool)#(A->A->A))` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC LTE_TRANS
      `SIZE (H:(A->bool)#(A->A->bool)#(A->A->A))` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[COLOURABLE; COLOURING] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->num` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `~COLOURABLE (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  REWRITE_TAC[COLOURABLE; COLOURING] THEN
  EXISTS_TAC `\x:A. c(m x:A):num` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(m:A->A) u = m w` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~((c:A->num) (m(v:A)) = c (m w)) /\ ~(c (m w) = c (m v))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TAUT `~p /\ ~q <=> ~(p \/ q)`; EQ_SYM_EQ] THEN
    SUBGOAL_THEN `ADJ H2 (m(u:A):A) (m v)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `x:A = v /\ y:A = w` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = w /\ y:A = v` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let MIN_CORNER_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     MINIMAL_COUNTEREXAMPLE G /\ ADJ G u v
     ==> ADJ G u (NEXT G v u) /\ ADJ G v (NEXT G v u) /\ ~(NEXT G v u = u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  MP_TAC(ISPECL [gG; `u:A`; `v:A`] MIN_NEXT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_MESON_TAC[ROTATION_ADJ]] THEN
  MP_TAC(ISPECL [gG; `u:A`; `v:A`; `NEXT G v (u:A)`] MIN_CORNER) THEN
  ASM_REWRITE_TAC[CORNER] THEN ASM_MESON_TAC[]);;

(* the region goes on from w to x, but v x is at the other side of u v w     *)

let MIN_THIRD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     MINIMAL_COUNTEREXAMPLE G /\ ADJ G u v /\ NEXT G v u = w
     ==> NEXT G w v = u`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  ABBREV_TAC `x = NEXT G w (v:A)` THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [gG; `u:A`; `v:A`] MIN_CORNER_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [gG; `v:A`; `w:A`] MIN_CORNER_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ADJ G v u /\ ADJ G w v /\ ADJ G w u /\ ADJ G x (v:A) /\
    ADJ G x w /\ ~(u = v) /\ ~(v = w) /\ ~(u = w) /\ ~(x = w)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ABBREV_TAC `c = [u:A;v;w]` THEN
  SUBGOAL_THEN `CIRCUIT G (c:A list) /\ LENGTH c = 3 /\ EL 0 c = u /\
    SUCC c 0 = v /\ ~MEM (x:A) c /\
    !y. ON_CIRCUIT c (v,y) ==> y = u \/ y = w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    REWRITE_TAC[CIRCUIT; ON_CIRCUIT; LENGTH; PAIRWISE; ALL; SUCC; MEM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV(EXPAND_CASES_CONV ORELSEC
      exists_cases_conv)) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `c:A list`; `0`; `(u:A,v:A)`] JORDAN) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 < 3`; IN_DARTS] THEN
  MP_TAC(ISPECL [gG; `c:A list`] SIDE_RULES) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(v:A,w) = FACE G (u,v) /\ (w,x) = FACE G (v:A,w)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[FACE]; ALL_TAC] THEN
  SUBGOAL_THEN `SIDE G c (u,v) (w:A,x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `c:A list`; `(u:A,v:A)`; `x:A`; `w:A`; `v:A`]
    SIDE_VERTEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. FPOW (NEXT G v) (SUC m) x = u \/
                    FPOW (NEXT G v) (SUC m) x = (w:A)` MP_TAC THENL
   [REWRITE_TAC[FPOW_SUC] THEN ASM_MESON_TAC[ROTATION; ROTATION_ADJ];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  SUBGOAL_THEN `FPOW (NEXT G v) (SUC m) x = (u:A)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ADJ G (v:A) (FPOW (NEXT G v) m x)` ASSUME_TAC THENL
     [SPEC_TAC(`m:num`,`m:num`) THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    SUBGOAL_THEN `FPOW (NEXT G v) m x = (u:A)` MP_TAC THENL
     [MATCH_MP_TAC(ISPECL [gG; `v:A`] NEXT_INJ) THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o check (mentions `w:A`) o
        check (mentions `SUC`)) THEN
      REWRITE_TAC[FPOW]; ALL_TAC] THEN
    ASM_CASES_TAC `m = 0` THENL [ASM_REWRITE_TAC[FPOW]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN
    ASM_SIMP_TAC[ARITH_RULE `~(m = 0) ==> SUC(m - 1) = m /\ m - 1 < m`] THEN
    MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `c:A list`; `(u:A,v:A)`; `x:A`; `v:A`; `m:num`]
    SIDE_ROUND) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[LE_REFL]);;

let MIN_TRIANGULAR = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G ==> TRIANGULAR G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  ASM_REWRITE_TAC[TRIANGULAR] THEN MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [gG; `u:A`; `v:A`] MIN_CORNER_ADJ) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `w = NEXT G v (u:A)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `NEXT G w v = (u:A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MIN_THIRD]; ALL_TAC] THEN
  SUBGOAL_THEN `NEXT G u w = (v:A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[MIN_THIRD]; ALL_TAC] THEN
  ASM_REWRITE_TAC[TRI] THEN ASM_MESON_TAC[ROTATION_ADJ]);;

let MIN_TRIANGULATION = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G ==> TRIANGULATION G`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MIN_TRIANGULAR) THEN
  ASM_SIMP_TAC[TRIANGULATION; MIN_CONNECTED] THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    UNDISCH_TAC `~COLOURABLE (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
    REWRITE_TAC[COLOURABLE; COLOURING] THEN EXISTS_TAC `\x:A. 0` THEN
    REWRITE_TAC[ARITH_RULE `0 < 4`] THEN
    REWRITE_TAC[GSYM IN_DARTS] THEN ASM_REWRITE_TAC[NOT_IN_EMPTY];
    X_GEN_TAC `r:A#A->bool` THEN REWRITE_TAC[REGIONS_PAIR] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    ASM_MESON_TAC[REGION_TRI; TRIANGULAR]]);;

(* ------------------------------------------------------------------------- *)
(* A circuit c with vertices p i, i < r, in the order of s, without chords,  *)
(* and its side d with a vertex inside at every edge.  The other side is the *)
(* same with s inverted.                                                     *)
(* ------------------------------------------------------------------------- *)

let DISC = new_definition
 `DISC (G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s r <=>
    PLANE G /\ TRIANGULAR G /\ CIRCUIT G c /\ d IN DARTS G /\
    (!u v. u IN VERT G /\ v IN VERT G ==> RTC (ADJ G) u v) /\
    CYCLE s {i | i < r} /\ 0 < r /\ (!i. i < r ==> ~(s (s i) = i)) /\
    (!i j. i < r /\ j < r /\ p i = p j ==> i = j) /\
    (!x. MEM x c <=> ?i. i < r /\ x = p i) /\
    (!x y. ON_CIRCUIT c (x,y) <=>
           ?i. i < r /\ (x = p i /\ y = p (s i) \/ x = p (s i) /\ y = p i)) /\
    (!x y. MEM x c /\ MEM y c /\ ADJ G x y ==> ON_CIRCUIT c (x,y)) /\
    (!i. i < r ==> ~MEM (NEXT G (p (s i)) (p i)) c) /\
    (?i. i < r /\ d = (p i,p (s i)))`;;

let DISC_FACTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s r.
     DISC G c d p s r
     ==> ROTATION G /\ (!i. i < r ==> s i < r) /\
         (!i. i < r ==> ADJ G (p i) (p (s i)) /\ ADJ G (p (s i)) (p i)) /\
         (!i. i < r ==> MEM (p i) c /\ p i IN VERT G) /\
         (!i y. i < r /\ ON_CIRCUIT c (p (s i),y)
                ==> y = p i \/ y = p (s (s i)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DISC; TRIANGULAR] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i:num. i < r ==> s i < r` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [CYCLE]) THEN
    REWRITE_TAC[IN_ELIM_THM]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `!x y:A. ON_CIRCUIT c (x,y) ==> ADJ G x y` ASSUME_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CIRCUIT]) THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[ON_CIRCUIT; PAIR_EQ] THEN
    ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < r ==> ADJ G (p i:A) (p (s i))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `y:A`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL
   [SUBGOAL_THEN `s (i:num) = j:num` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    SUBGOAL_THEN `s (i:num) = (s j:num)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!y z:num. y < r /\ z < r /\ s y = (s z:num) ==> y = z`
     (fun th -> ASM_MESON_TAC[th]) THEN
    MP_TAC(ISPECL [`s:num->num`; `{i:num | i < r}`] CYCLE_INJ) THEN
    REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CYCLE]) THEN
    REWRITE_TAC[IN_ELIM_THM]]);;

(* around b from a to e *)

let TURN_AROUND = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b e.
     ROTATION G /\ ADJ G b a /\ ADJ G b e /\ ~(a = e)
     ==> ?m. FPOW (NEXT G b) (SUC m) a = e /\
             !j. j < m ==> ADJ G b (FPOW (NEXT G b) (SUC j) a) /\
                           ~(FPOW (NEXT G b) (SUC j) a = a) /\
                           ~(FPOW (NEXT G b) (SUC j) a = e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m. FPOW (NEXT G b) (SUC m) a = (e:A)` MP_TAC THENL
   [REWRITE_TAC[FPOW_SUC] THEN ASM_MESON_TAC[ROTATION; ROTATION_ADJ];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:num` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [SPEC_TAC(`SUC j`,`k:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[ROTATION_ADJ]; DISCH_TAC] THEN
  SUBGOAL_THEN `FPOW (NEXT G b) (SUC(m - SUC j)) a = (e:A)` MP_TAC THENL
   [SUBGOAL_THEN `SUC m = SUC(m - SUC j) + SUC j` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_MESON_TAC[FPOW_ADD]];
    MATCH_MP_TAC(TAUT `~p ==> p ==> F`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let INSIDE_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d v w.
     ROTATION G /\ CIRCUIT G c /\ v IN INSIDE G c d /\ ADJ G v w
     ==> ~MEM v c /\ SIDE G c d (v,w) /\ SIDE G c d (w,v) /\
         (~MEM w c ==> w IN INSIDE G c d)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[INSIDE; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [gG; `c:A list`; `d:A#A`; `v:A`; `w':A`; `w:A`]
    SIDE_VERTEX) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ROTATION_ADJ]);;

let SIDE_INSIDE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d v w.
     ROTATION G /\ CIRCUIT G c /\ ADJ G v w /\ ~MEM v c /\
     (SIDE G c d (v,w) \/ SIDE G c d (w,v))
     ==> v IN INSIDE G c d`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ASM_REWRITE_TAC[INSIDE; IN_ELIM_THM] THEN EXISTS_TAC `w:A` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [gG; `c:A list`; `d:A#A`; `v:A`; `w:A`; `w:A`]
    SIDE_VERTEX) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* all edges of c are at this side, and between two of them everything is    *)
(* inside                                                                    *)

let DISC_SIDE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s r.
     DISC G c d p s r
     ==> (!i. i < r ==> SIDE G c d (p i,p (s i))) /\
         (!i. i < r
              ==> ?m. FPOW (NEXT G (p (s i))) (SUC m) (p i) = p (s (s i)) /\
                      !j. j < m ==> FPOW (NEXT G (p (s i))) (SUC j) (p i) IN
                                    INSIDE G c d) /\
         (!i. i < r ==> NEXT G (p (s i)) (p i) IN INSIDE G c d)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_FACTS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DISC]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!i:num. i < r ==> ~((p:num->A) i = p (s (s i)))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < r /\ SIDE G c d (p i:A,p (s i))
     ==> SIDE G c d (p (s i),p (s (s i))) /\
         ?m. FPOW (NEXT G (p (s i))) (SUC m) (p i) = p (s (s i)) /\
             !j. j < m ==> FPOW (NEXT G (p (s i))) (SUC j) (p i) IN
                           INSIDE G c d` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [gG; `(p:num->A) i`; `(p:num->A) (s(i:num))`;
      `(p:num->A) (s(s(i:num)))`] TURN_AROUND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [gG; `c:A list`; `d:A#A`; `(p:num->A) i`;
      `(p:num->A) (s(i:num))`; `m:num`] SIDE_ROUND) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC SIDE_INSIDE THEN EXISTS_TAC `(p:num->A) (s(i:num))` THEN
    ABBREV_TAC `y = FPOW (NEXT G (p (s i))) (SUC j) ((p:num->A) i)` THEN
    SUBGOAL_THEN `ADJ G (p (s i)) (y:A) /\ ~(y = p (i:num)) /\
                  ~(y = p(s(s i)))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; DISJ2_TAC] THEN
    ASM_MESON_TAC[LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < r ==> SIDE G c d (p i:A,p (s i))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:num->num`; `{i:num | i < r}`] CYCLE_CLOSED) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `{i | i < r /\ SIDE G c d (p i:A,p (s i))}`) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
        ASM_MESON_TAC[SIDE_RULES];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[]];
      SET_TAC[]]; ASM_SIMP_TAC[]] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [gG; `c:A list`; `d:A#A`; `(p:num->A) i`;
    `(p:num->A) (s(i:num))`] SIDE_THIRD) THEN
  ASM_SIMP_TAC[]);;

(* an edge that is not inside, with the third vertex of its region inside    *)

let DISC_EDGE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s r x y.
     DISC G c d p s r /\ ADJ G x y /\ ~(x IN INSIDE G c d) /\
     ~(y IN INSIDE G c d) /\ NEXT G y x IN INSIDE G c d
     ==> ?i. i < r /\ x = p i /\ y = p (s i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_SIDE) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DISC]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `t = NEXT G y (x:A)` THEN
  SUBGOAL_THEN `TRI G x y (t:A)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ G t (x:A) /\ ADJ G t y` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TRI; ROTATION_ADJ]; ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `c:A list`; `d:A#A`; `t:A`; `x:A`] INSIDE_ADJ) THEN
  MP_TAC(ISPECL [gG; `c:A list`; `d:A#A`; `t:A`; `y:A`] INSIDE_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `SIDE G c d (x:A,y)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SIDE_TRI; TRI_CYCLE]; ALL_TAC] THEN
  SUBGOAL_THEN `ON_CIRCUIT c (x:A,y)` MP_TAC THENL
   [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ON_CIRCUIT c ((p:num->A) k,p(s k))` MP_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ON_CIRCUIT] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN2 ASSUME_TAC
    ASSUME_TAC)) THEN
  MP_TAC(ISPECL [gG; `c:A list`; `j:num`; `d:A#A`] JORDAN) THEN
  ANTS_TAC THENL [CONJ_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SIDE G c d ((p:num->A) k,p(s k)) /\
                SIDE G c d (p(s k),(p:num->A) k)` MP_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN MP_TAC) THEN REWRITE_TAC[PAIR_EQ] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN MESON_TAC[]);;

let DISC_CONNECTED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s r.
     DISC G c d p s r ==> CONNECTED (SUB G {v | ~(v IN INSIDE G c d)})`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_FACTS) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DISC]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `H = SUB (G:(A->bool)#(A->A->bool)#(A->A->A))
                      {v | ~(v IN INSIDE G c d)}` THEN
  SUBGOAL_THEN `ROTATION (H:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL [ASM_MESON_TAC[PLANE; PLANE_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `(!x:A. x IN VERT H <=>
                       x IN VERT G /\ ~(x IN INSIDE G c d)) /\
     (!x y. ADJ H x y <=> ADJ G x y /\ ~(x IN INSIDE G c d) /\
                          ~(y IN INSIDE G c d))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[SUB_PARTS; IN_INTER; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. MEM x c ==> ~(x IN INSIDE G c d)` ASSUME_TAC THENL
   [REWRITE_TAC[INSIDE; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. MEM x c /\ MEM y c ==> RTC (ADJ H) x y`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!i:num. i < r ==> !k. FPOW s k i < r /\
                       RTC (ADJ H) (p i:A) (p (FPOW s k i))` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
      ASM_REWRITE_TAC[FPOW; RTC_REFL] THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC RTC_TRANS THEN
      EXISTS_TAC `(p:num->A) (FPOW s k i)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RTC_INC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [CYCLE]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `k:num`
      (SUBST1_TAC o SYM)) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC RTC_CONNECTED THEN EXISTS_TAC `(p:num->A) 0` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!x y:A. RTC (ADJ G) x y
     ==> ~(x IN INSIDE G c d) /\ y = p 0 ==> RTC (ADJ H) x y` MP_TAC THENL
   [MATCH_MP_TAC RTC_INDUCT_R THEN REWRITE_TAC[RTC_REFL] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN
    STRIP_TAC THEN STRIP_TAC THEN
    ASM_CASES_TAC `(y:A) IN INSIDE G c d` THENL
     [SUBGOAL_THEN `MEM (x:A) c` ASSUME_TAC THENL
       [ASM_MESON_TAC[INSIDE_ADJ; ROTATION_ADJ]; ASM_MESON_TAC[]];
      MATCH_MP_TAC RTC_TRANS THEN EXISTS_TAC `y:A` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RTC_INC THEN ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]];
    ASM_MESON_TAC[]]);;

(* what is not inside, with c as the infinite region                         *)

let DISC_NEAR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s r H b.
     DISC G c d p s r /\ H = SUB G {v | ~(v IN INSIDE G c d)} /\
     b = (\i. p i,p (s i))
     ==> NEAR_TRIANGULATION H (IMAGE b {i | i < r}) /\
         CARD (IMAGE b {i | i < r}) = r /\
         (!i. i < r ==> FACE H (b i) = b (s i)) /\
         !u v w. TRI H u v w /\ ~((u,v) IN IMAGE b {i | i < r}) <=>
                 TRI G u v w /\ u IN VERT H /\ v IN VERT H /\ w IN VERT H`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 SUBST_ALL_TAC ASSUME_TAC)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_SIDE) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP DISC_CONNECTED) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DISC]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!i:num. i < r ==> ~((p i:A) IN INSIDE G c d)` ASSUME_TAC THENL
   [REWRITE_TAC[INSIDE; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < r
     ==> FACE (SUB G {v | ~(v IN INSIDE G c d)}) (p i:A,p (s i)) =
         (p (s i),p (s (s i)))` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[FACE; SUB_PARTS; PAIR_EQ] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `i:num` th) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `m:num`
        (STRIP_ASSUME_TAC o check (is_conj o concl)))) THEN
    MP_TAC(ISPECL [`\y:A. y IN {v | ~(v IN INSIDE G c d)}`;
      `NEXT G ((p:num->A) (s(i:num)))`; `(p:num->A) i`; `m:num`]
      FIRST_UNIQUE) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `{v:A | ~(v IN INSIDE G c d)}`; `b:num->A#A`;
    `s:num->num`; `{i:num | i < r}`] NEAR_SUB) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM; IN_DARTS; SUB_PARTS] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_SIMP_TAC[];
      REWRITE_TAC[PAIR_EQ] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC DISC_EDGE THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
  MATCH_MP_TAC CARD_IMAGE_INJ THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; IN_ELIM_THM; PAIR_EQ] THEN
  ASM_MESON_TAC[]);;

(* the inside is connected                                                   *)

let DISC_INSIDE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s r.
     DISC G c d p s r
     ==> ?t. t IN INSIDE G c d /\
             !v. v IN INSIDE G c d
                 ==> RTC (\u v. ADJ G u v /\ u IN INSIDE G c d /\
                                v IN INSIDE G c d) t v`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_SIDE) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DISC]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i0:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!i:num. i < r ==> ~((p i:A) IN INSIDE G c d)` ASSUME_TAC THENL
   [REWRITE_TAC[INSIDE; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `X = \u v:A. ADJ G u v /\ u IN INSIDE G c d /\
                          v IN INSIDE G c d` THEN
  ABBREV_TAC `t = NEXT G (p (s i0)) ((p:num->A) i0)` THEN
  EXISTS_TAC `t:A` THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v:A. ADJ G u v /\ u IN INSIDE G c d /\ RTC X t u /\
                        v IN INSIDE G c d ==> RTC X t v` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RTC_TRANS THEN EXISTS_TAC `u:A` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RTC_INC THEN EXPAND_TAC "X" THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!d' e. SIDE G c d' e
     ==> d' = d
         ==> SIDE G c d e /\ ADJ G (FST e) (SND e) /\
             (FST e IN INSIDE G c d ==> RTC X t (FST e)) /\
             (SND e IN INSIDE G c d ==> RTC X t (SND e)) /\
             (NEXT G (SND e) (FST e) IN INSIDE G c d
              ==> RTC X t (NEXT G (SND e) (FST e:A)))` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (BINDER_CONV o BINDER_CONV o LAND_CONV o RATOR_CONV o
      RATOR_CONV) [SIDE] THEN
    MATCH_MP_TAC RTC_INDUCT_L THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[RTC_REFL] THEN
      ASM_MESON_TAC[SIDE_RULES]; ALL_TAC] THEN
    REWRITE_TAC[] THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `x':A`; `y':A`] THEN
    DISCH_THEN(fun th -> DISCH_TAC THEN MP_TAC(CONJUNCT2 th) THEN
      MP_TAC(CONJUNCT1 th)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ABBREV_TAC `z = NEXT G y (x:A)` THEN
    SUBGOAL_THEN `TRI G x y (z:A)` MP_TAC THENL
     [ASM_MESON_TAC[TRIANGULAR]; REWRITE_TAC[TRI] THEN STRIP_TAC] THEN
    MP_TAC(ISPECL [gG; `c:A list`] SIDE_RULES) THEN STRIP_TAC THEN
    STRIP_TAC THENL
     [SUBGOAL_THEN `x':A = y /\ y':A = z` STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o check (mentions
          `FACE (G:(A->bool)#(A->A->bool)#(A->A->A))`) o
          check (is_eq o concl)) THEN
        ASM_REWRITE_TAC[FACE; PAIR_EQ]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      SUBGOAL_THEN `x':A = y /\ y':A = x` STRIP_ASSUME_TAC THENL
       [ASM_MESON_TAC[PAIR_EQ]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ADJ G (y:A) x` ASSUME_TAC THENL
       [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SIDE_FLIP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ADJ G x (NEXT G x (y:A)) /\ ADJ G y (NEXT G x y)`
      STRIP_ASSUME_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPECL [`y:A`; `x:A`] o CONJUNCT2 o
          GEN_REWRITE_RULE I [TRIANGULAR]) THEN
        ASM_REWRITE_TAC[TRI] THEN ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
      SUBGOAL_THEN `(x:A) IN INSIDE G c d \/ y IN INSIDE G c d` MP_TAC THENL
       [SUBGOAL_THEN `~MEM (x:A) c \/ ~MEM y c` MP_TAC THENL
         [REWRITE_TAC[GSYM DE_MORGAN_THM] THEN STRIP_TAC THEN
          SUBGOAL_THEN `~ON_CIRCUIT c (x:A,y)` MP_TAC THENL
           [ASM_REWRITE_TAC[]; REWRITE_TAC[]] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
           [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
          CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
        MATCH_MP_TAC MONO_OR THEN CONJ_TAC THEN DISCH_TAC THEN
        MATCH_MP_TAC SIDE_INSIDE THENL
         [EXISTS_TAC `y:A`; EXISTS_TAC `x:A`] THEN
        CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        ASM_REWRITE_TAC[];
        STRIP_TAC THEN ASM_MESON_TAC[]]]; ALL_TAC] THEN
  X_GEN_TAC `v:A` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE (RAND_CONV) [INSIDE]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[FST]);;

(* a 4-colouring gives a tri-colouring, also of a near-triangulation         *)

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
(* A minimal counterexample can be coloured with one colour for a connected  *)
(* set J, if two vertices of J that are neighbours are not counted.          *)
(* ------------------------------------------------------------------------- *)

let CONTRACT_COLOUR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) J t u.
     MINIMAL_COUNTEREXAMPLE G /\ t IN J /\ u IN J /\ ~(t = u) /\
     (!v. v IN J ==> RTC (\u v. ADJ G u v /\ u IN J /\ v IN J) t v)
     ==> ?c:A->num. (!v. v IN VERT G ==> c v < 4) /\
                    (!u v. u IN J /\ v IN J ==> c u = c v) /\
                    (!u v. ADJ G u v /\ ~(u IN J /\ v IN J)
                           ==> ~(c u = c v))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  ABBREV_TAC `X = \u v:A. ADJ G u v /\ u IN J /\ v IN J` THEN
  SUBGOAL_THEN `!u v. (X:A->A->bool) u v <=> ADJ G u v /\ u IN J /\ v IN J`
  ASSUME_TAC THENL [EXPAND_TAC "X" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. RTC (X:A->A->bool) x y ==> x = y \/ x IN J /\ y IN J`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RTC_INDUCT THEN ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?a b. (X:A->A->bool) a b` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    PURE_REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
    SUBGOAL_THEN `!x y. RTC (X:A->A->bool) x y ==> x = y` MP_TAC THENL
     [MATCH_MP_TAC RTC_INDUCT THEN CONJ_TAC THENL
       [ASM_MESON_TAC[]; MESON_TAC[]]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  MP_TAC(ISPECL [`SIZE (G:(A->bool)#(A->A->bool)#(A->A->A))`; gG;
    `X:A->A->bool`] CONTRACT_SET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[]] THEN
    ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(A->bool)#(A->A->bool)#(A->A->A)`
    (X_CHOOSE_THEN `m:A->A` (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC))) THEN
  SUBGOAL_THEN `COLOURABLE (H:(A->bool)#(A->A->bool)#(A->A->A))` MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[COLOURABLE; COLOURING]] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x y. RTC (X:A->A->bool) x y ==> m x = (m y:A)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RTC_INDUCT THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; MESON_TAC[]]; ALL_TAC] THEN
  EXISTS_TAC `\x:A. c(m x:A):num` THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* vertex colours k i of the circuit, and the colours of its edges i, t i    *)

let RIM_TUPLE = new_definition
 `RIM_TUPLE r t (k:num->num) =
    (\i:num. if i < r then TAIT (k i) (k (t i)) else &0)`;;

let RIM_LIFT = prove
 (`!(H:(A->bool)#(A->A->bool)#(A->A->A)) p t r out c.
     ROTATION H /\ COLOURING H c
     ==> RIM_TUPLE r t (\i. c (p i)) IN LIFTS r (\i. p i,p (t i)) H out`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[LIFTS; IN_ELIM_THM; RING_COLOURINGS; RIM_TUPLE] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[TAIT_COLOUR];
    ALL_TAC] THEN
  EXISTS_TAC `\u v:A. TAIT (c u) (c v)` THEN
  ASM_SIMP_TAC[COLOURING_TRICOLOURING]);;

(* what the contractions give for the other side                             *)

let RIM_OK = new_definition
 `RIM_OK r t (k:num->num) <=>
    (!i. i < r ==> k i < 4) /\ (!i. i < r ==> ~(k i = k (t i)))`;;

let DISC_COLOURS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s t r H out S.
     MINIMAL_COUNTEREXAMPLE G /\ DISC G c d p s r /\
     H = SUB G {v | ~(v IN INSIDE G c d)} /\
     (!i. i < r ==> t i < r /\ ADJ G (p i) (p (t i))) /\
     S = LIFTS r (\i. p i,p (t i)) H out
     ==> (?k. RIM_OK r t k /\ RIM_TUPLE r t k IN S) /\
         (!i j. i < r /\ j < r /\ ~(i = j) /\ ~ADJ G (p i) (p j)
                ==> ?k. RIM_OK r t k /\ k i = k j /\ RIM_TUPLE r t k IN S) /\
         (2 <= CARD (INSIDE G c d)
          ==> ?k h. RIM_OK r t k /\ h < 4 /\ (!i. i < r ==> ~(k i = h)) /\
                    RIM_TUPLE r t k IN S)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP DISC_SIDE) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP DISC_INSIDE) THEN
  DISCH_THEN(X_CHOOSE_THEN `z:A` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [DISC]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `I1 = INSIDE (G:(A->bool)#(A->A->bool)#(A->A->A)) c d` THEN
  SUBGOAL_THEN `!v:A. v IN I1 ==> ~MEM v c /\ v IN VERT G` ASSUME_TAC THENL
   [EXPAND_TAC "I1" THEN REWRITE_TAC[INSIDE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < r ==> ~((p:num->A) i IN I1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ROTATION (H:(A->bool)#(A->A->bool)#(A->A->A)) /\
     (!v:A. v IN VERT H <=> v IN VERT G /\ ~(v IN I1)) /\
     (!u v. ADJ H u v <=> ADJ G u v /\ ~(u IN I1) /\ ~(v IN I1))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SUB_PARTS; IN_INTER; IN_ELIM_THM] THEN
    ASM_MESON_TAC[PLANE; PLANE_SUB]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    lhand(concl th) = `H:(A->bool)#(A->A->bool)#(A->A->A)`)) THEN
  SUBGOAL_THEN `!c:A->num.
      (!v. v IN VERT G ==> c v < 4) /\
      (!u v. ADJ G u v /\ ~(u IN I1) /\ ~(v IN I1) ==> ~(c u = c v))
      ==> RIM_OK r t (\i:num. c (p i:A)) /\
          RIM_TUPLE r t (\i. c (p i)) IN LIFTS r (\i. p i,p (t i)) H out`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:A->num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[RIM_OK] THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC RIM_LIFT THEN
      ASM_REWRITE_TAC[COLOURING] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [gG; `{v:A | ~(v IN I1)}`; `z:A`] MIN_SUB) THEN
    ASM_SIMP_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A->num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `\v:A. if v IN I1 then 0 else k v`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
        ARITH_TAC; ASM_SIMP_TAC[]]; REWRITE_TAC[]] THEN
    DISCH_TAC THEN
    EXISTS_TAC `\i. if p i IN I1 then 0 else (k:A->num) (p (i:num))` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [gG; `(p:num->A) i INSERT p j INSERT I1`; `z:A`;
      `(p:num->A) i`] CONTRACT_COLOUR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_INSERT] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      ABBREV_TAC `Y = \u v:A. ADJ G u v /\
         (u = p (i:num) \/ u = p j \/ u IN I1) /\
         (v = p i \/ v = p j \/ v IN I1)` THEN
      SUBGOAL_THEN `!v:A. v IN I1 ==> RTC Y z v` ASSUME_TAC THENL
       [GEN_TAC THEN DISCH_TAC THEN
        SUBGOAL_THEN `!x y:A. RTC (\u v. ADJ G u v /\ u IN I1 /\ v IN I1) x y
                              ==> RTC Y x y` MATCH_MP_TAC THENL
         [MATCH_MP_TAC RTC_MONO_LE THEN EXPAND_TAC "Y" THEN SIMP_TAC[];
          ASM_SIMP_TAC[]]; ALL_TAC] THEN
      SUBGOAL_THEN `!l. l < r /\ (l = i \/ l = j) ==> RTC Y z ((p:num->A) l)`
      ASSUME_TAC THENL
       [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC RTC_TRANS THEN
        EXISTS_TAC `NEXT G (p (s l)) ((p:num->A) l)` THEN
        ASM_SIMP_TAC[] THEN MATCH_MP_TAC RTC_INC THEN EXPAND_TAC "Y" THEN
        ASM_SIMP_TAC[] THEN
        FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
          GEN_REWRITE_RULE I [TRIANGULAR]) THEN
        ASM_SIMP_TAC[TRI]; ALL_TAC] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:A->num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\i:num. k (p i:A):num` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:A->num` o check (mentions `LIFTS:num->
      (num->A#A)->(A->bool)#(A->A->bool)#(A->A->A)->(A#A->bool)->
      (num->int)->bool`)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[ROTATION_ADJ]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `?y:A. y IN I1 /\ ~(z = y)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `I1 = {z:A}` SUBST_ALL_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `2 <= CARD {z:A}` THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `I1:A->bool`; `z:A`; `y:A`] CONTRACT_COLOUR) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:A->num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\i:num. k (p i:A):num` THEN EXISTS_TAC `(k:A->num) z` THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:A->num` o check (mentions `LIFTS:num->
    (num->A#A)->(A->bool)#(A->A->bool)#(A->A->A)->(A#A->bool)->
    (num->int)->bool`)) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ABBREV_TAC `y' = NEXT G (p (s (i:num))) ((p:num->A) i)` THEN
  SUBGOAL_THEN `(y':A) IN I1 /\ ADJ G (p (i:num)) y'` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "y'" THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [TRIANGULAR]) THEN
    ASM_SIMP_TAC[TRI] THEN ASM_MESON_TAC[ROTATION_ADJ]; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* A circuit without chords has a disc at each side.                         *)
(* ------------------------------------------------------------------------- *)

let CLOSED_EMPTY = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d D.
     (!x y. (x,y) IN D
            ==> (y,NEXT G y x) IN D /\ MEM x c /\
                (~ON_CIRCUIT c (x,y) ==> (y,x) IN D)) /\
     d IN D
     ==> INSIDE G c d = {}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!d e:A#A. SIDE G c d e ==> d IN D ==> e IN D` ASSUME_TAC THENL
   [REWRITE_TAC[SIDE] THEN MATCH_MP_TAC RTC_INDUCT THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REWRITE_TAC[FORALL_PAIR_THM; FACE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; INSIDE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* one step forward and one step back on r places in a circle                *)

let STEPS = new_definition
 `STEPS r (s:num->num) t <=>
    CYCLE s {i | i < r} /\ CYCLE t {i | i < r} /\
    !i. i < r ==> s i < r /\ t i < r /\ s(t i) = i /\ t(s i) = i /\
                  ~(s(s i) = i) /\ ~(t(t i) = i) /\ ~(s i = i)`;;

let STEPS_SYM = prove
 (`!r s t. STEPS r s t <=> STEPS r t s`,
  REWRITE_TAC[STEPS] THEN MESON_TAC[]);;

let STEPS_MOD = prove
 (`!r. r = 3 \/ r = 4 \/ r = 5
       ==> STEPS r (\i. (i + 1) MOD r) (\i. (i + r - 1) MOD r)`,
  let ex_tac k = EXISTS_TAC(mk_small_numeral k) THEN
    CONV_TAC(TOP_DEPTH_CONV num_CONV) THEN REWRITE_TAC[FPOW] THEN
    CONV_TAC NUM_REDUCE_CONV THEN NO_TAC in
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[STEPS; CYCLE; IN_ELIM_THM; IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  (REPEAT CONJ_TAC THENL
    [CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
     CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
     CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
     MAP_FIRST ex_tac [0;1;2;3;4];
     CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV;
     CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
     CONV_TAC EXPAND_CASES_CONV THEN REPEAT CONJ_TAC THEN
     MAP_FIRST ex_tac [0;1;2;3;4];
     CONV_TAC EXPAND_CASES_CONV THEN CONV_TAC NUM_REDUCE_CONV]));;

let DISC_MAKE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c p s t r i0.
     PLANE G /\ TRIANGULAR G /\ CIRCUIT G c /\ STEPS r s t /\ i0 < r /\
     (!u v. u IN VERT G /\ v IN VERT G ==> RTC (ADJ G) u v) /\
     (!i j. i < r /\ j < r /\ p i = p j ==> i = j) /\
     (!x:A. MEM x c <=> ?i. i < r /\ x = p i) /\
     (!x y. ON_CIRCUIT c (x,y) <=>
            ?i. i < r /\ (x = p i /\ y = p (s i) \/ x = p (s i) /\ y = p i)) /\
     (!x y. MEM x c /\ MEM y c /\ ADJ G x y ==> ON_CIRCUIT c (x,y)) /\
     ~(INSIDE G c (p i0,p (s i0)) = {})
     ==> DISC G c (p i0,p (s i0)) p s r`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [STEPS]) THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. ON_CIRCUIT c (x,y) ==> ADJ G x y` ASSUME_TAC THENL
   [ASM_MESON_TAC[ON_CIRCUIT_MEM; ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!i:num. i < r ==> ADJ G ((p:num->A) i) (p (s i))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[DISC] THEN
  REPLICATE_TAC 3 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  CONJ_TAC THENL [REWRITE_TAC[IN_DARTS] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  X_GEN_TAC `i:num` THEN REPEAT DISCH_TAC THEN
  ABBREV_TAC `x = NEXT G (p (s (i:num):num)) ((p:num->A) i)` THEN
  SUBGOAL_THEN `TRI G ((p:num->A) i) (p (s (i:num))) x` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o
      GEN_REWRITE_RULE I [TRIANGULAR]) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TRI]) THEN
  SUBGOAL_THEN `~((x:A) = p (i:num)) /\ ~(x = p (s i:num))` STRIP_ASSUME_TAC
  THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) = p (s (s (i:num):num):num)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ON_CIRCUIT c ((p:num->A) (s (i:num)),x)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN `j:num = s (i:num)` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]];
      SUBGOAL_THEN `(s:num->num) i = s j` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `j:num = i` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ASM_MESON_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:A) = p (t (i:num):num)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ON_CIRCUIT c ((p:num->A) i,x)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_MESON_TAC[ROTATION_ADJ]];
      ALL_TAC] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THENL
     [SUBGOAL_THEN `j:num = i` SUBST_ALL_TAC THENL
       [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
      SUBGOAL_THEN `i:num = s (j:num)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_MESON_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `(s:num->num) (s i) = t i` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i0:num = i \/ i0 = s i \/ i0 = t (i:num)` ASSUME_TAC THENL
   [SUBGOAL_THEN `!k. FPOW s k i = i \/ FPOW s k i = s i \/
                      FPOW s k i = (t:num->num) i` ASSUME_TAC THENL
     [INDUCT_TAC THEN REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `CYCLE s {i:num | i < r}` THEN
    REWRITE_TAC[CYCLE; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `i0:num`] o CONJUNCT2) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl) o
    check (mentions `INSIDE (G:(A->bool)#(A->A->bool)#(A->A->A))`)) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC CLOSED_EMPTY THEN
  EXISTS_TAC `{((p:num->A) i,p(s (i:num):num)),(p(s i),x),(x,p i)}` THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
      (CONJUNCTS_THEN SUBST1_TAC)) THEN
    (CONJ_TAC THENL
      [FIRST_ASSUM(fun th -> REWRITE_TAC[GEN_REWRITE_RULE I [TRI] th]);
       ALL_TAC] THEN
     CONJ_TAC THENL
      [TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
     MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN
     REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
     ASM_MESON_TAC[]);
    FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_REWRITE_TAC[IN_INSERT] THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Colourings of the two sides that agree on the circuit give one of G.      *)
(* ------------------------------------------------------------------------- *)

let DISC_CIRCUIT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d p s r.
     DISC G c d p s r ==> CIRCUIT G c`,
  REWRITE_TAC[DISC] THEN SIMP_TAC[]);;

let GLUE_SIDES = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c x y p s t r H1 H2 o1 o2 k1 k2.
     TRIANGULAR G /\ DISC G c (x,y) p s r /\ DISC G c (y,x) p t r /\
     STEPS r s t /\ DISJOINT (INSIDE G c (x,y)) (INSIDE G c (y,x)) /\
     H1 = SUB G {v | ~(v IN INSIDE G c (x,y))} /\
     H2 = SUB G {v | ~(v IN INSIDE G c (y,x))} /\
     (!u v w. TRI H1 u v w /\ ~((u,v) IN o1) <=>
              TRI G u v w /\ u IN VERT H1 /\ v IN VERT H1 /\ w IN VERT H1) /\
     (!u v w. TRI H2 u v w /\ ~((u,v) IN o2) <=>
              TRI G u v w /\ u IN VERT H2 /\ v IN VERT H2 /\ w IN VERT H2) /\
     TRICOLOURING H1 o1 k1 /\ TRICOLOURING H2 o2 k2 /\
     (!i. i < r ==> k1 (p i) (p (s i)) = k2 (p i) (p (s i)):int)
     ==> ?k. TRICOLOURING G {} k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [gG; `c:A list`; `(x:A,y:A)`; `p:num->A`; `s:num->num`;
    `r:num`] DISC_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CIRCUIT G (c:A list)` ASSUME_TAC THENL
   [FIRST_ASSUM(ACCEPT_TAC o MATCH_MP DISC_CIRCUIT); ALL_TAC] THEN
  ABBREV_TAC `I1 = INSIDE (G:(A->bool)#(A->A->bool)#(A->A->A)) c (x,y)` THEN
  ABBREV_TAC `I2 = INSIDE (G:(A->bool)#(A->A->bool)#(A->A->A)) c (y,x)` THEN
  SUBGOAL_THEN `!u v:A. ADJ G u v /\ u IN I1 ==> ~(u IN I2) /\ ~(v IN I2)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `~((u:A) IN I2)` ASSUME_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [gG; `c:A list`; `(y:A,x:A)`; `v:A`; `u:A`]
      INSIDE_ADJ) THEN
    MP_TAC(ISPECL [gG; `c:A list`; `(x:A,y:A)`; `u:A`; `v:A`]
      INSIDE_ADJ) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!v:A. v IN VERT H1 <=> v IN VERT G /\ ~(v IN I1)) /\
    (!u v. ADJ H1 u v <=> ADJ G u v /\ ~(u IN I1) /\ ~(v IN I1)) /\
    (!v:A. v IN VERT H2 <=> v IN VERT G /\ ~(v IN I2)) /\
    (!u v. ADJ H2 u v <=> ADJ G u v /\ ~(u IN I2) /\ ~(v IN I2))`
  MP_TAC THENL
   [ASM_REWRITE_TAC[SUB_PARTS; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    mem (lhand(concl th)) [`H1:(A->bool)#(A->A->bool)#(A->A->A)`;
      `H2:(A->bool)#(A->A->bool)#(A->A->A)`]))) THEN
  STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TRICOLOURING; TRICOLOURING_MODULO]) THEN
  ABBREV_TAC `k = \u v:A. if u IN I1 \/ v IN I1 then k2 u v
                          else k1 u v:int` THEN
  SUBGOAL_THEN `!u v:A. ADJ G u v ==> k u v = k v u:int` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "k" THEN
    ASM_CASES_TAC `(u:A) IN I1` THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(v:A) IN I1` THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v:A. ADJ G u v ==> COLOUR (k u v)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "k" THEN
    ASM_CASES_TAC `(u:A) IN I1` THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `(v:A) IN I1` THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v w:A. TRI G u v w /\ (u IN I1 \/ v IN I1 \/ w IN I1)
                          ==> k u v = k2 u v:int` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN EXPAND_TAC "k" THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN
    MP_TAC(ISPECL [gG; `c:A list`; `(x:A,y:A)`; `p:num->A`; `s:num->num`;
      `r:num`; `u:A`; `v:A`] DISC_EDGE) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[TRI]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  EXISTS_TAC `k:A->A->int` THEN
  REWRITE_TAC[TRICOLOURING; TRICOLOURING_MODULO; NOT_IN_EMPTY] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `TRI G v w (u:A) /\ TRI G w u v` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TRI_CYCLE]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ G (u:A) v /\ ADJ G v w /\ ADJ G w u` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TRI]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:A) IN VERT G /\ v IN VERT G /\ w IN VERT G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ASM_CASES_TAC `(u:A) IN I1 \/ v IN I1 \/ w IN I1` THENL
   [SUBGOAL_THEN `k u v = k2 u v:int /\ k v w = k2 v w:int /\
                  k (w:A) (u:A) = k2 w u:int` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `~((u:A) IN I2) /\ ~(v IN I2) /\ ~(w IN I2)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    SUBGOAL_THEN `TRI H2 (u:A) v w /\ ~((u,v) IN o2)` MP_TAC THENL
     [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]];
    SUBGOAL_THEN `k u v = k1 u v:int /\ k v w = k1 v w:int /\
                  k (w:A) (u:A) = k1 w u:int` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN ASM_MESON_TAC[]; ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `TRI H1 (u:A) v w /\ ~((u,v) IN o1)` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]]);;

let INSIDES_DISJOINT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c i.
     PLANE G /\ CIRCUIT G c /\ i < LENGTH c
     ==> DISJOINT (INSIDE G c (EL i c,SUCC c i))
                  (INSIDE G c (SUCC c i,EL i c))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
  X_GEN_TAC `v:A` THEN REWRITE_TAC[INSIDE] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[PLANE]; ALL_TAC] THEN
  ASM_MESON_TAC[JORDAN_2; SIDE_VERTEX]);;

(* ------------------------------------------------------------------------- *)
(* Consistent sets of colourings of a ring of 3, 4 or 5 edges.               *)
(* ------------------------------------------------------------------------- *)

let SWAP = new_definition
 `SWAP (x:int) y = if y = x then y else --(x + y)`;;

let SWAP_FACTS = prove
 (`!x y. COLOUR x /\ COLOUR y
         ==> COLOUR (SWAP x y) /\ (SWAP x y = x <=> y = x)`,
  REWRITE_TAC[COLOUR] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[SWAP] THEN
  CONV_TAC INT_REDUCE_CONV);;

let SWAP_INJ = prove
 (`!x y z. SWAP x y = SWAP x z /\ COLOUR x /\ COLOUR y /\ COLOUR z ==> y = z`,
  REWRITE_TAC[COLOUR] THEN REPEAT STRIP_TAC THEN POP_ASSUM_LIST(MP_TAC o
    end_itlist CONJ) THEN REWRITE_TAC[SWAP] THEN INT_ARITH_TAC);;

(* the two colours other than x may change places                            *)

let KEMPE_ALL = prove
 (`!r S c x. CONSISTENT r S /\ c IN S /\ COLOUR x
             ==> (\i. if i < r then SWAP x (c i) else &0) IN S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONSISTENT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < r ==> COLOUR (c i)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(c:num->int) IN RING_COLOURINGS r` MP_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[RING_COLOURINGS; IN_ELIM_THM]] THEN
    MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:num->int`; `x:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(num#num)#bool->bool` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_COLOURINGS; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[SWAP_FACTS]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FITS; SIGNED_MATCHING]) THEN
  REWRITE_TAC[FITS] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[SWAP_FACTS] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`; `s:bool`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i < r /\ j < r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LT_TRANS]; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `c (i:num) = c j:int <=> s` (SUBST1_TAC o SYM) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  EQ_TAC THENL [ASM_MESON_TAC[SWAP_INJ]; SIMP_TAC[]]);;

(* four edges with the two other colours: the first changes together with    *)
(* the second or with the last one                                           *)

let KEMPE_FOUR = prove
 (`!r S c x i j k l.
     CONSISTENT r S /\ c IN S /\ COLOUR x /\
     i < j /\ j < k /\ k < l /\ l < r /\
     (!m. m < r ==> (~(c m = x) <=> m = i \/ m = j \/ m = k \/ m = l))
     ==> ?n. (n = j \/ n = l) /\
             (\m. if m = i \/ m = n then SWAP x (c m) else c m) IN S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONSISTENT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. if i < r then COLOUR (c i) else c i = &0` ASSUME_TAC THENL
   [SUBGOAL_THEN `(c:num->int) IN RING_COLOURINGS r` MP_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[RING_COLOURINGS; IN_ELIM_THM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < r ==> COLOUR (c i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i < r /\ j < r /\ k < r` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:num->int`; `x:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(num#num)#bool->bool` STRIP_ASSUME_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FITS; SIGNED_MATCHING]) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!a b s. ((a,b),s) IN (M:(num#num)#bool->bool)
      ==> a < b /\ (a = i \/ a = j \/ a = k \/ a = l) /\
          (b = i \/ b = j \/ b = k \/ b = l)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `a:num < b /\ b < r /\ a < r` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LT_TRANS]; ASM_REWRITE_TAC[]] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?n s. ((i,n),s) IN (M:(num#num)#bool->bool)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `?n s. ((i,n),s) IN (M:(num#num)#bool->bool) \/
                       ((n,i),s) IN M`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `n < i /\ (n = i \/ n = j \/ n = k \/ n = l)` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `~(n:num = k)` ASSUME_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    SUBGOAL_THEN `?q t. ((j,q),t) IN (M:(num#num)#bool->bool) \/
                       ((q,j),t) IN M`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];
      SUBGOAL_THEN `j < q /\ (q = i \/ q = j \/ q = k \/ q = l)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(((i:num,k:num),s) = ((j:num,q:num),t:bool))`
      ASSUME_TAC THENL
       [REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(k:num = q) /\ ~(i < j /\ j < k /\ k < q)` MP_TAC THENL
       [ASM_MESON_TAC[]; ASM_ARITH_TAC];
      SUBGOAL_THEN `q < j /\ (q = i \/ q = j \/ q = k \/ q = l)` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `~(((i:num,k:num),s) = ((q:num,j:num),t:bool))`
      ASSUME_TAC THENL
       [REWRITE_TAC[PAIR_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `~(i:num = q)` MP_TAC THENL
       [ASM_MESON_TAC[]; ASM_ARITH_TAC]]; ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `i < n /\ (n = i \/ n = j \/ n = k \/ n = l)` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `n < r` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_COLOURINGS; IN_ELIM_THM] THEN GEN_TAC THEN
    COND_CASES_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[SWAP_FACTS]; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  REWRITE_TAC[FITS] THEN CONJ_TAC THENL
   [X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(if m = i \/ m = n then SWAP x (c m) else c m) = x <=>
                  c (m:num) = x` SUBST1_TAC THENL
     [COND_CASES_TAC THEN ASM_SIMP_TAC[SWAP_FACTS]; ASM_MESON_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:num`; `b:num`; `t:bool`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `c (a:num) = c b:int <=> t` (SUBST1_TAC o SYM) THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a < r /\ b < r` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[LT_TRANS]; ALL_TAC] THEN
  ASM_CASES_TAC `((a:num,b:num),t:bool) = ((i,n),s)` THENL
   [POP_ASSUM MP_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN EQ_TAC THENL
     [ASM_MESON_TAC[SWAP_INJ]; SIMP_TAC[]];
    SUBGOAL_THEN `~(a:num = i) /\ ~(a = n) /\ ~(b = i) /\ ~(b = n)`
      (fun th -> REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The same for lists of colours.                                            *)
(* ------------------------------------------------------------------------- *)

let TUP = new_definition
 `TUP (l:int list) = \i. if i < LENGTH l then EL i l else &0`;;

let tup_tac n =
  REWRITE_TAC[FUN_EQ_THM; TUP; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV THEN
  X_GEN_TAC `m:num` THEN
  ASM_CASES_TAC(mk_binop `(<):num->num->bool` `m:num` (mk_small_numeral n))
  THENL
   [FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o
      MATCH_MP(ARITH_RULE(mk_imp(mk_binop `(<):num->num->bool` `m:num`
        (mk_small_numeral n),list_mk_disj(map (fun i -> mk_eq(`m:num`,
          mk_small_numeral i)) (0--(n-1))))))) THEN
    CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC el_conv)) THEN
    REWRITE_TAC[];
    ASM_REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM_ARITH_TAC];;

let swap_thm n =
  let vs = map (fun i -> mk_var("a"^string_of_int i,`:int`)) (0--(n-1)) in
  let l = mk_list(vs,`:int`)
  and l' = mk_list(map (fun a -> list_mk_comb(`SWAP x`,[a])) vs,`:int`)
  and r = mk_small_numeral n in
  let eq = prove
   (subst [r,`r:num`; l,`l:int list`; l',`l':int list`]
     `(\i. if i < r then SWAP x (TUP l i) else &0) = TUP l'`,tup_tac n) in
  prove(list_mk_forall([`S:(num->int)->bool`; `x:int`] @ vs,
    subst [r,`r:num`; l,`l:int list`; l',`l':int list`]
      `CONSISTENT r S /\ COLOUR x ==> TUP l IN S ==> TUP l' IN S`),
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM eq] THEN
    MATCH_MP_TAC KEMPE_ALL THEN ASM_REWRITE_TAC[ETA_AX]);;

let SWAP_3,SWAP_4,SWAP_5 = swap_thm 3,swap_thm 4,swap_thm 5;;

(* the four places ps of n                                                   *)

let four_thm n ps =
  let vs = map (fun i -> mk_var("a"^string_of_int i,`:int`)) (0--(n-1)) in
  let lst f = mk_list(map (fun i -> f i (el i vs)) (0--(n-1)),`:int`) in
  let sw js = lst (fun i a -> if mem i js then mk_comb(`SWAP x`,a) else a) in
  let r = mk_small_numeral n and l = lst (fun i a -> a) in
  let [i;j;k;m] = ps in
  let eq j = prove
   (subst [l,`l:int list`; sw [i;j],`l':int list`; mk_small_numeral i,`i:num`;
           mk_small_numeral j,`j:num`]
     `(\m. if m = i \/ m = j then SWAP x (TUP l m) else TUP l m) = TUP l'`,
    tup_tac n) in
  let side = list_mk_conj(map (fun i -> let e = mk_eq(el i vs,`x:int`) in
    if mem i ps then mk_neg e else e) (0--(n-1))) in
  prove(list_mk_forall([`S:(num->int)->bool`; `x:int`] @ vs,
    subst [r,`r:num`; l,`l:int list`; sw [i;j],`l1:int list`;
           sw [i;m],`l2:int list`; side,`p:bool`]
      `CONSISTENT r S /\ COLOUR x /\ p
       ==> TUP l IN S ==> TUP l1 IN S \/ TUP l2 IN S`),
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL ([r; `S:(num->int)->bool`; mk_comb(`TUP`,l); `x:int`] @
      map mk_small_numeral ps) KEMPE_FOUR) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ANTS_TAC THENL
     [CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[TUP; LENGTH] THEN
      CONV_TAC(DEPTH_CONV(NUM_RED_CONV ORELSEC el_conv)) THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` (CONJUNCTS_THEN2 ASSUME_TAC
      MP_TAC)) THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    REWRITE_TAC[eq j; eq m] THEN SIMP_TAC[]);;

let FOUR_4 = four_thm 4 [0;1;2;3];;
let FOUR_5 = map (fun j -> four_thm 5 (subtract (0--4) [j])) (0--4);;

(* the colours of the edges of the circuit                                   *)

let rim_list n =
  let r = mk_small_numeral n in
  let k i = mk_comb(`k:num->num`,mk_small_numeral i) in
  let l = mk_list(map (fun i -> list_mk_comb(`TAIT`,[k i; k((i+1) mod n)]))
    (0--(n-1)),`:int`) in
  prove(list_mk_forall([`k:num->num`],subst [r,`r:num`; l,`l:int list`]
    `RIM_TUPLE r (\i. (i + 1) MOD r) k = TUP l`),
    GEN_TAC THEN REWRITE_TAC[RIM_TUPLE] THEN tup_tac n);;

let RIM_3,RIM_4,RIM_5 = rim_list 3,rim_list 4,rim_list 5;;

(* ------------------------------------------------------------------------- *)
(* The colourings up to a permutation of the colours: with 4 edges 0000,     *)
(* 0011, 0110 and 0101, with 5 edges three times 0, once 1 and once -1.      *)
(* ------------------------------------------------------------------------- *)

let colour_tm = function
    0 -> `&0:int` | 1 -> `&1:int` | _ -> `-- &1:int`;;
let colours_tm l = mk_list(map colour_tm l,`:int`);;

let COLOURS = prove
 (`COLOUR(-- &1) /\ COLOUR(&0) /\ COLOUR(&1)`,REWRITE_TAC[COLOUR]);;

let SWAPS = end_itlist CONJ
  (map (fun (x,y) ->
     (REWRITE_CONV[SWAP] THENC INT_REDUCE_CONV)
       (list_mk_comb(`SWAP`,[colour_tm x; colour_tm y])))
   (allpairs (fun x y -> x,y) [-1;0;1] [-1;0;1]));;

let type_ok l = match l with
    [_;_;_;_;_] -> filter (fun x -> x <> 0) l = [1;-1]
  | [_;_;_;_] -> mem l [[0;0;0;0];[0;0;1;1];[0;1;1;0];[0;1;0;1]]
  | _ -> l = [0;1;-1];;

let swap_ml x y = if x = y then y else -(x + y);;

let consistent_S = [3,ASSUME `CONSISTENT 3 S`; 4,ASSUME `CONSISTENT 4 S`;
  5,ASSUME `CONSISTENT 5 S`];;

(* TUP l IN S ==> TUP l' IN S, with l' the representative of its type        *)

let in_S l = mk_comb(mk_comb(`(IN):(num->int)->((num->int)->bool)->bool`,
  mk_comb(`TUP`,colours_tm l)),`S:(num->int)->bool`);;

let TO_TYPE =
  let step l x =
    let n = length l in
    let th = SPECL ([`S:(num->int)->bool`; colour_tm x] @ map colour_tm l)
      (assoc n [3,SWAP_3; 4,SWAP_4; 5,SWAP_5]) in
    let th1 = REWRITE_RULE[COLOURS; SWAPS; assoc n consistent_S] th in
    map (swap_ml x) l,th1 in
  let rec find k l =
    if type_ok l then [l,None] else if k = 0 then failwith "find" else
    tryfind (fun x -> let l' = map (swap_ml x) l in
      if l' = l then failwith "" else (l,Some x)::find (k - 1) l') [-1;0;1] in
  fun l ->
    let rec go = function
        [l,_] -> l,DISCH_ALL(ASSUME(in_S l))
      | (l,Some x)::rest ->
          let _,th = step l x in let l',th' = go rest in l',IMP_TRANS th th'
      | _ -> failwith "go" in
    go (find 2 l);;

(* leave out the colour x: four edges are left, two of them change           *)

let CLAUSE l x =
  let n = length l in
  let ps = filter (fun i -> el i l <> x) (0--(n-1)) in
  let th = if n = 4 then FOUR_4 else el (hd(subtract (0--4) ps)) FOUR_5 in
  let th1 = SPECL ([`S:(num->int)->bool`; colour_tm x] @ map colour_tm l) th in
  let th2 = CONV_RULE(LAND_CONV(REWRITE_CONV[COLOURS; assoc n consistent_S]
              THENC INT_REDUCE_CONV)) th1 in
  let th3 = REWRITE_RULE[SWAPS] (MP th2 TRUTH) in
  let flip j = map (fun i -> let y = el i l in
    if i = hd ps || i = el j ps then swap_ml x y else y) (0--(n-1)) in
  let _,a = TO_TYPE (flip 1) and _,b = TO_TYPE (flip 3) in
  IMP_TRANS th3 (CONJ a b |> MATCH_MP(TAUT
    `(a ==> a') /\ (b ==> b') ==> a \/ b ==> a' \/ b'`));;

let TYPES_4 = [[0;0;0;0];[0;0;1;1];[0;1;1;0];[0;1;0;1]];;
let TYPES_5 = filter type_ok (itlist (fun _ ls ->
  allpairs (fun x l -> x::l) [-1;0;1] ls) (1--5) [[]]);;

let CLAUSES_4 = end_itlist CONJ (map (fun l -> CLAUSE l (-1)) TYPES_4);;
let CLAUSES_5 = end_itlist CONJ
  (allpairs (fun l x -> CLAUSE l x) TYPES_5 [1;-1]);;

(* the colours k of the vertices: what is known about the type               *)

let tait_ml a b =
  if a + b = 1 || a + b = 5 then -1 else if a + b = 3 then 1 else 0;;

let TAITS = end_itlist CONJ
  (map (fun (a,b) -> (REWRITE_CONV[TAIT] THENC NUM_REDUCE_CONV)
     (list_mk_comb(`TAIT`,[mk_small_numeral a; mk_small_numeral b])))
   (allpairs (fun a b -> a,b) (0--3) (0--3)));;

let RIM_TYPES n prop prop_tm =
  let kn i = mk_comb(`k:num->num`,mk_small_numeral i)
  and r = mk_small_numeral n in
  let rec vert n = if n = 0 then [[]] else
    allpairs (fun x l -> x::l) (0--3) (vert (n - 1)) in
  let good = filter (fun k -> prop k && forall (fun i ->
    el i k <> el ((i + 1) mod n) k) (0--(n-1))) (vert n) in
  let edges k = map (fun i -> tait_ml (el i k) (el ((i+1) mod n) k))
    (0--(n-1)) in
  let ths = map (fun l -> let t,th = TO_TYPE l in l,(t,th))
    (setify (map edges good)) in
  let types = list_mk_disj(map in_S (setify (map (fun (_,(t,_)) -> t) ths))) in
  let facts = map (fun (l,(t,th)) -> in_S l,
    IMP_TRANS th (TAUT(mk_imp(in_S t,types)))) ths in
  let lt i = mk_binop `(<):num->num->bool` (kn i) `4`
  and ne i = mk_neg(mk_eq(kn i,kn((i + 1) mod n))) in
  let hyps = lt 0 :: flat(map (fun i -> [lt i; ne (i - 1)]) (1--(n-1))) @
    [ne (n - 1); prop_tm] in
  let rim = SPEC `k:num->num` (assoc n [3,RIM_3; 4,RIM_4; 5,RIM_5]) in
  let rim_tm = subst [r,`r:num`]
    `RIM_TUPLE r (\i. (i + 1) MOD r) k IN S` in
  let rim_eq = REWRITE_CONV[rim] rim_tm in
  let split_tac i =
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
      (ARITH_RULE `n < 4 ==> n = 0 \/ n = 1 \/ n = 2 \/ n = 3`)) in
  let var i = mk_var("b"^string_of_int i,`:num`) in
  let red_tac = CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] in
  let cases = prove
   (itlist (fun a b -> mk_imp(a,b)) (subst [r,`r:num`] `CONSISTENT r S`::hyps)
      (mk_imp(rand(concl rim_eq),types)),
    DISCH_TAC THEN
    MAP_EVERY (fun i -> SPEC_TAC(kn i,var i)) (rev(0--(n-1))) THEN
    MAP_EVERY (fun i -> GEN_TAC) (0--(n-1)) THEN
    split_tac 0 THEN
    EVERY(map (fun i -> split_tac i THEN red_tac) (1--(n-1))) THEN
    REWRITE_TAC[TAITS] THEN
    W(fun (asl,w) -> MATCH_ACCEPT_TAC(assoc (lhand w) facts))) in
  let ok = subst [r,`r:num`] `CONSISTENT r S /\
    RIM_OK r (\i. (i + 1) MOD r) k` in
  prove(mk_imp(mk_conj(ok,mk_conj(prop_tm,rim_tm)),types),
    REWRITE_TAC[rim] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] cases) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [RIM_OK]) THEN
    CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
    CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let TYPE_3 = RIM_TYPES 3 (fun k -> true) `T`;;

let EQUAL_4 = map (fun (i,j) -> RIM_TYPES 4 (fun k -> el i k = el j k)
    (mk_eq(mk_comb(`k:num->num`,mk_small_numeral i),
           mk_comb(`k:num->num`,mk_small_numeral j)))) [0,2;1,3];;

let EQUAL_5 = map (fun (i,j) -> RIM_TYPES 5 (fun k -> el i k = el j k)
    (mk_eq(mk_comb(`k:num->num`,mk_small_numeral i),
           mk_comb(`k:num->num`,mk_small_numeral j))))
  [0,2;1,3;2,4;3,0;4,1];;

let MISSED_5 = map (fun h -> RIM_TYPES 5 (fun k -> not (mem h k))
    (list_mk_conj(map (fun i -> mk_neg(mk_eq(mk_comb(`k:num->num`,
      mk_small_numeral i),mk_small_numeral h))) (0--4)))) (0--3);;

(* ------------------------------------------------------------------------- *)
(* What is known about each side, and that two disjoint sets cannot both     *)
(* have these properties.                                                    *)
(* ------------------------------------------------------------------------- *)

let SIDE_FACTS = new_definition
 `SIDE_FACTS r s S <=>
    CONSISTENT r S /\
    (?k. RIM_OK r s k /\ RIM_TUPLE r s k IN S) /\
    (!i j. i < r /\ j < r /\ ~(i = j) /\ ~(s i = j) /\ ~(s j = i)
           ==> ?k. RIM_OK r s k /\ k i = k j /\ RIM_TUPLE r s k IN S) /\
    (r = 5 ==> ?k h. RIM_OK r s k /\ h < 4 /\ (!i. i < r ==> ~(k i = h)) /\
                     RIM_TUPLE r s k IN S)`;;

let SIDE_3 = prove
 (`SIDE_FACTS 3 (\i. (i + 1) MOD 3) S ==> TUP [&0; &1; -- &1] IN S`,
  REWRITE_TAC[SIDE_FACTS] THEN STRIP_TAC THEN
  MATCH_MP_TAC TYPE_3 THEN ASM_REWRITE_TAC[]);;

let pair_fact n ths =
  let r = mk_small_numeral n in
  let one th =
    let kij = lhand(rand(lhand(concl th))) in
    let i = rand(lhand kij) and j = rand(rand kij) in
    prove(mk_imp(subst [r,`r:num`] `SIDE_FACTS r (\i. (i + 1) MOD r) S`,
                 rand(concl th)),
      REWRITE_TAC[SIDE_FACTS] THEN
      DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [i; j] o check (is_forall o concl)) THEN
      CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
      MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) in
  end_itlist CONJ (map one ths);;

let SIDE_4 = pair_fact 4 EQUAL_4;;
let SIDE_5 = pair_fact 5 EQUAL_5;;

let SIDE_MISSED = prove
 (mk_imp(`SIDE_FACTS 5 (\i. (i + 1) MOD 5) S`,rand(concl(hd MISSED_5))),
  REWRITE_TAC[SIDE_FACTS] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (can (dest_exists o snd o dest_exists o
    concl))) THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num->num` (X_CHOOSE_THEN `h:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)))) THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC o MATCH_MP
    (ARITH_RULE `h < 4 ==> h = 0 \/ h = 1 \/ h = 2 \/ h = 3`)) THENL
   (map (fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) MISSED_5));;

let side_thm n facts clauses =
  let r = mk_small_numeral n in
  let c = prove(mk_imp(subst [r,`r:num`] `SIDE_FACTS r (\i. (i + 1) MOD r) S`,
    subst [r,`r:num`] `CONSISTENT r S`),
    REWRITE_TAC[SIDE_FACTS] THEN SIMP_TAC[]) in
  end_itlist CONJ (map UNDISCH (flat(map CONJUNCTS facts)) @
    [PROVE_HYP (UNDISCH c) clauses]);;

let SIDES_4 = side_thm 4 [SIDE_4] CLAUSES_4;;
let SIDES_5 = side_thm 5 [SIDE_5; SIDE_MISSED] CLAUSES_5;;

let bool_goal n types sides =
  let v s i = mk_var(s^string_of_int i,`:bool`) in
  let tys = zip types (0--(length types - 1)) in
  let abs s = subst (map (fun (l,i) -> v s i,in_S l) tys) (concl sides) in
  mk_neg(list_mk_conj([abs "p"; abs "q"] @
    map (fun (_,i) -> mk_neg(mk_conj(v "p" i,v "q" i))) tys));;

let no_pair n types sides =
  let r = mk_small_numeral n in
  let tys = zip types (0--(length types - 1)) in
  let v s i = mk_var(s^string_of_int i,`:bool`) in
  let s1 = `S1:(num->int)->bool` and s2 = `S2:(num->int)->bool`
  and s = `S:(num->int)->bool` in
  let inst = flat(map (fun (l,i) ->
    [subst [s1,s] (in_S l),v "p" i; subst [s2,s] (in_S l),v "q" i]) tys) in
  let th = INST inst (TAUT(bool_goal n types sides)) in
  prove(subst [r,`r:num`]
    `~(SIDE_FACTS r (\i. (i + 1) MOD r) S1 /\
       SIDE_FACTS r (\i. (i + 1) MOD r) S2 /\ DISJOINT S1 S2)`,
    STRIP_TAC THEN MP_TAC th THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(INST [s1,s] (DISCH_ALL sides)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(INST [s2,s] (DISCH_ALL sides)) THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o check (mentions
      `DISJOINT:((num->int)->bool)->((num->int)->bool)->bool`)) THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let NO_PAIR = prove
 (`!r S1 S2. r = 3 \/ r = 4 \/ r = 5
     ==> ~(SIDE_FACTS r (\i. (i + 1) MOD r) S1 /\
           SIDE_FACTS r (\i. (i + 1) MOD r) S2 /\ DISJOINT S1 S2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THENL
   [STRIP_TAC THEN
    MP_TAC(INST [`S1:(num->int)->bool`,`S:(num->int)->bool`] SIDE_3) THEN
    MP_TAC(INST [`S2:(num->int)->bool`,`S:(num->int)->bool`] SIDE_3) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (mentions
      `DISJOINT:((num->int)->bool)->((num->int)->bool)->bool`)) THEN
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN
    MESON_TAC[];
    ACCEPT_TAC(no_pair 4 TYPES_4 SIDES_4);
    ACCEPT_TAC(no_pair 5 TYPES_5 SIDES_5)]);;

(* ------------------------------------------------------------------------- *)
(* No circuit of length 3, 4 or 5 without chords is short.                   *)
(* ------------------------------------------------------------------------- *)

let EL_INJ_PAIRWISE = prove
 (`!(c:A list) i j. PAIRWISE (\x y. ~(x = y)) c /\
                    i < LENGTH c /\ j < LENGTH c /\ EL i c = EL j c ==> i = j`,
  REWRITE_TAC[PAIRWISE_EL] THEN REPEAT STRIP_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `i = j \/ i < j \/ j < i:num`) THEN
  ASM_MESON_TAC[]);;

let CHORDLESS_NOT_SHORT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c.
     MINIMAL_COUNTEREXAMPLE G /\ SHORT_CIRCUIT G c /\
     (!x y. MEM x c /\ MEM y c /\ ADJ G x y ==> ON_CIRCUIT c (x,y)) ==> F`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC)) THEN
  REWRITE_TAC[SHORT_CIRCUIT] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MINIMAL_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT2 o MATCH_MP MIN_CONNECTED) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MIN_TRIANGULAR) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CIRCUIT]) THEN
  ABBREV_TAC `r = LENGTH (c:A list)` THEN
  SUBGOAL_THEN `r = 3 \/ r = 4 \/ r = 5` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = \i. (i + 1) MOD r` THEN
  ABBREV_TAC `t = \i. (i + r - 1) MOD r` THEN
  ABBREV_TAC `p = \i. EL i (c:A list)` THEN
  SUBGOAL_THEN `STEPS r s t` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN MATCH_MP_TAC STEPS_MOD THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o CONJUNCT2 o
    GEN_REWRITE_RULE I [STEPS]) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `0 < r /\ 1 < r /\ s 0 = 1 /\ t 1 = 0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
    UNDISCH_TAC `r = 3 \/ r = 4 \/ r = 5` THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `!i. SUCC c i = (p:num->A) (s i)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "s"] THEN ASM_REWRITE_TAC[SUCC]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. EL i c = (p:num->A) i` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. i < r /\ j < r /\ (p:num->A) i = p j ==> i = j`
  ASSUME_TAC THENL
   [UNDISCH_TAC `PAIRWISE (\x y:A. ~(x = y)) c` THEN
    EXPAND_TAC "p" THEN REWRITE_TAC[] THEN
    SUBST1_TAC(SYM(ASSUME `LENGTH (c:A list) = r`)) THEN
    MESON_TAC[EL_INJ_PAIRWISE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. MEM x c <=> ?i. i < r /\ x = p i` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MEM_EXISTS_EL]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. ON_CIRCUIT c (x,y) <=>
     ?i. i < r /\ (x = p i /\ y = p (s i:num) \/ x = p (s i) /\ y = p i)`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ON_CIRCUIT; PAIR_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. ON_CIRCUIT c (x,y) <=>
     ?i. i < r /\ (x = p i /\ y = p (t i:num) \/ x = p (t i) /\ y = p i)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN FIRST_X_ASSUM(fun th ->
      GEN_REWRITE_TAC LAND_CONV [th]) THEN
    EQ_TAC THEN DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THENL
     [EXISTS_TAC `(s:num->num) i` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `(s:num->num) i` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `(t:num->num) i` THEN ASM_SIMP_TAC[];
      EXISTS_TAC `(t:num->num) i` THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < r ==> ADJ G ((p:num->A) i) (p (s i:num))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `I1 = INSIDE G c ((p:num->A) 0,p 1)` THEN
  ABBREV_TAC `I2 = INSIDE G c ((p:num->A) 1,p 0)` THEN
  SUBGOAL_THEN `(~(I1:A->bool = {}) /\ (r = 5 ==> 2 <= CARD I1)) /\
                (~(I2:A->bool = {}) /\ (r = 5 ==> 2 <= CARD I2))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["I1"; "I2"] THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `DISC G c ((p:num->A) 0,p 1) p s r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [gG; `c:A list`; `p:num->A`; `s:num->num`; `t:num->num`;
      `r:num`; `0`] DISC_MAKE) THEN
    REWRITE_TAC[ASSUME `(s:num->num) 0 = 1`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `DISC G c ((p:num->A) 1,p 0) p t r` ASSUME_TAC THENL
   [MP_TAC(ISPECL [gG; `c:A list`; `p:num->A`; `t:num->num`; `s:num->num`;
      `r:num`; `1`] DISC_MAKE) THEN
    SUBGOAL_THEN `STEPS r t s` ASSUME_TAC THENL
     [ASM_MESON_TAC[STEPS_SYM]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `(t:num->num) 1 = 0`] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `H1 = SUB G {v:A | ~(v IN INSIDE G c (p 0,p 1))}` THEN
  ABBREV_TAC `H2 = SUB G {v:A | ~(v IN INSIDE G c (p 1,p 0))}` THEN
  ABBREV_TAC `o1 = IMAGE (\i. (p:num->A) i,p (s i:num)) {i | i < r}` THEN
  ABBREV_TAC `o2 = IMAGE (\i. (p:num->A) i,p (t i:num)) {i | i < r}` THEN
  ABBREV_TAC `e = \i:num. (p:num->A) i,p (s i:num)` THEN
  MP_TAC(ISPECL [gG; `c:A list`; `(p:num->A) 0,p 1`; `p:num->A`;
    `s:num->num`; `r:num`; `H1:(A->bool)#(A->A->bool)#(A->A->A)`;
    `\i:num. (p:num->A) i,p (s i:num)`] DISC_NEAR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "H1" THEN REFL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [gG; `c:A list`; `(p:num->A) 1,p 0`; `p:num->A`;
    `t:num->num`; `r:num`; `H2:(A->bool)#(A->A->bool)#(A->A->A)`;
    `\i:num. (p:num->A) i,p (t i:num)`] DISC_NEAR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    EXPAND_TAC "H2" THEN REFL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `CONSISTENT r (LIFTS r (e:num->A#A) H1 o1)` ASSUME_TAC THENL
   [MATCH_MP_TAC RSST_3_1 THEN ASM_REWRITE_TAC[WRAPS] THEN DISJ1_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i + 1) MOD r = s i` SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [EXPAND_TAC "o1" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
      EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "e" THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `CONSISTENT r (LIFTS r (e:num->A#A) H2 o2)` ASSUME_TAC THENL
   [MATCH_MP_TAC RSST_3_1 THEN ASM_REWRITE_TAC[WRAPS] THEN DISJ2_TAC THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(i + 1) MOD r = s i` SUBST1_TAC THENL
     [EXPAND_TAC "s" THEN REWRITE_TAC[]; ALL_TAC] THEN
    EXPAND_TAC "e" THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "o2" THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; PAIR_EQ] THEN
      EXISTS_TAC `(s:num->num) i` THEN ASM_SIMP_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `(s:num->num) (s i)` o
        check (mentions `H2:(A->bool)#(A->A->bool)#(A->A->A)`) o
        check (mentions `FACE:(A->bool)#(A->A->bool)#(A->A->A)->
                         A#A->A#A`)) THEN
      ASM_SIMP_TAC[]]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `LIFTS r (e:num->A#A) H1 o1`;
    `LIFTS r (e:num->A#A) H2 o2`] NO_PAIR) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ALL_TAC; ALL_TAC;
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; NOT_IN_EMPTY; LIFTS;
                IN_ELIM_THM] THEN
    X_GEN_TAC `f:num->int` THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k1:A->A->int`
        STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `k2:A->A->int`
        STRIP_ASSUME_TAC))) THEN
    MP_TAC(ISPECL [gG; `c:A list`; `(p:num->A) 0`; `(p:num->A) 1`;
      `p:num->A`; `s:num->num`; `t:num->num`; `r:num`;
      `H1:(A->bool)#(A->A->bool)#(A->A->A)`;
      `H2:(A->bool)#(A->A->bool)#(A->A->A)`; `o1:A#A->bool`; `o2:A#A->bool`;
      `k1:A->A->int`; `k2:A->A->int`] GLUE_SIDES) THEN
    ANTS_TAC THENL
     [REPLICATE_TAC 4 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      CONJ_TAC THENL
       [MP_TAC(ISPECL [gG; `c:A list`; `0`] INSIDES_DISJOINT) THEN
        ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REPLICATE_TAC 2 (CONJ_TAC THENL
        [FIRST_ASSUM(ACCEPT_TAC o SYM); ALL_TAC]) THEN
      REPLICATE_TAC 4 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `f (i:num) = k1 (FST (e i:A#A)) (SND (e i)):int /\
                    f i = k2 (FST (e i)) (SND (e i))` MP_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      EXPAND_TAC "e" THEN REWRITE_TAC[] THEN
      DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN REFL_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPEC gG RSST_2_4) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[MIN_TRIANGULATION]; ALL_TAC] THEN
    ASM_REWRITE_TAC[]] THENL
   [MP_TAC(ISPECL [gG; `c:A list`; `(p:num->A) 0,p 1`; `p:num->A`;
      `s:num->num`; `s:num->num`; `r:num`;
      `H1:(A->bool)#(A->A->bool)#(A->A->A)`; `o1:A#A->bool`;
      `LIFTS r (e:num->A#A) H1 o1`] DISC_COLOURS);
    MP_TAC(ISPECL [gG; `c:A list`; `(p:num->A) 1,p 0`; `p:num->A`;
      `t:num->num`; `s:num->num`; `r:num`;
      `H2:(A->bool)#(A->A->bool)#(A->A->A)`; `o2:A#A->bool`;
      `LIFTS r (e:num->A#A) H2 o2`] DISC_COLOURS)] THEN
  (ANTS_TAC THENL
    [REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
     CONJ_TAC THENL [FIRST_ASSUM(ACCEPT_TAC o SYM); ALL_TAC] THEN
     CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
   REWRITE_TAC[SIDE_FACTS] THEN
   REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
   CONJ_TAC THENL
    [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
     ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
     SUBGOAL_THEN `ON_CIRCUIT c ((p:num->A) i,p j)` MP_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
       CONJ_TAC THENL [EXISTS_TAC `i:num`; EXISTS_TAC `j:num`] THEN
       ASM_REWRITE_TAC[]; ALL_TAC] THEN
     FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV
       [check (mentions `s:num->num`)
         (check (mentions `ON_CIRCUIT:A list->A#A->bool`) th)]) THEN
     DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THENL
      [SUBGOAL_THEN `i:num = m /\ j = (s:num->num) m` MP_TAC;
       SUBGOAL_THEN `j:num = m /\ i = (s:num->num) m` MP_TAC] THEN
     TRY(CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
         NO_TAC) THEN
     DISCH_THEN(CONJUNCTS_THEN SUBST_ALL_TAC) THEN
     FIRST_X_ASSUM(fun th -> CONTR_TAC(REWRITE_RULE[] th));
     DISCH_TAC THEN
     FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_imp(concl th) &&
       rator(lhand(concl th)) = `(<=) 2`)) THEN
     FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC]));;

(* ------------------------------------------------------------------------- *)
(* Triangles at a chord: then there is nothing inside at one of the sides.   *)
(* ------------------------------------------------------------------------- *)

let TRI_NEXT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c.
     TRI G a b c ==> NEXT G b a = c /\ NEXT G c b = a /\ NEXT G a c = b`,
  REWRITE_TAC[TRI] THEN SIMP_TAC[]);;

let fan_tac D =
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    fst(strip_comb(concl th)) = `TRI:(A->bool)#(A->A->bool)#(A->A->A)->
                                 A->A->A->bool`))) THEN
  REPEAT(DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP TRI_NEXT)) THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC CLOSED_EMPTY THEN EXISTS_TAC D THEN
  (CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[IN_INSERT]]) THEN
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN (CONJUNCTS_THEN SUBST1_TAC)) THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ];;

let FAN_4_ONE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) l a b c d.
     TRI G a b c /\ TRI G a c d /\ MEM a l /\ MEM b l /\ MEM c l /\ MEM d l /\
     ON_CIRCUIT l (a,b) /\ ON_CIRCUIT l (b,c) /\ ON_CIRCUIT l (c,d) /\
     ON_CIRCUIT l (d,a)
     ==> INSIDE G l (a,b) = {} /\ INSIDE G l (b,c) = {} /\
         INSIDE G l (c,d) = {} /\ INSIDE G l (d,a) = {}`,
  fan_tac `{(a:A,b:A),(b,c),(c,a),(a,c),(c,d),(d,a)}`);;

let FAN_5_ONE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) l a b c d e.
     TRI G a b c /\ TRI G a c d /\ TRI G a d e /\
     MEM a l /\ MEM b l /\ MEM c l /\ MEM d l /\ MEM e l /\
     ON_CIRCUIT l (a,b) /\ ON_CIRCUIT l (b,c) /\ ON_CIRCUIT l (c,d) /\
     ON_CIRCUIT l (d,e) /\ ON_CIRCUIT l (e,a)
     ==> INSIDE G l (a,b) = {} /\ INSIDE G l (b,c) = {} /\
         INSIDE G l (c,d) = {} /\ INSIDE G l (d,e) = {} /\
         INSIDE G l (e,a) = {}`,
  fan_tac `{(a:A,b:A),(b,c),(c,a),(a,c),(c,d),(d,a),(a,d),(d,e),(e,a)}`);;

(* the edge a c has b at one side and d at the other                         *)

let TRI_TWO = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c d.
     TRIANGULAR G /\ (!l. LENGTH l = 3 ==> ~SHORT_CIRCUIT G l) /\ ~(b = d) /\
     TRI G a b c /\ ADJ G a c /\ ADJ G c d /\ ADJ G d a
     ==> TRI G a c d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [gG; `a:A`; `c:A`; `d:A`] SHORT_3) THEN
  ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_MESON_TAC[TRI_NEXT]);;

let CHORD_SYM = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     TRIANGULAR G /\ ADJ G a b ==> ADJ G b a`,
  MESON_TAC[TRIANGULAR; ROTATION_ADJ]);;

let CHORD_NOT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     TRIANGULAR G /\ ~ADJ G b a ==> ~ADJ G a b`,
  MESON_TAC[CHORD_SYM]);;

let FAN_4 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) l a b c d.
     TRIANGULAR G /\ (!l. LENGTH l = 3 ==> ~SHORT_CIRCUIT G l) /\
     ~(b = d) /\ ADJ G a c /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d a /\
     MEM a l /\ MEM b l /\ MEM c l /\ MEM d l /\
     ON_CIRCUIT l (a,b) /\ ON_CIRCUIT l (b,c) /\ ON_CIRCUIT l (c,d) /\
     ON_CIRCUIT l (d,a)
     ==> (INSIDE G l (a,b) = {} \/ INSIDE G l (b,a) = {}) /\
         (INSIDE G l (d,a) = {} \/ INSIDE G l (a,d) = {})`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ADJ G (c:A) a /\ ADJ G b a /\ ADJ G c b /\ ADJ G d c /\
                ADJ G a d`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[CHORD_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `ON_CIRCUIT l (b:A,a) /\ ON_CIRCUIT l (c,b) /\
                ON_CIRCUIT l (d,c) /\ ON_CIRCUIT l (a,d)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ON_CIRCUIT_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `a:A`; `b:A`; `c:A`] SHORT_3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `TRI G (a:A) c d` ASSUME_TAC THENL
     [MATCH_MP_TAC TRI_TWO THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [gG; `l:A list`; `a:A`; `b:A`; `c:A`; `d:A`]
        FAN_4_ONE) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    SUBGOAL_THEN `TRI G (c:A) a d` ASSUME_TAC THENL
     [MATCH_MP_TAC TRI_TWO THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [gG; `l:A list`; `a:A`; `d:A`; `c:A`; `b:A`]
        FAN_4_ONE) THEN ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[TRI_CYCLE]; SIMP_TAC[]]]]);;

let FAN_5 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) l a b c d e.
     TRIANGULAR G /\ (!l. LENGTH l = 3 ==> ~SHORT_CIRCUIT G l) /\
     ~(b = d) /\ ~(c = e) /\ ADJ G a c /\ ADJ G a d /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d e /\ ADJ G e a /\
     MEM a l /\ MEM b l /\ MEM c l /\ MEM d l /\ MEM e l /\
     ON_CIRCUIT l (a,b) /\ ON_CIRCUIT l (b,c) /\ ON_CIRCUIT l (c,d) /\
     ON_CIRCUIT l (d,e) /\ ON_CIRCUIT l (e,a)
     ==> (INSIDE G l (a,b) = {} \/ INSIDE G l (b,a) = {}) /\
         (INSIDE G l (b,c) = {} \/ INSIDE G l (c,b) = {}) /\
         (INSIDE G l (c,d) = {} \/ INSIDE G l (d,c) = {}) /\
         (INSIDE G l (d,e) = {} \/ INSIDE G l (e,d) = {}) /\
         (INSIDE G l (e,a) = {} \/ INSIDE G l (a,e) = {})`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ADJ G (c:A) a /\ ADJ G d a /\ ADJ G b a /\ ADJ G c b /\
                ADJ G d c /\ ADJ G e d /\ ADJ G a e`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[CHORD_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `ON_CIRCUIT l (b:A,a) /\ ON_CIRCUIT l (c,b) /\
                ON_CIRCUIT l (d,c) /\ ON_CIRCUIT l (e,d) /\
                ON_CIRCUIT l (a,e)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ON_CIRCUIT_SYM]; ALL_TAC] THEN
  MP_TAC(ISPECL [gG; `a:A`; `b:A`; `c:A`] SHORT_3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `TRI G (a:A) c d` ASSUME_TAC THENL
     [MATCH_MP_TAC TRI_TWO THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `TRI G (a:A) d e` ASSUME_TAC THENL
     [MATCH_MP_TAC TRI_TWO THEN EXISTS_TAC `c:A` THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [gG; `l:A list`; `a:A`; `b:A`; `c:A`; `d:A`; `e:A`]
        FAN_5_ONE) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    SUBGOAL_THEN `TRI G (c:A) a d` ASSUME_TAC THENL
     [MATCH_MP_TAC TRI_TWO THEN EXISTS_TAC `b:A` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `TRI G (d:A) a e` ASSUME_TAC THENL
     [MATCH_MP_TAC TRI_TWO THEN EXISTS_TAC `c:A` THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[TRI_CYCLE];
      MP_TAC(ISPECL [gG; `l:A list`; `a:A`; `e:A`; `d:A`; `c:A`; `b:A`]
        FAN_5_ONE) THEN ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_MESON_TAC[TRI_CYCLE]; SIMP_TAC[]]]]);;

(* ------------------------------------------------------------------------- *)
(* So there are no short circuits.                                           *)
(* ------------------------------------------------------------------------- *)

let list_circuit_conv = REWRITE_CONV[CIRCUIT; PAIRWISE; ALL; ON_CIRCUIT;
    LENGTH; SUCC; PAIR_EQ] THENC
  NUM_REDUCE_CONV THENC
  ONCE_DEPTH_CONV exists_cases_conv THENC
  ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC
  NUM_REDUCE_CONV THENC DEPTH_CONV el_conv THENC REWRITE_CONV[];;

let CIRC_3,CIRC_4,CIRC_5 =
  let f l = list_circuit_conv (subst [l,`l:A list`]
              `CIRCUIT (G:(A->bool)#(A->A->bool)#(A->A->A)) l`) in
  f `[a:A;b;c]`,f `[a:A;b;c;d]`,f `[a:A;b;c;d;e]`;;

let ON_3,ON_4,ON_5 =
  let f l = list_circuit_conv (subst [l,`l:A list`]
              `ON_CIRCUIT (l:A list) (x,y)`) in
  f `[a:A;b;c]`,f `[a:A;b;c;d]`,f `[a:A;b;c;d;e]`;;

let SHORT_PARTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b l.
     SHORT_CIRCUIT G (CONS a (CONS b l))
     ==> CIRCUIT G (CONS a (CONS b l)) /\
         ~(INSIDE G (CONS a (CONS b l)) (a,b) = {}) /\
         ~(INSIDE G (CONS a (CONS b l)) (b,a) = {})`,
  REWRITE_TAC[SHORT_CIRCUIT] THEN CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN
  MESON_TAC[]);;

(* l is a list of variables, without chords by the assumptions               *)

let chordless_tac =
  MATCH_MP_TAC(ISPEC gG CHORDLESS_NOT_SHORT) THEN
  FIRST_ASSUM(fun th -> EXISTS_TAC(rand(concl(check (mentions
    `SHORT_CIRCUIT:(A->bool)#(A->A->bool)#(A->A->A)->A list->bool`) th)))) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM; IMP_CONJ] THEN
  REPLICATE_TAC 2
    (DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  ASM_REWRITE_TAC[ON_3; ON_4; ON_5];;

let short_start =
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `l:A list` THEN
  CONV_TAC(LAND_CONV(RAND_CONV(TOP_DEPTH_CONV num_CONV))) THEN
  REWRITE_TAC[LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM SUBST_ALL_TAC) THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o CONJUNCT1 o CONJUNCT2 o MATCH_MP MINIMAL_FACTS)
  THEN
  SUBGOAL_THEN `!x:A. ~ADJ G x x` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC];;

let NOT_SHORT_3 = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G ==> !l. LENGTH l = 3 ==> ~SHORT_CIRCUIT G l`,
  short_start THEN chordless_tac);;

(* the vertices of the short circuit in the assumptions                      *)

let WITH_CIRCUIT ttac (asl,w) =
  let is_short tm = is_comb tm && fst(strip_comb tm) =
    `SHORT_CIRCUIT:(A->bool)#(A->A->bool)#(A->A->A)->A list->bool` in
  let tm = find is_short (map (concl o snd) asl) in
  ttac (dest_list(rand tm)) (asl,w);;

let circuit_facts_tac =
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SHORT_PARTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[CIRC_3; CIRC_4; CIRC_5] o
    check (mentions
      `CIRCUIT:(A->bool)#(A->A->bool)#(A->A->A)->A list->bool`));;

let ne (x,y) = mk_conj(mk_neg(mk_eq(x,y)),mk_neg(mk_eq(y,x)));;
let na (x,y) = subst [x,`x:A`; y,`y:A`] `~ADJ G (x:A) y /\ ~ADJ G y x`;;

let ne_tac = REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE FIRST_ASSUM(ACCEPT_TAC o GSYM));;

let na_tac = REPEAT CONJ_TAC THEN
  (FIRST_ASSUM ACCEPT_TAC ORELSE
   (MATCH_MP_TAC CHORD_NOT THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

let NOT_SHORT_4 = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G ==> !l. LENGTH l = 4 ==> ~SHORT_CIRCUIT G l`,
  short_start THEN circuit_facts_tac THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NOT_SHORT_3) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MIN_TRIANGULAR) THEN
  WITH_CIRCUIT(fun vs ->
    let l = mk_list(vs,`:A`) in
    let rot i = map (fun j -> el ((i + j) mod 4) vs) (0--3) in
    let two i = el i vs,el ((i + 2) mod 4) vs in
    MP_TAC(ISPECL ([gG; l] @ rot 0) FAN_4) THEN
    MP_TAC(ISPECL ([gG; l] @ rot 1) FAN_4) THEN
    SUBGOAL_THEN(list_mk_conj(map (ne o two) (0--1))) STRIP_ASSUME_TAC THENL
     [ne_tac; ALL_TAC] THEN
    ASM_REWRITE_TAC[MEM; ON_4] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN(list_mk_conj(map (na o two) (0--1))) STRIP_ASSUME_TAC THENL
     [na_tac; ALL_TAC]) THEN
  chordless_tac);;

(* one chord gives two of them, at the same vertex                           *)

let FAN_5_CHORD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) l a b c d e.
     TRIANGULAR G /\ (!l. LENGTH l = 3 ==> ~SHORT_CIRCUIT G l) /\
     (!l. LENGTH l = 4 ==> ~SHORT_CIRCUIT G l) /\
     ~(a = d) /\ ~(b = d) /\ ~(b = e) /\ ~(c = a) /\ ~(c = e) /\
     ADJ G a c /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d e /\ ADJ G e a /\
     MEM a l /\ MEM b l /\ MEM c l /\ MEM d l /\ MEM e l /\
     ON_CIRCUIT l (a,b) /\ ON_CIRCUIT l (b,c) /\ ON_CIRCUIT l (c,d) /\
     ON_CIRCUIT l (d,e) /\ ON_CIRCUIT l (e,a)
     ==> (INSIDE G l (a,b) = {} \/ INSIDE G l (b,a) = {}) /\
         (INSIDE G l (b,c) = {} \/ INSIDE G l (c,b) = {}) /\
         (INSIDE G l (c,d) = {} \/ INSIDE G l (d,c) = {}) /\
         (INSIDE G l (d,e) = {} \/ INSIDE G l (e,d) = {}) /\
         (INSIDE G l (e,a) = {} \/ INSIDE G l (a,e) = {})`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [gG; `a:A`; `c:A`; `d:A`; `e:A`] SHORT_4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[LENGTH] THEN ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [gG; `l:A list`; `a:A`; `b:A`; `c:A`; `d:A`; `e:A`]
      FAN_5) THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `ADJ G (c:A) a` ASSUME_TAC THENL
     [ASM_MESON_TAC[CHORD_SYM]; ALL_TAC] THEN
    MP_TAC(ISPECL [gG; `l:A list`; `c:A`; `d:A`; `e:A`; `a:A`; `b:A`]
      FAN_5) THEN
    SUBGOAL_THEN `~(d:A = a) /\ ~(e:A = b)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let NOT_SHORT_5 = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G ==> !l. LENGTH l = 5 ==> ~SHORT_CIRCUIT G l`,
  short_start THEN circuit_facts_tac THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NOT_SHORT_3) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NOT_SHORT_4) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MIN_TRIANGULAR) THEN
  WITH_CIRCUIT(fun vs ->
    let l = mk_list(vs,`:A`) in
    let rot i = map (fun j -> el ((i + j) mod 5) vs) (0--4) in
    let two i = el i vs,el ((i + 2) mod 5) vs in
    MAP_EVERY (fun i -> MP_TAC(ISPECL ([gG; l] @ rot i) FAN_5_CHORD))
      (0--4) THEN
    SUBGOAL_THEN(list_mk_conj(map (ne o two) (0--4))) STRIP_ASSUME_TAC THENL
     [ne_tac; ALL_TAC] THEN
    ASM_REWRITE_TAC[MEM; ON_5] THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN(list_mk_conj(map (na o two) (0--4))) STRIP_ASSUME_TAC THENL
     [na_tac; ALL_TAC]) THEN
  chordless_tac);;

(* ------------------------------------------------------------------------- *)
(* (2.1): every minimal counterexample is an internally 6-connected          *)
(* triangulation (with at least 5 vertices).                                 *)
(* ------------------------------------------------------------------------- *)

let RSST_2_1 = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     MINIMAL_COUNTEREXAMPLE G
     ==> INTERNALLY_6_CONNECTED G /\ 5 <= CARD (VERT G)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[INTERNALLY_6_CONNECTED] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[MIN_TRIANGULATION]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_TAC `l:A list`) THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SHORT_CIRCUIT]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [CIRCUIT]) (MP_TAC o CONJUNCT1)) THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `LENGTH (l:A list) = 3 \/ LENGTH l = 4 \/ LENGTH l = 5`
    MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[NOT_SHORT_3; NOT_SHORT_4; NOT_SHORT_5];
    ASM_MESON_TAC[MIN_NONEMPTY]]);;

type_invention_error := false;;
