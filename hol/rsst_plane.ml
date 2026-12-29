(* ========================================================================= *)
(* RSST: the planarity that the proof needs.  A graph with a rotation is     *)
(* plane if and only if every set of edges that meets every region in an     *)
(* even number of darts is a cut (PLANE_EVEN).  This is from Euler's formula *)
(* by counting sets: there are 2 EXP (V - C) cuts and 2 EXP (E - F + C - I)  *)
(* even sets, and every cut is even.  From it (2.4).                         *)
(* ========================================================================= *)

needs "rsst_graph.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Symmetric difference, and maps on sets that respect it.                   *)
(* ------------------------------------------------------------------------- *)

let SDIFF = new_definition
 `SDIFF (s:B->bool) t = {x | ~(x IN s <=> x IN t)}`;;

let IN_SDIFF = prove
 (`!s t x:B. x IN SDIFF s t <=> ~(x IN s <=> x IN t)`,
  REWRITE_TAC[SDIFF; IN_ELIM_THM]);;

let SDIFF_CANCEL = prove
 (`!s t:B->bool. SDIFF s (SDIFF s t) = t`,
  REWRITE_TAC[EXTENSION; IN_SDIFF] THEN REPEAT GEN_TAC THEN CONV_TAC TAUT);;

let SDIFF_SELF = prove
 (`!s:B->bool. SDIFF s s = {}`,
  REWRITE_TAC[EXTENSION; IN_SDIFF; NOT_IN_EMPTY]);;

let SDIFF_EMPTY = prove
 (`!s:B->bool. SDIFF s {} = s /\ SDIFF {} s = s`,
  REWRITE_TAC[EXTENSION; IN_SDIFF; NOT_IN_EMPTY]);;

let SDIFF_ASSOC = prove
 (`!s t u:B->bool. SDIFF (SDIFF s t) u = SDIFF s (SDIFF t u)`,
  REWRITE_TAC[EXTENSION; IN_SDIFF] THEN REPEAT GEN_TAC THEN CONV_TAC TAUT);;

let SDIFF_SUBSET = prove
 (`!s t u:B->bool. s SUBSET u /\ t SUBSET u ==> SDIFF s t SUBSET u`,
  REWRITE_TAC[SUBSET; IN_SDIFF] THEN MESON_TAC[]);;

let ADDITIVE = new_definition
 `ADDITIVE (f:(B->bool)->(C->bool)) s <=>
    !a b. a SUBSET s /\ b SUBSET s ==> f (SDIFF a b) = SDIFF (f a) (f b)`;;

let CARD_FIBRES = prove
 (`!(f:B->C) s n. FINITE s /\
     (!y. y IN IMAGE f s ==> CARD {x | x IN s /\ f x = y} = n)
     ==> CARD s = CARD (IMAGE f s) * n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->C`; `\x:B. 1`; `s:B->bool`; `IMAGE (f:B->C) s`]
    NSUM_GROUP) THEN
  ASM_REWRITE_TAC[SUBSET_REFL] THEN ASM_SIMP_TAC[GSYM CARD_EQ_NSUM] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `nsum (IMAGE (f:B->C) s) (\y. n)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[GSYM CARD_EQ_NSUM; FINITE_RESTRICT];
    ASM_SIMP_TAC[NSUM_CONST; FINITE_IMAGE]]);;

(* the fibres of an additive map have the size of its kernel                 *)

let KERNEL_IMAGE = prove
 (`!(f:(B->bool)->(C->bool)) s. FINITE s /\ ADDITIVE f s
     ==> CARD {a | a SUBSET s /\ f a = {}} *
         CARD (IMAGE f {a | a SUBSET s}) = 2 EXP CARD s`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[GSYM CARD_POWERSET] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_FIBRES THEN
  ASM_SIMP_TAC[FINITE_POWERSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC CARD_IMAGE_INJ_EQ THEN EXISTS_TAC `SDIFF (a:B->bool)` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  FIRST_X_ASSUM(ASSUME_TAC o GEN_REWRITE_RULE I [ADDITIVE]) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{b:B->bool | b SUBSET s}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET] THEN SET_TAC[];
    X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:B->bool`; `b:B->bool`]) THEN
    ASM_REWRITE_TAC[SDIFF_EMPTY] THEN ASM_MESON_TAC[SDIFF_SUBSET];
    X_GEN_TAC `b:B->bool` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:B->bool`; `b:B->bool`]) THEN
    ASM_REWRITE_TAC[SDIFF_SELF] THEN DISCH_TAC THEN
    REWRITE_TAC[EXISTS_UNIQUE] THEN EXISTS_TAC `SDIFF (a:B->bool) b` THEN
    ASM_REWRITE_TAC[SDIFF_CANCEL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SDIFF_SUBSET THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `c:B->bool` THEN
      DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
      REWRITE_TAC[SDIFF_CANCEL]]]);;

(* ------------------------------------------------------------------------- *)
(* Connected graphs.                                                         *)
(* ------------------------------------------------------------------------- *)

let CONNECTED_RTC = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     FINITE (VERT G) /\ CONNECTED G /\ u IN VERT G /\ v IN VERT G
     ==> RTC (ADJ G) u v`,
  REWRITE_TAC[CONNECTED] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPONENTS; SIMPLE_IMAGE; FINITE_IMAGE]; ALL_TAC] THEN
  MP_TAC(HAS_SIZE_CONV
    `COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)) HAS_SIZE 1`) THEN
  ASM_REWRITE_TAC[HAS_SIZE] THEN
  DISCH_THEN(X_CHOOSE_TAC `c:A->bool`) THEN
  SUBGOAL_THEN `!w:A. w IN VERT G ==> {v | RTC (ADJ G) w v} = c`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `{v:A | RTC (ADJ G) w v} IN COMPONENTS G` MP_TAC THENL
     [REWRITE_TAC[COMPONENTS; IN_ELIM_THM] THEN EXISTS_TAC `w:A` THEN
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[IN_SING]]; ALL_TAC] THEN
  SUBGOAL_THEN `v:A IN {v | RTC (ADJ G) u v}` MP_TAC THENL
   [SUBGOAL_THEN `{v:A | RTC (ADJ G) u v} = {w | RTC (ADJ G) v w}`
    SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM; RTC_REFL];
    REWRITE_TAC[IN_ELIM_THM]]);;

let ROTATION_FINITE_VERT = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). ROTATION G ==> FINITE (VERT G)`,
  SIMP_TAC[ROTATION]);;

(* ------------------------------------------------------------------------- *)
(* Edges as sets of two vertices.                                            *)
(* ------------------------------------------------------------------------- *)

let EDGE = new_definition `EDGE (d:A#A) = {FST d,SND d}`;;

let EDGE_PAIR = prove
 (`!u v:A. EDGE (u,v) = {u,v}`,REWRITE_TAC[EDGE]);;

let EDGE_EQ = prove
 (`!u v x y:A. EDGE (u,v) = EDGE (x,y) <=>
               u = x /\ v = y \/ u = y /\ v = x`,
  REWRITE_TAC[EDGE_PAIR] THEN SET_TAC[]);;

let EDGES = new_definition
 `EDGES (G:(A->bool)#(A->A->bool)#(A->A->A)) = IMAGE EDGE (DARTS G)`;;

let DARTS_EDGES = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     ROTATION G ==> CARD (DARTS G) = 2 * CARD (EDGES G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDGES] THEN
  ONCE_REWRITE_TAC[MULT_SYM] THEN MATCH_MP_TAC CARD_FIBRES THEN
  ASM_SIMP_TAC[ROTATION_FINITE_DARTS; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DARTS] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `{x | x IN DARTS G /\ EDGE x = EDGE (u:A,v)} =
                {(u,v),(v,u)}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; IN_DARTS; EDGE_EQ;
                IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
    ASM_MESON_TAC[ROTATION_ADJ];
    SUBGOAL_THEN `~(u:A = v)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
                 NOT_IN_EMPTY; PAIR_EQ] THEN CONV_TAC NUM_REDUCE_CONV]);;

let EDGE_IN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     ROTATION G ==> (EDGE (u,v) IN EDGES G <=> ADJ G u v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDGES; IN_IMAGE; EXISTS_PAIR_THM;
    IN_DARTS; EDGE_EQ] THEN ASM_MESON_TAC[ROTATION_ADJ]);;

(* ------------------------------------------------------------------------- *)
(* The edges between p and its complement; the regions that a set of edges   *)
(* meets in an odd number of darts.                                          *)
(* ------------------------------------------------------------------------- *)

let CUT = new_definition
 `CUT (G:(A->bool)#(A->A->bool)#(A->A->A)) p =
    {e | ?u v. ADJ G u v /\ e = EDGE (u,v) /\ ~(u IN p <=> v IN p)}`;;

let BDRY = new_definition
 `BDRY (G:(A->bool)#(A->A->bool)#(A->A->A)) s =
    {r | r IN REGIONS G /\ ODD (CARD {d | d IN r /\ EDGE d IN s})}`;;

let IN_CUT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) p u v.
     ROTATION G ==> (EDGE (u,v) IN CUT G p <=>
                     ADJ G u v /\ ~(u IN p <=> v IN p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CUT; IN_ELIM_THM; EDGE_EQ] THEN
  ASM_MESON_TAC[ROTATION_ADJ]);;

let CUT_SUBSET = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) p. CUT G p SUBSET EDGES G`,
  REWRITE_TAC[CUT; EDGES; SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM;
              IN_DARTS] THEN MESON_TAC[]);;

let CUT_ADDITIVE = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     ROTATION G ==> ADDITIVE (CUT G) (VERT G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ADDITIVE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION] THEN X_GEN_TAC `e:A->bool` THEN
  ASM_CASES_TAC `e IN EDGES (G:(A->bool)#(A->A->bool)#(A->A->A))` THENL
   [FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[EDGES; IN_IMAGE; EXISTS_PAIR_THM]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[IN_SDIFF] THEN
    ASM_SIMP_TAC[IN_CUT; IN_SDIFF] THEN
    CONV_TAC TAUT;
    ASM_MESON_TAC[CUT_SUBSET; SUBSET; IN_SDIFF]]);;

(* parity of a symmetric difference *)

let ODD_CARD_SDIFF = prove
 (`!s P Q. FINITE (s:B->bool)
     ==> (ODD (CARD {d | d IN s /\ ~(P d <=> Q d)}) <=>
          ~(ODD (CARD {d | d IN s /\ P d}) <=>
            ODD (CARD {d | d IN s /\ Q d})))`,
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES] THEN
  CONJ_TAC THENL [CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!R. {d | d IN (x:B) INSERT s /\ R d} =
     if R x then x INSERT {d | d IN s /\ R d} else {d | d IN s /\ R d}`
   (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY ASM_CASES_TAC [`(P:B->bool) x`; `(Q:B->bool) x`] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_RESTRICT; IN_ELIM_THM; ODD] THEN
  CONV_TAC TAUT);;

let REGION_FINITE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) r.
     ROTATION G /\ r IN REGIONS G ==> FINITE r /\ r SUBSET DARTS G`,
  REWRITE_TAC[REGIONS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[REGION_SUBSET; FINITE_SUBSET; ROTATION_FINITE_DARTS]);;

let BDRY_ADDITIVE = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     ROTATION G ==> ADDITIVE (BDRY G) (EDGES G)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ADDITIVE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_SDIFF; BDRY; IN_ELIM_THM] THEN
  X_GEN_TAC `r:A#A->bool` THEN
  ASM_CASES_TAC `r IN REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC ODD_CARD_SDIFF THEN
  ASM_MESON_TAC[REGION_FINITE]);;

(* an edge meets just the regions of its two darts *)

let REGION_IN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) r d.
     ROTATION G /\ r IN REGIONS G /\ d IN DARTS G
     ==> (d IN r <=> r = REGION G d)`,
  REWRITE_TAC[REGIONS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REGION_EQ; REGION_REFL]);;

let BDRY_EDGE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     ROTATION G /\ ADJ G u v
     ==> BDRY G {EDGE (u,v)} = SDIFF {REGION G (u,v)} {REGION G (v,u)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ADJ G (v:A) u /\ ~(u = v)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_SDIFF; IN_SING; BDRY; IN_ELIM_THM] THEN
  X_GEN_TAC `r:A#A->bool` THEN REWRITE_TAC[GSYM EXTENSION] THEN
  ASM_CASES_TAC `r IN REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A))` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!d. d IN DARTS G ==> ~(r = REGION G (d:A#A))`
     (fun th -> ASM_SIMP_TAC[th; IN_DARTS]) THEN
    POP_ASSUM MP_TAC THEN REWRITE_TAC[REGIONS; IN_ELIM_THM] THEN
    MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `r:A#A->bool`]
    REGION_IN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th ->
    MP_TAC(SPEC `(u:A,v:A)` th) THEN MP_TAC(SPEC `(v:A,u:A)` th)) THEN
  ASM_REWRITE_TAC[IN_DARTS] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `{d | d IN r /\ EDGE d = EDGE (u:A,v)} =
    (if (u,v) IN r then {(u,v)} else {}) UNION
    (if (v,u) IN r then {(v,u)} else {})` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM; EDGE_EQ;
                IN_UNION] THEN
    REPEAT GEN_TAC THEN REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[IN_SING; NOT_IN_EMPTY; PAIR_EQ] THEN ASM_MESON_TAC[];
    REPEAT COND_CASES_TAC THEN
    REWRITE_TAC[UNION_EMPTY; SET_RULE `{a} UNION {b:B} = {a,b}`] THEN
    ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
                 NOT_IN_EMPTY; PAIR_EQ] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

(* ------------------------------------------------------------------------- *)
(* The two regions of an edge are linked by a boundary, so by connectedness  *)
(* any two regions are.                                                      *)
(* ------------------------------------------------------------------------- *)

let BOUNDARIES = new_definition
 `BOUNDARIES (G:(A->bool)#(A->A->bool)#(A->A->A)) =
    IMAGE (BDRY G) {s | s SUBSET EDGES G}`;;

let BOUNDARIES_SDIFF = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     ROTATION G /\ a IN BOUNDARIES G /\ b IN BOUNDARIES G
     ==> SDIFF a b IN BOUNDARIES G`,
  REWRITE_TAC[BOUNDARIES; IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `SDIFF (x:(A->bool)->bool) x'` THEN
  ASM_SIMP_TAC[SDIFF_SUBSET] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP BDRY_ADDITIVE) THEN
  REWRITE_TAC[ADDITIVE] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]));;

let LINK = new_definition
 `LINK (G:(A->bool)#(A->A->bool)#(A->A->A)) d e <=>
    SDIFF {REGION G d} {REGION G e} IN BOUNDARIES G`;;

let LINK_TRANS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) d e f.
     ROTATION G /\ LINK G d e /\ LINK G e f ==> LINK G d f`,
  REWRITE_TAC[LINK] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
    `SDIFF {REGION G d} {REGION G (e:A#A)}`;
    `SDIFF {REGION G e} {REGION G (f:A#A)}`] BOUNDARIES_SDIFF) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[SDIFF_ASSOC; SDIFF_CANCEL]);;

let LINK_FLIP = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     ROTATION G /\ ADJ G u v ==> LINK G (u,v) (v,u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LINK; BOUNDARIES; IN_IMAGE] THEN
  EXISTS_TAC `{EDGE (u:A,v:A)}` THEN ASM_SIMP_TAC[BDRY_EDGE] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; SING_SUBSET; EDGE_IN]);;

let LINK_NEXT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     ROTATION G /\ ADJ G v u ==> LINK G (v,u) (v,NEXT G v u)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `v:A`; `u:A`]
    LINK_FLIP) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[LINK] THEN
  SUBGOAL_THEN `REGION G (v:A,NEXT G v u) = REGION G (u,v)`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC REGION_EQ THEN ASM_REWRITE_TAC[IN_DARTS] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[REGION; IN_ELIM_THM; IN_UNIV] THEN EXISTS_TAC `SUC 0` THEN
  REWRITE_TAC[FPOW; FACE]);;

let LINK_REFL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) d. ROTATION G ==> LINK G d d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LINK; SDIFF_SELF; BOUNDARIES; IN_IMAGE]
  THEN EXISTS_TAC `{}:(A->bool)->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; EMPTY_SUBSET; BDRY; NOT_IN_EMPTY; EMPTY_GSPEC;
              CARD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SET_TAC[]);;

let LINK_VERTEX = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) v u w.
     ROTATION G /\ ADJ G v u /\ ADJ G v w ==> LINK G (v,u) (v,w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. FPOW (NEXT G (v:A)) k u = w` (CHOOSE_THEN
    (SUBST1_TAC o SYM)) THENL
   [UNDISCH_TAC `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
    REWRITE_TAC[ROTATION] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. ADJ G (v:A) (FPOW (NEXT G v) k u) /\
                    LINK G (v,u) (v,FPOW (NEXT G v) k u)`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN ASM_SIMP_TAC[FPOW; LINK_REFL] THEN
  ASM_MESON_TAC[LINK_NEXT; LINK_TRANS; ROTATION_ADJ]);;

(* ------------------------------------------------------------------------- *)
(* A cut is even: going around a region one enters p as often as one leaves. *)
(* ------------------------------------------------------------------------- *)

let REGION_FACE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) r d.
     ROTATION G /\ r IN REGIONS G /\ d IN r ==> FACE G d IN r`,
  REWRITE_TAC[REGIONS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_binary "IN" o concl)) THEN
  ASM_REWRITE_TAC[REGION; IN_ELIM_THM; IN_UNIV] THEN
  MESON_TAC[FPOW]);;

let REGION_COUNT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) r p.
     ROTATION G /\ r IN REGIONS G
     ==> CARD {d | d IN r /\ SND d IN p} = CARD {d | d IN r /\ FST d IN p}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `r:A#A->bool`]
    REGION_FINITE) THEN
  ASM_REWRITE_TAC[SUBSET] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!d e. d IN r /\ e IN r /\ FACE G d = FACE G e ==> d:A#A = e`
  ASSUME_TAC THENL [ASM_MESON_TAC[FACE_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:A#A. d IN r ==> FACE G d IN r` ASSUME_TAC THENL
   [ASM_MESON_TAC[REGION_FACE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`r:A#A->bool`;
    `FACE (G:(A->bool)#(A->A->bool)#(A->A->A))`]
    SURJECTIVE_IFF_INJECTIVE) THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  DISCH_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ_EQ THEN
  EXISTS_TAC `FACE (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  ASM_SIMP_TAC[FINITE_RESTRICT; IN_ELIM_THM] THEN
  SUBGOAL_THEN `!d:A#A. FST(FACE G d) = SND d` ASSUME_TAC THENL
   [REWRITE_TAC[FACE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let CUT_EVEN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) p.
     ROTATION G ==> BDRY G (CUT G p) = {}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; BDRY; IN_ELIM_THM] THEN
  X_GEN_TAC `r:A#A->bool` THEN REWRITE_TAC[DE_MORGAN_THM] THEN
  REWRITE_TAC[TAUT `~a \/ ~b <=> a ==> ~b`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `r:A#A->bool`]
    REGION_FINITE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `{d | d IN r /\ EDGE d IN CUT G p} =
    {d:A#A | d IN r /\ ~(SND d IN p <=> FST d IN p)}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[IN_CUT] THEN ASM_MESON_TAC[SUBSET; IN_DARTS];
    MP_TAC(ISPECL [`r:A#A->bool`; `\d:A#A. SND d IN p`;
      `\d:A#A. FST d IN p`] ODD_CARD_SDIFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `r:A#A->bool`;
      `p:A->bool`] REGION_COUNT) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Finiteness.                                                               *)
(* ------------------------------------------------------------------------- *)

let FINITE_EDGES = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). ROTATION G ==> FINITE (EDGES G)`,
  SIMP_TAC[EDGES; FINITE_IMAGE; ROTATION_FINITE_DARTS]);;

let FINITE_REGIONS = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). ROTATION G ==> FINITE (REGIONS G)`,
  SIMP_TAC[REGIONS; SIMPLE_IMAGE; FINITE_IMAGE; ROTATION_FINITE_DARTS]);;

(* ------------------------------------------------------------------------- *)
(* The sets that are even in every class of f.                               *)
(* ------------------------------------------------------------------------- *)

let PARITY = new_definition
 `PARITY (f:B->C) s a = {c | c IN IMAGE f s /\
                             ODD (CARD {x | x IN a /\ f x = c})}`;;

let PARITY_ADDITIVE = prove
 (`!(f:B->C) s. FINITE s ==> ADDITIVE (PARITY f s) s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ADDITIVE] THEN
  MAP_EVERY X_GEN_TAC [`a:B->bool`; `b:B->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_SDIFF; PARITY; IN_ELIM_THM] THEN
  X_GEN_TAC `c:C` THEN ASM_CASES_TAC `c IN IMAGE (f:B->C) s` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`{x:B | x IN s /\ (f:B->C) x = c}`; `\x:B. x IN a`;
    `\x:B. x IN b`] ODD_CARD_SDIFF) THEN
  ASM_SIMP_TAC[FINITE_RESTRICT] THEN MATCH_MP_TAC(TAUT
    `(p' <=> p) /\ (q' <=> q) /\ (r' <=> r)
     ==> (p <=> ~(q <=> r)) ==> (p' <=> ~(q' <=> r'))`) THEN
  REPEAT CONJ_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[]);;

let PARITY_SING = prove
 (`!(f:B->C) s x. x IN s ==> PARITY f s {x} = {f x}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; PARITY; IN_ELIM_THM; IN_SING]
  THEN X_GEN_TAC `c:C` THEN ASM_CASES_TAC `c = (f:B->C) x` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{x' | x' = x /\ (f:B->C) x' = f x} = {x}` SUBST1_TAC THENL
     [SET_TAC[]; SIMP_TAC[CARD_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY]] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM SET_TAC[];
    SUBGOAL_THEN `{x' | x' = x /\ (f:B->C) x' = c} = {}` SUBST1_TAC THENL
     [ASM SET_TAC[]; ASM_REWRITE_TAC[CARD_CLAUSES]] THEN
    CONV_TAC NUM_REDUCE_CONV]);;

let PARITY_EMPTY = prove
 (`!(f:B->C) s. PARITY f s {} = {}`,
  REWRITE_TAC[PARITY; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SET_TAC[]);;

let INSERT_SDIFF = prove
 (`!x (s:B->bool). ~(x IN s) ==> x INSERT s = SDIFF {x} s`,
  REWRITE_TAC[EXTENSION; IN_SDIFF; IN_INSERT; NOT_IN_EMPTY] THEN
  MESON_TAC[]);;

let PARITY_ONTO = prove
 (`!(f:B->C) s. FINITE s
     ==> IMAGE (PARITY f s) {a | a SUBSET s} = {t | t SUBSET IMAGE f s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; PARITY] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!t. FINITE t ==> t SUBSET IMAGE (f:B->C) s
                 ==> ?a. a SUBSET s /\ PARITY f s a = t` MP_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN REPEAT STRIP_TAC THENL
     [EXISTS_TAC `{}:B->bool` THEN REWRITE_TAC[PARITY_EMPTY; EMPTY_SUBSET];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [INSERT_SUBSET]) THEN
    REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `y:B` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:B->bool`
      STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `SDIFF {y:B} a` THEN
    MP_TAC(ISPECL [`f:B->C`; `s:B->bool`] PARITY_ADDITIVE) THEN
    ASM_REWRITE_TAC[ADDITIVE] THEN DISCH_THEN(MP_TAC o SPECL
      [`{y:B}`; `a:B->bool`]) THEN
    ASM_SIMP_TAC[SING_SUBSET; SDIFF_SUBSET; PARITY_SING] THEN
    DISCH_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC INSERT_SDIFF THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
    REWRITE_TAC[GSYM IN_IMAGE; GSYM SUBSET] THEN
    ASM_MESON_TAC[FINITE_SUBSET; FINITE_IMAGE]]);;

(* a family of sets closed under SDIFF that has {x,y} for x and y in the     *)
(* same class, has all the sets that are even in every class                 *)

let PARITY_KERNEL = prove
 (`!(S0:(B->bool)->bool) s (f:B->C).
     FINITE s /\ (!a. a IN S0 ==> a SUBSET s /\ PARITY f s a = {}) /\
     {} IN S0 /\ (!a b. a IN S0 /\ b IN S0 ==> SDIFF a b IN S0) /\
     (!x y. x IN s /\ y IN s /\ f x = f y ==> SDIFF {x} {y} IN S0)
     ==> CARD S0 * 2 EXP CARD (IMAGE f s) = 2 EXP CARD s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `S0 = {a | a SUBSET s /\ PARITY (f:B->C) s a = {}}`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[GSYM SUBSET];
      ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REWRITE_TAC[GSYM SUBSET] THEN
    SUBGOAL_THEN `!n a. CARD a = n /\ a SUBSET s /\ PARITY (f:B->C) s a = {}
                        ==> a IN S0` (fun th -> MESON_TAC[th]) THEN
    MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    X_GEN_TAC `a:B->bool` THEN STRIP_TAC THEN
    ASM_CASES_TAC `a:B->bool = {}` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `FINITE (a:B->bool)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `x:B`) THEN
    SUBGOAL_THEN `?y. y IN a /\ ~(y = x) /\ (f:B->C) y = f x`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[TAUT `a /\ ~b /\ c <=> ~(a /\ c ==> b)`] THEN
      REWRITE_TAC[GSYM NOT_FORALL_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(f:B->C) x IN PARITY f s a` MP_TAC THENL
       [REWRITE_TAC[PARITY; IN_ELIM_THM] THEN
        SUBGOAL_THEN `{y | y IN a /\ (f:B->C) y = f x} = {x}` SUBST1_TAC THENL
         [ASM SET_TAC[];
          SIMP_TAC[CARD_CLAUSES; FINITE_EMPTY; NOT_IN_EMPTY]] THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM SET_TAC[];
        ASM_REWRITE_TAC[NOT_IN_EMPTY]]; ALL_TAC] THEN
    SUBGOAL_THEN `(x:B) IN s /\ y IN s` STRIP_ASSUME_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `p = SDIFF {x:B} {y}` THEN
    SUBGOAL_THEN `(p:B->bool) IN S0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `SDIFF p (a:B->bool) IN S0` ASSUME_TAC THENL
     [SUBGOAL_THEN `SDIFF p a = a DELETE (x:B) DELETE y` ASSUME_TAC THENL
       [EXPAND_TAC "p" THEN
        REWRITE_TAC[EXTENSION; IN_SDIFF; IN_DELETE; IN_SING] THEN
        ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `CARD (SDIFF p (a:B->bool))` o
        check (fun th -> can (find_term ((=) `(<):num->num->bool`))
                           (concl th))) THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
      CONJ_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "n" THEN
        MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[] THEN
        CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
        MP_TAC(ISPECL [`f:B->C`; `s:B->bool`] PARITY_ADDITIVE) THEN
        ASM_REWRITE_TAC[ADDITIVE] THEN DISCH_THEN(MP_TAC o SPECL
          [`p:B->bool`; `a:B->bool`]) THEN
        ASM_SIMP_TAC[SDIFF_SELF]];
      ASM_MESON_TAC[SDIFF_CANCEL]];
    MP_TAC(ISPECL [`PARITY (f:B->C) s`; `s:B->bool`] KERNEL_IMAGE) THEN
    ASM_SIMP_TAC[PARITY_ADDITIVE; PARITY_ONTO; CARD_POWERSET;
                 FINITE_IMAGE]]);;

(* ------------------------------------------------------------------------- *)
(* The components: the sets without a cut are the unions of components.      *)
(* ------------------------------------------------------------------------- *)

let COMP = new_definition
 `COMP (G:(A->bool)#(A->A->bool)#(A->A->A)) u = {v | RTC (ADJ G) u v}`;;

let COMP_REFL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u. u IN COMP G u`,
  REWRITE_TAC[COMP; IN_ELIM_THM; RTC_REFL]);;

let RTC_SYM_ADJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)).
     ROTATION G ==> !u v. RTC (ADJ G) u v ==> RTC (ADJ G) v u`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RTC_INDUCT THEN
  REWRITE_TAC[RTC_REFL] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ; RTC_INC]; MESON_TAC[RTC_TRANS]]);;

let COMP_EQ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     ROTATION G ==> (COMP G u = COMP G v <=> RTC (ADJ G) u v)`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `v:A`] COMP_REFL) THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[COMP; IN_ELIM_THM];
    DISCH_TAC THEN REWRITE_TAC[EXTENSION; COMP; IN_ELIM_THM] THEN
    ASM_MESON_TAC[RTC_TRANS; RTC_SYM_ADJ]]);;

let COMPONENTS_COMP = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     COMPONENTS G = IMAGE (COMP G) (VERT G)`,
  GEN_TAC THEN REWRITE_TAC[COMPONENTS; GSYM COMP] THEN SET_TAC[]);;

let CUT_EMPTY = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) p. ROTATION G
     ==> (CUT G p = {} <=> !u v. RTC (ADJ G) u v ==> (u IN p <=> v IN p))`,
  REPEAT STRIP_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC RTC_INDUCT THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(EDGE (u:A,v) IN CUT G p)` MP_TAC THENL
     [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ASM_SIMP_TAC[IN_CUT]];
    DISCH_TAC THEN REWRITE_TAC[EXTENSION; CUT; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_MESON_TAC[RTC_INC]]);;

let CUT_KERNEL_CARD = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). ROTATION G
     ==> CARD {p | p SUBSET VERT G /\ CUT G p = {}} =
         2 EXP CARD (COMPONENTS G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[COMPONENTS_COMP; FINITE_IMAGE; ROTATION_FINITE_VERT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CARD_POWERSET] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ_EQ THEN
  EXISTS_TAC `\p. {c | c IN COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
                       c SUBSET p}` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{p | p SUBSET
      VERT (G:(A->bool)#(A->A->bool)#(A->A->A))}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET; ROTATION_FINITE_VERT] THEN SET_TAC[];
    SET_TAC[];
    X_GEN_TAC `t:(A->bool)->bool` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[CUT_EMPTY] THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
    EXISTS_TAC `{u:A | u IN VERT G /\ COMP G u IN t}` THEN
    SUBGOAL_THEN `!u v:A. RTC (ADJ G) u v ==> (u IN VERT G <=> v IN VERT G)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RTC_INDUCT THEN REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; MESON_TAC[]]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [SET_TAC[];
      REPEAT STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN
      SUBGOAL_THEN `COMP G (u:A) = COMP G v` SUBST1_TAC THENL
       [ASM_SIMP_TAC[COMP_EQ]; ASM_MESON_TAC[]];
      REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `c:A->bool` THEN
      REWRITE_TAC[GSYM EXTENSION] THEN
      ASM_CASES_TAC `c IN COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A))`
      THENL
       [ALL_TAC; ASM SET_TAC[]] THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [COMPONENTS_COMP]) THEN
      REWRITE_TAC[IN_IMAGE] THEN DISCH_THEN(X_CHOOSE_THEN `u:A`
        (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
      EQ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[COMP_REFL];
        DISCH_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
        X_GEN_TAC `v:A` THEN
        GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [COMP] THEN
        REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
        SUBGOAL_THEN `COMP G (v:A) = COMP G u` SUBST1_TAC THENL
         [ASM_SIMP_TAC[COMP_EQ] THEN ASM_MESON_TAC[RTC_SYM_ADJ];
          ASM_MESON_TAC[]]];
      X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
      MATCH_MP_TAC(SET_RULE
        `(!u:A. u IN p <=> u IN v /\ P u) ==> p = {u | u IN v /\ P u}`) THEN
      X_GEN_TAC `u:A` THEN REWRITE_TAC[IN_ELIM_THM] THEN EQ_TAC THENL
       [DISCH_TAC THEN
        SUBGOAL_THEN `(u:A) IN VERT G` ASSUME_TAC THENL
         [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
        SUBGOAL_THEN `COMP G (u:A) IN COMPONENTS G /\ COMP G u SUBSET p`
        STRIP_ASSUME_TAC THENL [CONJ_TAC; ALL_TAC] THENL
         [REWRITE_TAC[COMPONENTS_COMP] THEN MATCH_MP_TAC FUN_IN_IMAGE THEN
          ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; COMP; IN_ELIM_THM] THEN ASM_MESON_TAC[];
          ASM_REWRITE_TAC[]];
        MESON_TAC[SUBSET; COMP_REFL]]]]);;

(* ------------------------------------------------------------------------- *)
(* The boundaries: the sets of regions that are even in every component.     *)
(* ------------------------------------------------------------------------- *)

let RCOMP = new_definition
 `RCOMP (G:(A->bool)#(A->A->bool)#(A->A->A)) (r:A#A->bool) =
    COMP G (FST (@d. d IN r))`;;

let REGION_RTC = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) d e.
     ROTATION G /\ d IN DARTS G /\ e IN REGION G d
     ==> RTC (ADJ G) (FST d) (FST e)`,
  REWRITE_TAC[REGION; IN_ELIM_THM; IN_UNIV] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM SUBST1_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN
  SUBGOAL_THEN `!k. FPOW (FACE G) k d IN DARTS G /\
                    RTC (ADJ G) (FST(d:A#A)) (FST(FPOW (FACE G) k d))`
   (fun th -> REWRITE_TAC[th]) THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[FPOW; RTC_REFL] THEN
  ASM_SIMP_TAC[FACE_IN] THEN
  ONCE_REWRITE_TAC[RTC_CASES_L] THEN DISJ2_TAC THEN
  EXISTS_TAC `FST(FPOW (FACE G) k (d:A#A))` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o CONJUNCT1) THEN
  SPEC_TAC(`FPOW (FACE G) k (d:A#A)`,`e:A#A`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DARTS; FACE]);;

let RCOMP_REGION = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) d.
     ROTATION G /\ d IN DARTS G ==> RCOMP G (REGION G d) = COMP G (FST d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RCOMP] THEN
  SUBGOAL_THEN `(@e. e IN REGION G d) IN REGION G (d:A#A)` MP_TAC THENL
   [CONV_TAC SELECT_CONV THEN MESON_TAC[REGION_REFL]; ALL_TAC] THEN
  SPEC_TAC(`@e. e IN REGION G (d:A#A)`,`e:A#A`) THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[COMP_EQ] THEN ASM_MESON_TAC[REGION_RTC; RTC_SYM_ADJ]);;

let LINK_RTC = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b x y.
     ROTATION G /\ ADJ G a b /\ ADJ G x y /\ RTC (ADJ G) a x
     ==> LINK G (a,b) (x,y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!u v:A. RTC (ADJ G) u v
            ==> !p q. ADJ G u p /\ ADJ G v q ==> LINK G (u,p) (v,q)`
   (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC RTC_INDUCT_R THEN CONJ_TAC THENL
   [ASM_MESON_TAC[LINK_VERTEX]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `w:A`] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN STRIP_TAC THEN
  MATCH_MP_TAC LINK_TRANS THEN EXISTS_TAC `(u:A,v:A)` THEN
  ASM_SIMP_TAC[LINK_VERTEX] THEN
  MATCH_MP_TAC LINK_TRANS THEN EXISTS_TAC `(v:A,u:A)` THEN
  ASM_SIMP_TAC[LINK_FLIP] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_MESON_TAC[ROTATION_ADJ]);;

let EMPTY_BOUNDARY = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)). {} IN BOUNDARIES G`,
  GEN_TAC THEN REWRITE_TAC[BOUNDARIES; IN_IMAGE] THEN
  EXISTS_TAC `{}:(A->bool)->bool` THEN
  REWRITE_TAC[IN_ELIM_THM; EMPTY_SUBSET; BDRY; NOT_IN_EMPTY; EMPTY_GSPEC;
              CARD_CLAUSES] THEN
  CONV_TAC NUM_REDUCE_CONV THEN SET_TAC[]);;

let REGIONS_PAIR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) r.
     r IN REGIONS G <=> ?u v. ADJ G u v /\ r = REGION G (u,v)`,
  REWRITE_TAC[REGIONS; IN_ELIM_THM; EXISTS_PAIR_THM; IN_DARTS]);;

let LINK_RCOMP = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) r r'.
     ROTATION G /\ r IN REGIONS G /\ r' IN REGIONS G /\
     RCOMP G r = RCOMP G r' ==> SDIFF {r} {r'} IN BOUNDARIES G`,
  REWRITE_TAC[REGIONS_PAIR] THEN REPEAT STRIP_TAC THEN
  UNDISCH_TAC `RCOMP G r = RCOMP (G:(A->bool)#(A->A->bool)#(A->A->A)) r'` THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[RCOMP_REGION; IN_DARTS; COMP_EQ; GSYM LINK] THEN
  DISCH_TAC THEN MATCH_MP_TAC LINK_RTC THEN ASM_REWRITE_TAC[]);;

let BOUNDARY_EVEN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) t.
     ROTATION G /\ t IN BOUNDARIES G
     ==> t SUBSET REGIONS G /\ PARITY (RCOMP G) (REGIONS G) t = {}`,
  REWRITE_TAC[BOUNDARIES; IN_IMAGE; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST1_TAC THEN
  CONJ_TAC THENL [REWRITE_TAC[BDRY] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!s. FINITE s ==> s SUBSET EDGES G ==>
      PARITY (RCOMP G) (REGIONS G)
        (BDRY (G:(A->bool)#(A->A->bool)#(A->A->A)) s) = {}`
   (fun th -> ASM_MESON_TAC[th; FINITE_EDGES; FINITE_SUBSET]) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[BDRY; NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES]
    THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[EMPTY_GSPEC; PARITY_EMPTY]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`e:A->bool`; `s:(A->bool)->bool`] THEN
  REWRITE_TAC[INSERT_SUBSET] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INSERT_SDIFF] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP BDRY_ADDITIVE) THEN REWRITE_TAC[ADDITIVE] THEN
  DISCH_THEN(MP_TAC o SPECL [`{e:A->bool}`; `s:(A->bool)->bool`]) THEN
  ASM_REWRITE_TAC[SING_SUBSET] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`RCOMP (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A))`] PARITY_ADDITIVE) THEN
  ASM_SIMP_TAC[FINITE_REGIONS; ADDITIVE] THEN DISCH_THEN(MP_TAC o SPECL
   [`BDRY (G:(A->bool)#(A->A->bool)#(A->A->A)) {e}`;
    `BDRY (G:(A->bool)#(A->A->bool)#(A->A->A)) s`]) THEN
  ANTS_TAC THENL [REWRITE_TAC[BDRY] THEN SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[SDIFF_EMPTY] THEN
  UNDISCH_TAC `e IN EDGES (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  REWRITE_TAC[EDGES; IN_IMAGE; EXISTS_PAIR_THM; IN_DARTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
    (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC))) THEN
  ASM_SIMP_TAC[BDRY_EDGE] THEN
  SUBGOAL_THEN `ADJ G (v:A) u` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `REGION G (u:A,v) IN REGIONS G /\ REGION G (v:A,u) IN REGIONS G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REGIONS_PAIR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`RCOMP (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A))`] PARITY_ADDITIVE) THEN
  ASM_SIMP_TAC[FINITE_REGIONS; ADDITIVE; SING_SUBSET; PARITY_SING] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `RCOMP G (REGION G (u:A,v)) = RCOMP G (REGION G (v,u))`
   (fun th -> REWRITE_TAC[th; SDIFF_SELF]) THEN
  ASM_SIMP_TAC[RCOMP_REGION; IN_DARTS; COMP_EQ] THEN
  ASM_MESON_TAC[RTC_INC]);;

let RCOMP_CARD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)). ROTATION G
     ==> CARD (IMAGE (RCOMP G) (REGIONS G)) + CARD (ISOLATED G) =
         CARD (COMPONENTS G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!u v:A. u IN ISOLATED G ==> (RTC (ADJ G) u v <=> v = u)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ISOLATED; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ONCE_REWRITE_TAC[RTC_CASES_R] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD (ISOLATED (G:(A->bool)#(A->A->bool)#(A->A->A))) =
                CARD (IMAGE (COMP G) (ISOLATED G))` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[COMP_EQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `VERT (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
    ASM_SIMP_TAC[ROTATION_FINITE_VERT] THEN REWRITE_TAC[ISOLATED] THEN
    SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC CARD_UNION_EQ THEN
  ASM_SIMP_TAC[COMPONENTS_COMP; FINITE_IMAGE; ROTATION_FINITE_VERT] THEN
  SUBGOAL_THEN `IMAGE (RCOMP G) (REGIONS G) =
    IMAGE (COMP G) {u:A | ?v. ADJ G u v}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM; REGIONS_PAIR] THEN
    REWRITE_TAC[GSYM EXTENSION] THEN
    ASM_MESON_TAC[RCOMP_REGION; IN_DARTS; FST]; ALL_TAC] THEN
  REWRITE_TAC[GSYM IMAGE_UNION] THEN CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM EXTENSION] THEN X_GEN_TAC `c:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `RTC (ADJ G) (x':A) x` MP_TAC THENL
     [ASM_MESON_TAC[COMP_EQ]; ASM_SIMP_TAC[]] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ISOLATED; IN_ELIM_THM]) THEN ASM_MESON_TAC[];
    AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_UNION; ISOLATED; IN_ELIM_THM] THEN
    ASM_MESON_TAC[ROTATION_ADJ]]);;

let BOUNDARIES_CARD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)). ROTATION G
     ==> CARD (BOUNDARIES G) * 2 EXP CARD (IMAGE (RCOMP G) (REGIONS G)) =
         2 EXP CARD (REGIONS G)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PARITY_KERNEL THEN
  ASM_SIMP_TAC[FINITE_REGIONS; BOUNDARIES_SDIFF; BOUNDARY_EVEN; LINK_RCOMP]
  THEN REWRITE_TAC[EMPTY_BOUNDARY]);;

(* ------------------------------------------------------------------------- *)
(* A graph is plane when every even set of edges is a cut, and only then.    *)
(* So one can recognize a plane graph without counting regions.              *)
(* ------------------------------------------------------------------------- *)

let EVEN_EDGES = new_definition
 `EVEN_EDGES (G:(A->bool)#(A->A->bool)#(A->A->A)) s <=>
    s SUBSET EDGES G /\ BDRY G s = {}`;;

let PLANE_COUNT = prove
 (`!v r e i c c' (K:num) B Z k.
     c' + i = c /\ K = 2 EXP c /\ K * Z = 2 EXP v /\ k * B = 2 EXP e /\
     B * 2 EXP c' = 2 EXP r
     ==> (2 * (v + r + i) = 2 * e + 4 * c <=> k = Z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP (e + c + c') * Z = 2 EXP (r + v) * k` ASSUME_TAC THENL
   [REWRITE_TAC[EXP_ADD] THEN
    SUBST1_TAC(SYM(ASSUME `k * B = 2 EXP e`)) THEN
    SUBST1_TAC(SYM(ASSUME `B * 2 EXP c' = 2 EXP r`)) THEN
    SUBST1_TAC(SYM(ASSUME `K * Z = 2 EXP v`)) THEN
    SUBST1_TAC(SYM(ASSUME `K = 2 EXP c`)) THEN
    REWRITE_TAC[MULT_AC]; ALL_TAC] THEN
  SUBGOAL_THEN `~(k = 0) /\ ~(Z = 0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[MULT_CLAUSES]) THEN
    ASM_MESON_TAC[EXP_EQ_0; ARITH_RULE `~(2 = 0)`]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `e + c + c' = r + v:num` THEN CONJ_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (free_in `Z:num` o concl) o
      check (free_in `k:num` o concl)) THEN
    REWRITE_TAC[EQ_MULT_LCANCEL; EXP_EQ_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th ->
      free_in `e + c + c':num` (concl th))) THEN
    ASM_REWRITE_TAC[EQ_MULT_RCANCEL; EQ_EXP] THEN ARITH_TAC]);;

let PLANE_EVEN = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     PLANE G <=> ROTATION G /\
                 !s. EVEN_EDGES G s ==> ?p. p SUBSET VERT G /\ s = CUT G p`,
  GEN_TAC THEN REWRITE_TAC[PLANE] THEN
  ASM_CASES_TAC `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[DARTS_EDGES] THEN
  TRANS_TAC EQ_TRANS
   `CARD {s | EVEN_EDGES (G:(A->bool)#(A->A->bool)#(A->A->A)) s} =
    CARD (IMAGE (CUT G) {p | p SUBSET VERT G})` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PLANE_COUNT THEN
    MAP_EVERY EXISTS_TAC
     [`CARD (IMAGE (RCOMP G)
         (REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A))))`;
      `CARD {p | p SUBSET VERT G /\
                 CUT (G:(A->bool)#(A->A->bool)#(A->A->A)) p = {}}`;
      `CARD (BOUNDARIES (G:(A->bool)#(A->A->bool)#(A->A->A)))`] THEN
    ASM_SIMP_TAC[RCOMP_CARD; BOUNDARIES_CARD] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[CUT_KERNEL_CARD]; ALL_TAC] THEN
    REWRITE_TAC[BOUNDARIES; EVEN_EDGES] THEN
    ASM_SIMP_TAC[KERNEL_IMAGE; CUT_ADDITIVE; BDRY_ADDITIVE; FINITE_EDGES;
                 ROTATION_FINITE_VERT];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (CUT G) {p | p SUBSET VERT G} SUBSET
    {s | EVEN_EDGES (G:(A->bool)#(A->A->bool)#(A->A->A)) s}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[EVEN_EDGES; CUT_EVEN; CUT_SUBSET]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {s | EVEN_EDGES
    (G:(A->bool)#(A->A->bool)#(A->A->A)) s}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{s | s SUBSET EDGES (G:(A->bool)#(A->A->bool)#(A->A->A))}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET; FINITE_EDGES] THEN
    REWRITE_TAC[EVEN_EDGES] THEN
    SET_TAC[]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `IMAGE (CUT G) {p | p SUBSET VERT G} =
    {s | EVEN_EDGES (G:(A->bool)#(A->A->bool)#(A->A->A)) s}` THEN
  CONJ_TAC THENL
   [EQ_TAC THENL
     [DISCH_TAC THEN MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REFL_TAC];
    POP_ASSUM(K ALL_TAC) THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[SUBSET; EXTENSION; FORALL_IN_IMAGE; IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM EXTENSION] THEN MESON_TAC[]]);;

let EVEN_CUT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) s.
     PLANE G /\ s SUBSET EDGES G /\ BDRY G s = {}
     ==> ?p. p SUBSET VERT G /\ s = CUT G p`,
  REWRITE_TAC[PLANE_EVEN; EVEN_EDGES] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Triangles as regions.                                                     *)
(* ------------------------------------------------------------------------- *)

let TRI_REGION = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     TRI G u v w ==> REGION G (u,v) = {(u,v),(v,w),(w,u)}`,
  REWRITE_TAC[TRI] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THENL
   [REWRITE_TAC[REGION; SUBSET; IN_ELIM_THM; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM] FPOW_IN) THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[FACE];
    REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; REGION; IN_ELIM_THM; IN_UNIV] THEN
    REPEAT CONJ_TAC THENL
     [EXISTS_TAC `0`; EXISTS_TAC `SUC 0`; EXISTS_TAC `SUC(SUC 0)`] THEN
    ASM_REWRITE_TAC[FPOW; FACE]]);;

(* the edges u v with P u v *)

let EDGE_OF = new_definition
 `EDGE_OF (G:(A->bool)#(A->A->bool)#(A->A->A)) P =
    {e | ?u v. ADJ G u v /\ P u v /\ e = EDGE (u,v)}`;;

let IN_EDGE_OF = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) P u v.
     ROTATION G /\ (!u v. ADJ G u v ==> (P u v <=> P v u))
     ==> (EDGE (u,v) IN EDGE_OF G P <=> ADJ G u v /\ P u v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EDGE_OF; IN_ELIM_THM; EDGE_EQ] THEN
  ASM_MESON_TAC[ROTATION_ADJ]);;

let EDGE_OF_SUBSET = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) P. EDGE_OF G P SUBSET EDGES G`,
  REWRITE_TAC[EDGE_OF; EDGES; SUBSET; IN_ELIM_THM; IN_IMAGE; EXISTS_PAIR_THM;
              IN_DARTS] THEN MESON_TAC[]);;

let TRI_COUNT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) P u v w.
     ROTATION G /\ (!u v. ADJ G u v ==> (P u v <=> P v u)) /\
     TRI G u v w
     ==> (ODD (CARD {d | d IN REGION G (u,v) /\ EDGE d IN EDGE_OF G P}) <=>
          ((P u v <=> P v w) <=> P w u))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TRI_REGION] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TRI]) THEN
  SUBGOAL_THEN `~(u:A = v) /\ ~(v:A = w) /\ ~(w:A = u) /\
                ~(v = u) /\ ~(w = v) /\ ~(u = w)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!Q (x:A#A) s. {d | d IN x INSERT s /\ Q d} =
     if Q x then x INSERT {d | d IN s /\ Q d} else {d | d IN s /\ Q d}`
   (fun th -> REWRITE_TAC[th; NOT_IN_EMPTY; EMPTY_GSPEC]) THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `P:A->A->bool`]
    IN_EDGE_OF) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASM_REWRITE_TAC[th]) THEN
  REPEAT COND_CASES_TAC THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY; PAIR_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

(* ------------------------------------------------------------------------- *)
(* From vertices to edges: the colour of an edge from those of its ends.     *)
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

let COLOUR_VERTICES = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) X c.
     ROTATION G /\ (!v. v IN VERT G ==> c v < 4) /\
     (!u v. ADJ G u v ==> (c u = c v <=> X u v))
     ==> ?k. TRICOLOURING_MODULO G {} X k`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\u v:A. TAIT (c u) (c v)` THEN
  REWRITE_TAC[TRICOLOURING_MODULO; NOT_IN_EMPTY; TAIT_COLOUR] THEN
  CONJ_TAC THENL [MESON_TAC[TAIT_SYM]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `w:A`] THEN REWRITE_TAC[TRI] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(u:A) IN VERT G /\ v IN VERT G /\ w IN VERT G`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [STRIP_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] TAIT_DIFF) THEN
    ASM_MESON_TAC[];
    DISCH_TAC THEN SUBGOAL_THEN `(c:A->num) u = c v` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; MATCH_ACCEPT_TAC TAIT_SYM]]);;

(* ------------------------------------------------------------------------- *)
(* (2.4), Tait: from the edges back to the vertices by two cuts.             *)
(* ------------------------------------------------------------------------- *)

let OFF_COLOUR_CUT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) k x.
     TRIANGULATION G /\ TRICOLOURING G {} k /\ COLOUR x
     ==> ?p. !u v. ADJ G u v ==> (~(k u v = x) <=> ~(u IN p <=> v IN p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULATION; PLANE]; ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o
    REWRITE_RULE[TRICOLOURING_MODULO; NOT_IN_EMPTY] o
    GEN_REWRITE_RULE (RATOR_CONV) [TRICOLOURING]) THEN
  SUBGOAL_THEN
   `!u v. ADJ G u v ==> (~((k:A->A->int) u v = x) <=> ~(k v u = x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(k:A->A->int) u v = k v u` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; REFL_TAC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
    `EDGE_OF G (\u v. ~((k:A->A->int) u v = x))`] EVEN_CUT) THEN
  REWRITE_TAC[EDGE_OF_SUBSET] THEN ANTS_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TRIANGULATION]) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; BDRY; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM EXTENSION; REGIONS_PAIR] THEN
    X_GEN_TAC `r:A#A->bool` THEN
    REWRITE_TAC[TAUT `~(a /\ b) <=> a ==> ~b`] THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A`
      (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC))) THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `u:A`; `v:A`]
      TRIANGULATION_TRI) THEN
    ASM_REWRITE_TAC[] THEN ABBREV_TAC `w = NEXT G (v:A) u` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
      `\u v. ~((k:A->A->int) u v = x)`; `u:A`; `v:A`; `w:A`] TRI_COUNT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `v:A`; `w:A`]) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [TRI]) THEN STRIP_TAC THEN
    SUBGOAL_THEN `COLOUR ((k:A->A->int) u v) /\ COLOUR (k v w) /\
                  COLOUR (k w u)` MP_TAC THENL
     [ASM_SIMP_TAC[]; UNDISCH_TAC `COLOUR x`] THEN
    REWRITE_TAC[COLOUR] THEN
    REPEAT(DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) ORELSE
           DISCH_THEN(CONJUNCTS_THEN2
             (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) MP_TAC)) THEN
    CONV_TAC INT_REDUCE_CONV;
    DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p:A->bool` THEN MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
      `\u v. ~((k:A->A->int) u v = x)`; `u:A`; `v:A`] IN_EDGE_OF) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[IN_CUT]]);;

let RSST_2_4 = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     TRIANGULATION G ==> (COLOURABLE G <=> ?k. TRICOLOURING G {} k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULATION; PLANE]; ALL_TAC] THEN
  EQ_TAC THENL
   [REWRITE_TAC[COLOURABLE; COLOURING; TRICOLOURING] THEN STRIP_TAC THEN
    MATCH_MP_TAC COLOUR_VERTICES THEN EXISTS_TAC `c:A->num` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    DISCH_THEN(X_CHOOSE_TAC `k:A->A->int`) THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `k:A->A->int`]
      OFF_COLOUR_CUT) THEN
    ASM_REWRITE_TAC[COLOUR] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `&0:int` th) THEN
                         MP_TAC(SPEC `&1:int` th)) THEN
    REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `p:A->bool`) THEN
    DISCH_THEN(X_CHOOSE_TAC `q:A->bool`) THEN
    REWRITE_TAC[COLOURABLE; COLOURING] THEN
    EXISTS_TAC `\v:A. (if v IN p then 2 else 0) + (if v IN q then 1 else 0)`
    THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN DISCH_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPECL [`u:A`; `v:A`] o
      check (is_forall o concl))) THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(k:A->A->int) u v = &0` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC INT_REDUCE_CONV THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

type_invention_error := false;;
