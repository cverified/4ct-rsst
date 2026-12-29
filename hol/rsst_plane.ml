(* ========================================================================= *)
(* RSST: the planarity that the proof needs.  In a connected plane graph a   *)
(* set of edges that meets every region in an even number of darts is a cut  *)
(* (EVEN_CUT), from Euler's formula by counting sets: the cuts are 2 EXP     *)
(* (V - 1) in number, and the even sets are not more.  From it (2.4).        *)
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

(* a family of sets closed under SDIFF that links any two elements of s has  *)
(* at least half of the subsets of s                                         *)

let LINKED_HALF = prove
 (`!(S0:(B->bool)->bool) s.
     FINITE s /\ (!a. a IN S0 ==> a SUBSET s) /\ {} IN S0 /\
     (!a b. a IN S0 /\ b IN S0 ==> SDIFF a b IN S0) /\
     (!x y. x IN s /\ y IN s ==> SDIFF {x} {y} IN S0)
     ==> 2 EXP CARD s <= 2 * CARD S0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (S0:(B->bool)->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{a:B->bool | a SUBSET s}` THEN
    ASM_SIMP_TAC[FINITE_POWERSET; SUBSET; IN_ELIM_THM] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `s:B->bool = {}` THENL
   [ASM_REWRITE_TAC[CARD_CLAUSES; EXP] THEN
    MATCH_MP_TAC(ARITH_RULE `~(n = 0) ==> 1 <= 2 * n`) THEN
    ASM_SIMP_TAC[CARD_EQ_0] THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `z:B`) THEN
  SUBGOAL_THEN
   `!a:B->bool. FINITE a ==> a SUBSET s
                ==> a IN S0 \/ SDIFF {z} a IN S0` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_INDUCT_STRONG THEN ASM_REWRITE_TAC[INSERT_SUBSET] THEN
    MAP_EVERY X_GEN_TAC [`x:B`; `a:B->bool`] THEN STRIP_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x:B) INSERT a = SDIFF {x} a` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_SDIFF; IN_INSERT; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `SDIFF {z:B} {x} IN S0` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o C MATCH_MP (ASSUME `(a:B->bool) SUBSET s`))
    THENL
     [DISJ2_TAC THEN REWRITE_TAC[GSYM SDIFF_ASSOC] THEN ASM_SIMP_TAC[];
      DISJ1_TAC THEN
      SUBGOAL_THEN `SDIFF {x:B} a = SDIFF (SDIFF {z} {x}) (SDIFF {z} a)`
        (fun th -> ASM_SIMP_TAC[th]) THEN
      REWRITE_TAC[EXTENSION; IN_SDIFF] THEN GEN_TAC THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM CARD_POWERSET] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD (S0 UNION IMAGE (SDIFF {z:B}) S0)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_UNION; IN_IMAGE] THEN
    REWRITE_TAC[GSYM SUBSET] THEN X_GEN_TAC `a:B->bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `a:B->bool`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ASM_REWRITE_TAC[]] THEN
    MESON_TAC[SDIFF_CANCEL];
    MP_TAC(ISPECL [`S0:(B->bool)->bool`; `IMAGE (SDIFF {z:B}) S0`]
      CARD_UNION_LE) THEN
    MP_TAC(ISPECL [`SDIFF {z:B}`; `S0:(B->bool)->bool`] CARD_IMAGE_LE) THEN
    ASM_SIMP_TAC[FINITE_IMAGE] THEN ARITH_TAC]);;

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

let CONNECTED_ISOLATED = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     ROTATION G /\ CONNECTED G /\ ~(DARTS G = {}) ==> ISOLATED G = {}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; ISOLATED; IN_ELIM_THM] THEN
  X_GEN_TAC `u:A` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  REWRITE_TAC[EXISTS_PAIR_THM; IN_DARTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_TAC `y:A`)) THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `u:A`; `x:A`]
    CONNECTED_RTC) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ROTATION_FINITE_VERT] THEN ASM_MESON_TAC[ROTATION_ADJ];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o GEN_REWRITE_RULE I [RTC_CASES_R]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[]);;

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

let CUT_KERNEL = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     ROTATION G /\ CONNECTED G
     ==> CARD {p | p SUBSET VERT G /\ CUT G p = {}} <= 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD {{},VERT (G:(A->bool)#(A->A->bool)#(A->A->A))}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET THEN
    REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; NOT_IN_EMPTY] THEN
    REWRITE_TAC[GSYM SUBSET] THEN X_GEN_TAC `p:A->bool` THEN STRIP_TAC THEN
    SUBGOAL_THEN `!u v:A. RTC (ADJ G) u v ==> (u IN p <=> v IN p)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC RTC_INDUCT THEN REWRITE_TAC[] THEN
      CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(EDGE (u:A,v) IN CUT G p)` MP_TAC THENL
       [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ASM_SIMP_TAC[IN_CUT]];
      ASM_CASES_TAC `p:A->bool = {}` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
      DISCH_THEN(X_CHOOSE_TAC `x:A`) THEN
      MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
      X_GEN_TAC `y:A` THEN DISCH_TAC THEN
      ASM_MESON_TAC[CONNECTED_RTC; ROTATION_FINITE_VERT; SUBSET]];
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
    COND_CASES_TAC THEN ARITH_TAC]);;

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

let LINK_ALL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) d e.
     ROTATION G /\ CONNECTED G /\ d IN DARTS G /\ e IN DARTS G
     ==> LINK G d e`,
  GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM; IN_DARTS] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `b:A`; `x:A`; `y:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!u v:A. RTC (ADJ G) u v
            ==> !p q. ADJ G u p /\ ADJ G v q ==> LINK G (u,p) (v,q)`
  (MP_TAC o SPECL [`a:A`; `x:A`]) THENL
   [MATCH_MP_TAC RTC_INDUCT_R THEN CONJ_TAC THENL
     [ASM_MESON_TAC[LINK_VERTEX]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`; `w:A`] THEN STRIP_TAC THEN
    MAP_EVERY X_GEN_TAC [`p:A`; `q:A`] THEN STRIP_TAC THEN
    MATCH_MP_TAC LINK_TRANS THEN EXISTS_TAC `(u:A,v:A)` THEN
    ASM_SIMP_TAC[LINK_VERTEX] THEN
    MATCH_MP_TAC LINK_TRANS THEN EXISTS_TAC `(v:A,u:A)` THEN
    ASM_SIMP_TAC[LINK_FLIP] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ROTATION_ADJ];
    ANTS_TAC THENL
     [MATCH_MP_TAC CONNECTED_RTC THEN
      ASM_SIMP_TAC[ROTATION_FINITE_VERT] THEN ASM_MESON_TAC[ROTATION_ADJ];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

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
(* The main result: an even set of edges is a cut.                           *)
(* ------------------------------------------------------------------------- *)

let FINITE_EDGES = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). ROTATION G ==> FINITE (EDGES G)`,
  SIMP_TAC[EDGES; FINITE_IMAGE; ROTATION_FINITE_DARTS]);;

let FINITE_REGIONS = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A). ROTATION G ==> FINITE (REGIONS G)`,
  SIMP_TAC[REGIONS; SIMPLE_IMAGE; FINITE_IMAGE; ROTATION_FINITE_DARTS]);;

let BOUNDARIES_HALF = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     ROTATION G /\ CONNECTED G
     ==> 2 EXP CARD (REGIONS G) <= 2 * CARD (BOUNDARIES G)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC LINKED_HALF THEN
  ASM_SIMP_TAC[FINITE_REGIONS; BOUNDARIES_SDIFF] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[BOUNDARIES; FORALL_IN_IMAGE; BDRY] THEN SET_TAC[];
    REWRITE_TAC[BOUNDARIES; IN_IMAGE] THEN
    EXISTS_TAC `{}:(A->bool)->bool` THEN
    REWRITE_TAC[IN_ELIM_THM; EMPTY_SUBSET; BDRY; NOT_IN_EMPTY; EMPTY_GSPEC;
                CARD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SET_TAC[];
    REWRITE_TAC[REGIONS; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[GSYM LINK] THEN MATCH_MP_TAC LINK_ALL THEN
    ASM_REWRITE_TAC[]]);;

let EVEN_COUNT = prove
 (`!V E R K B c k.
     V + R = E + 2 /\ K * c = 2 EXP V /\ K <= 2 /\
     k * B = 2 EXP E /\ 2 EXP R <= 2 * B ==> k <= c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `2 EXP R * k <= 2 EXP R * c` MP_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `2 * 2 EXP E` THEN CONJ_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `k * B = 2 EXP E`)) THEN
      MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `(2 * B) * k` THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
      REWRITE_TAC[MULT_AC; LE_REFL];
      MATCH_MP_TAC(ARITH_RULE `2 * a <= 2 * b ==> a <= b`) THEN
      SUBGOAL_THEN `2 * 2 * 2 EXP E = 2 EXP R * 2 EXP V` SUBST1_TAC THENL
       [SUBGOAL_THEN `2 * 2 * 2 EXP E = 2 EXP (E + 2)` SUBST1_TAC THENL
         [REWRITE_TAC[EXP_ADD] THEN ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN
        ASM_ARITH_TAC; ALL_TAC] THEN
      SUBST1_TAC(SYM(ASSUME `K * c = 2 EXP V`)) THEN
      REWRITE_TAC[ARITH_RULE `2 * f * c = f * 2 * c`] THEN
      ASM_SIMP_TAC[LE_MULT_LCANCEL; LE_MULT_RCANCEL]];
    REWRITE_TAC[LE_MULT_LCANCEL; EXP_EQ_0] THEN CONV_TAC NUM_REDUCE_CONV]);;

let EVEN_CUT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) s.
     PLANE G /\ CONNECTED G /\ s SUBSET EDGES G /\ BDRY G s = {}
     ==> ?p. p SUBSET VERT G /\ s = CUT G p`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [PLANE]) THEN
  ASM_CASES_TAC `DARTS (G:(A->bool)#(A->A->bool)#(A->A->A)) = {}` THENL
   [EXISTS_TAC `{}:A->bool` THEN REWRITE_TAC[EMPTY_SUBSET] THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `{}:A->bool`]
      CUT_SUBSET) THEN
    UNDISCH_TAC `s SUBSET EDGES (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
    ASM_REWRITE_TAC[EDGES; IMAGE_CLAUSES; SUBSET_EMPTY] THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (CUT G) {p | p SUBSET VERT G} =
    {s | s SUBSET EDGES (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
         BDRY G s = {}}` MP_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_LE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{s | s SUBSET
        EDGES (G:(A->bool)#(A->A->bool)#(A->A->A))}` THEN
      ASM_SIMP_TAC[FINITE_POWERSET; FINITE_EDGES] THEN SET_TAC[];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      REWRITE_TAC[GSYM SUBSET] THEN ASM_SIMP_TAC[CUT_EVEN; CUT_SUBSET];
      MATCH_MP_TAC EVEN_COUNT THEN
      MAP_EVERY EXISTS_TAC
       [`CARD (VERT (G:(A->bool)#(A->A->bool)#(A->A->A)))`;
        `CARD (EDGES (G:(A->bool)#(A->A->bool)#(A->A->A)))`;
        `CARD (REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A)))`;
        `CARD {p | p SUBSET VERT G /\
                   CUT (G:(A->bool)#(A->A->bool)#(A->A->A)) p = {}}`;
        `CARD (BOUNDARIES (G:(A->bool)#(A->A->bool)#(A->A->A)))`] THEN
      ASM_SIMP_TAC[CUT_KERNEL; BOUNDARIES_HALF] THEN
      REWRITE_TAC[BOUNDARIES] THEN
      ASM_SIMP_TAC[KERNEL_IMAGE; CUT_ADDITIVE; BDRY_ADDITIVE; FINITE_EDGES;
                   ROTATION_FINITE_VERT] THEN
      MP_TAC(ISPEC `G:(A->bool)#(A->A->bool)#(A->A->A)` DARTS_EDGES) THEN
      MP_TAC(ISPEC `G:(A->bool)#(A->A->bool)#(A->A->A)` CONNECTED_ISOLATED)
      THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      UNDISCH_TAC `2 * (CARD (VERT G) + CARD (REGIONS G) +
        CARD (ISOLATED G)) = CARD (DARTS G) +
        4 * CARD (COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)))` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[CONNECTED]) THEN
      ASM_REWRITE_TAC[CARD_CLAUSES] THEN ARITH_TAC];
    REWRITE_TAC[EXTENSION] THEN DISCH_THEN(MP_TAC o SPEC `s:(A->bool)->bool`)
    THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[GSYM EXTENSION] THEN ASM_MESON_TAC[]]);;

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

let REGIONS_PAIR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) r.
     r IN REGIONS G <=> ?u v. ADJ G u v /\ r = REGION G (u,v)`,
  REWRITE_TAC[REGIONS; IN_ELIM_THM; EXISTS_PAIR_THM; IN_DARTS]);;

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
