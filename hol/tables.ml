(* ========================================================================= *)
(* The tables of constraints in the data of the program are right: the       *)
(* colourings of the first table of a configuration are tri-colourings of    *)
(* its free completion, and all tri-colourings modulo the contract are among *)
(* those of the second one (up to a permutation of the colours).  With what  *)
(* the program has checked this gives (3.2) for the configuration.           *)
(* ========================================================================= *)

needs "verify.ml";;
needs "rsst_good.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The critical set is consistent and closed under permutations.             *)
(* ------------------------------------------------------------------------- *)

let RESTRICTIONS_ACT = prove
 (`!C f c. CPERM f /\ c IN RESTRICTIONS C (\u v. F)
           ==> ACT (RING_SIZE C) f c IN RESTRICTIONS C (\u v. F)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RESTRICTIONS; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ACT_RING] THEN
  EXISTS_TAC `\u:num v:num. (f:int->int) (k u v)` THEN CONJ_TAC THENL
   [UNDISCH_TAC `TRICOLOURING_MODULO (FREE C) (OUTER C) (\u v. F) k` THEN
    REWRITE_TAC[TRICOLOURING_MODULO] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[CPERM]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `COLOUR (k u v) /\ COLOUR (k v w) /\ COLOUR (k w (u:num))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[TRI]; ALL_TAC] THEN
    ASM_MESON_TAC[CPERM];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ACT] THEN ASM_SIMP_TAC[]]);;

let CONSISTENT_ACT = prove
 (`!r K f. CPERM f /\ CONSISTENT r K ==> CONSISTENT r (IMAGE (ACT r f) K)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONSISTENT; SUBSET] THEN STRIP_TAC THEN
  MP_TAC(SPEC `f:int->int` CPERM_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int->int` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[ACT_RING]; ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM; FORALL_IN_IMAGE] THEN
  X_GEN_TAC `c:num->int` THEN DISCH_TAC THEN X_GEN_TAC `x:int` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `COLOUR (g (x:int))` ASSUME_TAC THENL
   [ASM_MESON_TAC[CPERM]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c:num->int`; `(g:int->int) x`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(num#num)#bool->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M:(num#num)#bool->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `x = (f:int->int) (g x)` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; MATCH_MP_TAC FITS_ACT] THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `d:num->int` THEN DISCH_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[IN_IMAGE] THEN EXISTS_TAC `ACT r g d` THEN CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC ACT_ACT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[IMP_IMP]) THEN
  ASM_SIMP_TAC[ACT_RING] THEN MATCH_MP_TAC FITS_ACT THEN
  ASM_REWRITE_TAC[]);;

let CRITICAL_SUBSET = prove
 (`!C c. c IN CRITICAL C ==> c IN RING_COLOURINGS (RING_SIZE C) /\
                             ~(c IN RESTRICTIONS C (\u v. F))`,
  REWRITE_TAC[CRITICAL; MAX_CONSISTENT; IN_UNIONS; IN_ELIM_THM] THEN
  SET_TAC[]);;

let CONSISTENT_MAX = prove
 (`!r S. CONSISTENT r (MAX_CONSISTENT r S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MAX_CONSISTENT] THEN
  GEN_REWRITE_TAC I [CONSISTENT] THEN
  REWRITE_TAC[SUBSET; IN_UNIONS; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `c:num->int` THEN STRIP_TAC THEN
    UNDISCH_TAC `CONSISTENT r t` THEN REWRITE_TAC[CONSISTENT; SUBSET] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:num->int`; `x:int`] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o GEN_REWRITE_RULE I [CONSISTENT]) THEN
  DISCH_THEN(MP_TAC o SPECL [`c:num->int`; `x:int`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(num#num)#bool->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M:(num#num)#bool->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `d:num->int` THEN DISCH_TAC THEN
  EXISTS_TAC `t:(num->int)->bool` THEN ASM_SIMP_TAC[] THEN
  ASM_REWRITE_TAC[]);;

let CRITICAL_KOK = prove
 (`!C. KOK (RING_SIZE C) (CRITICAL C)`,
  GEN_TAC THEN REWRITE_TAC[KOK] THEN CONJ_TAC THENL
   [REWRITE_TAC[CRITICAL; CONSISTENT_MAX]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[CRITICAL; MAX_CONSISTENT; IN_UNIONS; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:(num->int)->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `IMAGE (ACT (RING_SIZE C) f) K` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[CONSISTENT_ACT]; ASM_MESON_TAC[IN_IMAGE]] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_DIFF] THEN
  X_GEN_TAC `d:num->int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `d IN RING_COLOURINGS (RING_SIZE C) /\
                ~(d IN RESTRICTIONS C (\u v. F))`
  STRIP_ASSUME_TAC THENL [ASM SET_TAC[]; ASM_SIMP_TAC[ACT_RING]] THEN
  DISCH_TAC THEN MP_TAC(SPEC `f:int->int` CPERM_INVERSE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `g:int->int`;
                `ACT (RING_SIZE C) f d`] RESTRICTIONS_ACT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ACT (RING_SIZE C) g (ACT (RING_SIZE C) f d) = d`
    (fun th -> ASM_REWRITE_TAC[th]) THEN
  MATCH_MP_TAC ACT_ACT THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* What the two tables should satisfy, and what the check then gives.        *)
(* ------------------------------------------------------------------------- *)

let SOUND = new_definition
 `SOUND C T0 m <=>
    !d. VALIDCOL T0 m d
        ==> RCOL (RING_SIZE C) d IN RESTRICTIONS C (\u v. F)`;;

let COMPLETE = new_definition
 `COMPLETE C T0 m <=>
    !c. c IN RESTRICTIONS C (EDGE_SET (THICK C))
        ==> ?f d. CPERM f /\ VALIDCOL T0 m d /\
                  RCOL (RING_SIZE C) d = ACT (RING_SIZE C) f c`;;

let REDUCED = new_definition
 `REDUCED C <=> if THICK C = [] then D_REDUCIBLE C
                else LENGTH (THICK C) <= 4 /\ CONTRACT C (THICK C)`;;

let CHECKED_REDUCED = prove
 (`!C D x.
     CHECKED D x /\ D x = RING_SIZE C /\ 0 < RING_SIZE C /\
     SOUND C (\i. D ((x + 2) + i)) (D (x + 1)) /\
     (THICK C = [] ==> D (x + D (x + 1) + 2) = 0) /\
     (~(THICK C = [])
      ==> LENGTH (THICK C) <= 4 /\
          SPARSE (FREE C) (OUTER C) (EDGE_SET (THICK C)) /\
          COMPLETE C (\i. D ((x + 2) + D (x + 1) + 1 + i))
                     (D (x + D (x + 1) + 2)))
     ==> REDUCED C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CHECKED] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o SPEC `CRITICAL C`)
    STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[CRITICAL_KOK] THEN ANTS_TAC THENL
   [X_GEN_TAC `d:num->num` THEN DISCH_TAC THEN REWRITE_TAC[INDICES] THEN
    DISCH_THEN(X_CHOOSE_THEN `c:num->int` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `RCOL (RING_SIZE C) d IN RESTRICTIONS C (\u v. F)`
    ASSUME_TAC THENL [ASM_MESON_TAC[SOUND]; ALL_TAC] THEN
    MP_TAC(SPECL [`RING_SIZE C`; `c:num->int`; `RCOL (RING_SIZE C) d`]
      IDX_EQ) THEN
    ASM_REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[CRITICAL_SUBSET]; ALL_TAC] THEN
      UNDISCH_TAC `RCOL (RING_SIZE C) d IN RESTRICTIONS C (\u v. F)` THEN
      SIMP_TAC[RESTRICTIONS; IN_ELIM_THM];
      ASM_MESON_TAC[CRITICAL_KOK; KOK; CRITICAL_SUBSET]]; ALL_TAC] THEN
  REWRITE_TAC[VERDICT; REDUCED] THEN
  ASM_CASES_TAC `CRITICAL C = {}` THENL
   [DISCH_THEN(K ALL_TAC) THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[D_REDUCIBLE; CONTRACT; INTER_EMPTY] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(!k. ~INDICES (RING_SIZE C) (CRITICAL C) k)` ASSUME_TAC THENL
   [REWRITE_TAC[INDICES] THEN ASM_MESON_TAC[MEMBER_NOT_EMPTY]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(THICK C = [])` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `~(THICK C = [])`)) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[CONTRACT; EXTENSION; IN_INTER;
                                 NOT_IN_EMPTY] THEN
  X_GEN_TAC `c:num->int` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:num->int` o
    GEN_REWRITE_RULE I [COMPLETE]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:num->num` o check (fun th ->
    can (find_term ((=) `VALIDCOL`)) (concl th) &&
    is_forall (concl th))) THEN
  ASM_REWRITE_TAC[INDICES] THEN
  EXISTS_TAC `ACT (RING_SIZE C) f c` THEN REWRITE_TAC[] THEN
  ASM_MESON_TAC[CRITICAL_KOK; KOK]);;

(* ------------------------------------------------------------------------- *)
(* The infinite region of a free completion is the ring.                     *)
(* ------------------------------------------------------------------------- *)

let OUTER_RING = prove
 (`!C u v. FREE_OK C /\ (u,v) IN OUTER C
           ==> ?i. i < RING_SIZE C /\ u = i + 1 /\ v = RING_NEXT C i`,
  GEN_TAC THEN ONCE_REWRITE_TAC[TAUT `p /\ q ==> r <=> q ==> p ==> r`] THEN
  REWRITE_TAC[OUTER; REGION; IN_ELIM_THM; IN_UNIV] THEN
  SUBGOAL_THEN `FREE_OK C ==> !k. ?i. i < RING_SIZE C /\
     FPOW (FACE (FREE C)) k (1,2) = (i + 1,RING_NEXT C i)` MP_TAC THENL
   [ALL_TAC; MESON_TAC[PAIR_EQ]] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `2 <= RING_SIZE C` ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_OK; RING_SIZE]; ALL_TAC] THEN
  INDUCT_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[FPOW; RING_NEXT; PAIR_EQ] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `if i + 1 = RING_SIZE C then 0 else i + 1` THEN
  CONJ_TAC THENL [COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[FPOW; FACE; NEXT_FREE] THEN
  SUBGOAL_THEN `1 <= RING_NEXT C i /\ RING_NEXT C i <= RING_SIZE C /\
                RING_PRED (RING_SIZE C) (RING_NEXT C i) = i + 1 /\
                RING_NEXT C i = (if i + 1 = RING_SIZE C then 0 else i + 1) + 1`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RING_NEXT; RING_PRED] THEN COND_CASES_TAC THEN
    REPEAT CONJ_TAC THEN TRY COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `RING_NEXT C i`]
    FREE_OK_RING) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  SUBST1_TAC(SYM(ASSUME `RING_NEXT C i =
    (if i + 1 = RING_SIZE C then 0 else i + 1) + 1`)) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
  REWRITE_TAC[RING_NEXT_SUCC] THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[RING_NEXT_SUCC]);;

let RING_PRED_OUTER = prove
 (`!C u v. FREE_OK C /\ 1 <= v /\ v <= RING_SIZE C /\
           u = RING_PRED (RING_SIZE C) v
           ==> (u,v) IN OUTER C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `u - 1 < RING_SIZE C /\ u - 1 + 1 = u /\
                RING_NEXT C (u - 1) = v` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [FREE_OK]) THEN
    REWRITE_TAC[GSYM RING_SIZE] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[RING_PRED; RING_NEXT] THEN
    ASM_CASES_TAC `v = 1` THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY COND_CASES_TAC THEN ASM_ARITH_TAC;
    ASM_MESON_TAC[FREE_OK_THM]]);;

(* the infinite region is closed under FACE, so all three darts of a finite  *)
(* triangle are outside                                                      *)

let OUTER_FACE = prove
 (`!C u v w. (u,v) IN OUTER C /\ NEXT_IN (ROW C v) u = w
             ==> (v,w) IN OUTER C`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OUTER; REGION; IN_ELIM_THM; IN_UNIV] THEN
  STRIP_TAC THEN EXISTS_TAC `SUC k` THEN
  REWRITE_TAC[FPOW] THEN FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    can (find_term ((=) `FACE:(num->bool)#(num->num->bool)#(num->num->num)
                              ->num#num->num#num`)) (concl th))) THEN
  ASM_REWRITE_TAC[FACE; NEXT_FREE]);;

let OUTER_ROTATE = prove
 (`!C u v w. TRI (FREE C) u v w /\ ~((u,v) IN OUTER C)
             ==> ~((v,w) IN OUTER C) /\ ~((w,u) IN OUTER C)`,
  REWRITE_TAC[TRI; NEXT_FREE] THEN MESON_TAC[OUTER_FACE]);;

(* ------------------------------------------------------------------------- *)
(* The first table: the number of the edge u v is ix u v.                    *)
(* ------------------------------------------------------------------------- *)

let LINKED = new_definition
 `LINKED T0 a b <=>
    a < b /\ (?q. q < 4 /\ BYT (T0 (a:num)) q = b) \/
    b < a /\ (?q. q < 4 /\ BYT (T0 b) q = a)`;;

let CM_INJ = prove
 (`!x y. ISCOL x /\ ISCOL y /\ CM x = CM y ==> x = y`,
  REWRITE_TAC[ISCOL] THEN REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN
  ASM_REWRITE_TAC[CM] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

let LINKED_DIFFER = prove
 (`!T0 m d a b. VALIDCOL T0 m d /\ m <= 61 /\ LINKED T0 a b /\ a < m /\ b < m
                ==> ~(CM (d a) = CM (d b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LINKED] THEN STRIP_TAC THENL
   [SUBGOAL_THEN `ALLOWED T0 m d a (d(a:num)) /\ ISCOL (d a) /\ ISCOL (d b)`
    MP_TAC THENL [ASM_MESON_TAC[VALIDCOL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(a + 1 = m)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[ALLOWED]];
    SUBGOAL_THEN `ALLOWED T0 m d b (d(b:num)) /\ ISCOL (d b) /\ ISCOL (d a)`
    MP_TAC THENL [ASM_MESON_TAC[VALIDCOL]; ALL_TAC] THEN
    SUBGOAL_THEN `~(b + 1 = m)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[ALLOWED]]] THEN
  STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:num`) THEN ASM_REWRITE_TAC[CONF] THENL
   [SUBGOAL_THEN `~(b = 127) /\ b < 64` (fun th -> REWRITE_TAC[th]);
    SUBGOAL_THEN `~(a = 127) /\ a < 64` (fun th -> REWRITE_TAC[th])] THEN
  (CONJ_TAC ORELSE ASM_MESON_TAC[CM_INJ]) THEN ASM_ARITH_TAC);;

(* two edges next to each other at a vertex, not in the infinite region      *)

let SOUND_CORNER = prove
 (`!C T0 m ix d.
     FREE_OK C /\ m <= 61 /\
     (!u v. MEM v (ROW C u) ==> ix u v < m /\ ix u v = ix v u) /\
     (!v u. MEM u (ROW C v)
            ==> v <= RING_SIZE C /\ u = RING_PRED (RING_SIZE C) v \/
                LINKED T0 (ix v u) (ix v (NEXT_IN (ROW C v) u))) /\
     VALIDCOL T0 m d
     ==> !v u w. MEM u (ROW C v) /\ NEXT_IN (ROW C v) u = w /\
                 MEM w (ROW C v) /\ ~((u,v) IN OUTER C)
                 ==> ~(CM (d (ix v u)) = CM (d (ix v w)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "lt") (CONJUNCTS_THEN2
      (LABEL_TAC "link") ASSUME_TAC)))) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC LINKED_DIFFER THEN
  MAP_EVERY EXISTS_TAC [`T0:num->num`; `m:num`] THEN
  USE_THEN "lt" (fun th -> MAP_EVERY
    (fun t -> ASSUME_TAC(CONJUNCT1(MATCH_MP th (ASSUME t))))
    [`MEM u (ROW C v)`; `MEM w (ROW C v)`]) THEN
  ASM_REWRITE_TAC[] THEN
  USE_THEN "link" (fun th -> DISJ_CASES_TAC
    (MATCH_MP th (ASSUME `MEM u (ROW C v)`))) THENL
   [SUBGOAL_THEN `(u,v) IN OUTER C` (fun th -> ASM_MESON_TAC[th]) THEN
    MATCH_MP_TAC RING_PRED_OUTER THEN
    UNDISCH_TAC `MEM u (ROW C v)` THEN
    DISCH_THEN(ASSUME_TAC o MATCH_MP MEM_ROW) THEN ASM_REWRITE_TAC[];
    POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[]]);;

let SOUND_LOCAL = prove
 (`!C T0 m ix.
     FREE_OK C /\ m <= 61 /\
     (!u v. MEM v (ROW C u) ==> ix u v < m /\ ix u v = ix v u) /\
     (!i. i < RING_SIZE C ==> ix (i + 1) (RING_NEXT C i) = i) /\
     (!v u. MEM u (ROW C v)
            ==> v <= RING_SIZE C /\ u = RING_PRED (RING_SIZE C) v \/
                LINKED T0 (ix v u) (ix v (NEXT_IN (ROW C v) u)))
     ==> SOUND C T0 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SOUND] THEN
  X_GEN_TAC `d:num->num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x. x < m ==> COLOUR (CM (d x))` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[CM; COLOUR] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < RING_SIZE C ==> MEM (RING_NEXT C i) (ROW C (i + 1))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ADJ_FREE] THEN
    ASM_MESON_TAC[FREE_OK_THM]; ALL_TAC] THEN
  REWRITE_TAC[RESTRICTIONS; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[RING_COLOUR; RCOL] THEN X_GEN_TAC `i:num` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `\u v. CM (d ((ix:num->num->num) u v))` THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[RCOL] THEN ASM_SIMP_TAC[]] THEN
  REWRITE_TAC[TRICOLOURING_MODULO; ADJ_FREE] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[TRI; ADJ_FREE; NEXT_FREE] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `T0:num->num`;
    `m:num`; `ix:num->num->num`; `d:num->num`] SOUND_CORNER) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `~((v,w) IN OUTER C) /\ ~((w,u) IN OUTER C)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC OUTER_ROTATE THEN ASM_REWRITE_TAC[TRI; ADJ_FREE; NEXT_FREE];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `ix u v = (ix:num->num->num) v u /\ ix v w = ix w v /\
                ix w u = ix u w` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM u (ROW C v) /\ MEM v (ROW C w) /\ MEM w (ROW C u)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FREE_OK_EDGE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`v:num`; `u:num`; `w:num`]) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`w:num`; `v:num`; `u:num`]) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:num`; `w:num`; `v:num`]) THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The second table: the edge with number j is e1 j, e2 j.  Entry b of row j *)
(* comes from a finite triangle u v w with the edges j and b (or b - 64) at  *)
(* v, where the third edge is thick iff 64 <= b.                             *)
(* ------------------------------------------------------------------------- *)

let SAME_EDGE = new_definition
 `SAME_EDGE (e1:num->num) (e2:num->num) j u v <=>
    e1 j = u /\ e2 j = v \/ e1 j = v /\ e2 j = u`;;

let FINITE_TRI = new_definition
 `FINITE_TRI C u v w <=>
    (RING_SIZE C < u \/ RING_SIZE C < v \/ RING_SIZE C < w) /\
    MEM v (ROW C u) /\ MEM w (ROW C v) /\ MEM u (ROW C w) /\
    NEXT_IN (ROW C v) u = w /\ NEXT_IN (ROW C w) v = u /\
    NEXT_IN (ROW C u) w = v`;;

let ENTRY = new_definition
 `ENTRY C X e1 e2 j b <=>
    ?u v w. FINITE_TRI C u v w /\
      if b < 64
      then ~X u v /\ ~X v w /\ ~X w u /\
           (SAME_EDGE e1 e2 j u v /\ SAME_EDGE e1 e2 b v w \/
            SAME_EDGE e1 e2 b u v /\ SAME_EDGE e1 e2 j v w)
      else X w u /\
           (SAME_EDGE e1 e2 j u v /\ SAME_EDGE e1 e2 (b - 64) v w \/
            SAME_EDGE e1 e2 (b - 64) u v /\ SAME_EDGE e1 e2 j v w)`;;

let FINITE_TRI_THM = prove
 (`!C u v w. FREE_OK C /\ FINITE_TRI C u v w
     ==> TRI (FREE C) u v w /\ TRI (FREE C) w u v /\
         ~((u,v) IN OUTER C) /\ ~((w,u) IN OUTER C)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FINITE_TRI] THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `TRI (FREE C) u v w` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[TRI; ADJ_FREE; NEXT_FREE]; ALL_TAC] THEN
  SUBGOAL_THEN `~((u,v) IN OUTER C)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `(v,w) IN OUTER C` ASSUME_TAC THENL
     [ASM_MESON_TAC[OUTER_FACE]; ALL_TAC] THEN
    SUBGOAL_THEN `!x y. (x,y) IN OUTER C ==> x <= RING_SIZE C /\
                                             y <= RING_SIZE C`
    MP_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `x:num`; `y:num`]
        OUTER_RING) THEN
      ASM_REWRITE_TAC[RING_NEXT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `2 <= RING_SIZE C` ASSUME_TAC THENL
       [ASM_MESON_TAC[FREE_OK; RING_SIZE]; ALL_TAC] THEN
      COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[NOT_LE]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[TRI; ADJ_FREE; NEXT_FREE];
    ASM_MESON_TAC[OUTER_ROTATE]]);;

let CODE = new_definition
 `CODE (x:int) = if x = &0 then 1 else if x = &1 then 2 else 4`;;

let CODE_THM = prove
 (`!x. COLOUR x ==> ISCOL (CODE x) /\ CM (CODE x) = x`,
  REWRITE_TAC[FORALL_COLOUR; CODE; ISCOL; CM] THEN
  CONV_TAC INT_REDUCE_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC INT_REDUCE_CONV);;

(* a permutation for the colours of the last two edges *)

let CPERM_TWO = prove
 (`!a b. COLOUR a /\ COLOUR b
         ==> ?f. CPERM f /\ f a = &0 /\ (f b = &0 \/ f b = &1)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `b:int = a` THENL
   [EXISTS_TAC `SH a` THEN ASM_SIMP_TAC[CPERM_SH; SH_SELF];
    ASM_MESON_TAC[CPERM_PAIR]]);;

let ENTRY_COLOURS = prove
 (`!C X k m e1 e2 f h b j u v w.
     FREE_OK C /\ TRICOLOURING_MODULO (FREE C) (OUTER C) X k /\
     FINITE_TRI C u v w /\ CPERM f /\
     (!j. j < m ==> COLOUR (h j)) /\
     (!u v. MEM v (ROW C u) ==> k u v = k v u) /\
     (!j u v. SAME_EDGE e1 e2 j u v /\ MEM v (ROW C u) ==> h j = k u v) /\
     j < m /\ (if b < 64 then b < m else b < m + 64)
     ==> (if b < 64
          then ~X u v /\ ~X v w /\ ~X w u /\
               (SAME_EDGE e1 e2 j u v /\ SAME_EDGE e1 e2 b v w \/
                SAME_EDGE e1 e2 b u v /\ SAME_EDGE e1 e2 j v w)
          else X w u /\
               (SAME_EDGE e1 e2 j u v /\ SAME_EDGE e1 e2 (b - 64) v w \/
                SAME_EDGE e1 e2 (b - 64) u v /\ SAME_EDGE e1 e2 j v w))
     ==> (if b < 64 then ~(CODE (f (h j)) = CODE (f (h b)))
          else CODE (f (h j)) = CODE (f (h (b - 64))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`; `v:num`;
                `w:num`] FINITE_TRI_THM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `MEM v (ROW C u) /\ MEM w (ROW C v)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_TRI]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [TRICOLOURING_MODULO]) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`u:num`; `v:num`; `w:num`] th) THEN
                       MP_TAC(SPECL [`w:num`; `u:num`; `v:num`] th)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN DISCH_TAC THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [ALL_TAC;
    STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_MESON_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~((h:num->int) j = h b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; DISCH_THEN(MP_TAC o AP_TERM `CM`)] THEN
  ASM_MESON_TAC[CODE_THM; CPERM]);;

let COMPLETE_LOCAL = prove
 (`!C T0 m e1 e2.
     FREE_OK C /\ 2 <= m /\ m <= 61 /\ RING_SIZE C <= m /\
     (!j. j < m ==> MEM (e2 j) (ROW C (e1 j)) /\
                    ~EDGE_SET (THICK C) (e1 j) (e2 j)) /\
     (!i. i < RING_SIZE C ==> SAME_EDGE e1 e2 i (i + 1) (RING_NEXT C i)) /\
     (!j q. j + 1 < m /\ q < 4
            ==> BYT (T0 j) q = 127 \/
                (if BYT (T0 j) q < 64 then BYT (T0 j) q < m
                 else BYT (T0 j) q < m + 64) /\
                ENTRY C (EDGE_SET (THICK C)) e1 e2 j (BYT (T0 j) q))
     ==> COMPLETE C T0 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLETE; RESTRICTIONS; IN_ELIM_THM] THEN
  X_GEN_TAC `c:num->int` THEN STRIP_TAC THEN
  ABBREV_TAC `X = EDGE_SET (THICK C)` THEN
  SUBGOAL_THEN `!u v. MEM v (ROW C u) ==> k u v = (k:num->num->int) v u`
  ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[TRICOLOURING_MODULO; ADJ_FREE]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `h = \j:num. (k:num->num->int) (e1 j) (e2 j)` THEN
  SUBGOAL_THEN `!j. j < m ==> COLOUR (h j)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "h" THEN
    RULE_ASSUM_TAC(REWRITE_RULE[TRICOLOURING_MODULO; ADJ_FREE]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j u v. SAME_EDGE e1 e2 j u v /\ MEM v (ROW C u)
            ==> h j = (k:num->num->int) u v`
  ASSUME_TAC THENL
   [REWRITE_TAC[SAME_EDGE] THEN EXPAND_TAC "h" THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?f. CPERM f /\ f (h (m - 1)) = &0 /\
                    (f (h (m - 2)) = &0 \/ f (h (m - 2)) = &1)`
  STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC CPERM_TWO THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC; ALL_TAC; ALL_TAC] THEN
  (MAP_EVERY EXISTS_TAC [`f:int->int`; `\j:num. CODE (f (h j:int))`] THEN
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `!j. j < m ==> COLOUR (f (h j:int))` ASSUME_TAC THENL
    [ASM_MESON_TAC[CPERM]; ALL_TAC] THEN
   CONJ_TAC THENL
    [ALL_TAC;
     REWRITE_TAC[RCOL; ACT; FUN_EQ_THM] THEN X_GEN_TAC `i:num` THEN
     COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
     SUBGOAL_THEN `i:num < m` ASSUME_TAC THENL
      [ASM_MESON_TAC[LTE_TRANS]; ASM_SIMP_TAC[CODE_THM]] THEN
     AP_TERM_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
     ASM_SIMP_TAC[] THEN REWRITE_TAC[GSYM ADJ_FREE] THEN
     ASM_MESON_TAC[FREE_OK_THM]] THEN
   REWRITE_TAC[VALIDCOL] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
   ASM_SIMP_TAC[CODE_THM; ALLOWED] THEN COND_CASES_TAC THENL
    [SUBGOAL_THEN `j = m - 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     ASM_REWRITE_TAC[CODE]; ALL_TAC] THEN
   SUBGOAL_THEN `j + 1 < m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
   CONJ_TAC THENL
    [ALL_TAC;
     DISCH_TAC THEN
     SUBGOAL_THEN `j = m - 2` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
     ASM_REWRITE_TAC[CODE] THEN CONV_TAC INT_REDUCE_CONV THEN
     CONV_TAC NUM_REDUCE_CONV] THEN
   X_GEN_TAC `q:num` THEN DISCH_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `q:num`] o check (fun th ->
     can (find_term ((=) `ENTRY`)) (concl th))) THEN
   ASM_REWRITE_TAC[] THEN SPEC_TAC(`BYT (T0 (j:num)) q`,`b:num`) THEN
   X_GEN_TAC `b:num` THEN REWRITE_TAC[CONF] THEN
   ASM_CASES_TAC `b = 127` THEN ASM_REWRITE_TAC[] THEN
   REWRITE_TAC[ENTRY] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (X_CHOOSE_THEN `u:num` (X_CHOOSE_THEN `v:num` (X_CHOOSE_THEN `w:num`
       (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
   MATCH_MP_TAC ENTRY_COLOURS THEN
   MAP_EVERY EXISTS_TAC [`C:num#(num#num)list#(num list)list`;
     `k:num->num->int`; `m:num`] THEN
   REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

(* ------------------------------------------------------------------------- *)
(* The contract is sparse.                                                   *)
(* ------------------------------------------------------------------------- *)

let THICK_OK = new_definition
 `THICK_OK C a b <=>
    MEM b (ROW C a) /\ (RING_SIZE C < a \/ RING_SIZE C < b) /\
    ?w. NEXT_IN (ROW C b) a = w /\ ~EDGE_SET (THICK C) b w /\
        ~EDGE_SET (THICK C) w a`;;

let SPARSE_LOCAL = prove
 (`!C. FREE_OK C /\
       ALL (\(a,b). THICK_OK C a b /\ THICK_OK C b a) (THICK C)
       ==> SPARSE (FREE C) (OUTER C) (EDGE_SET (THICK C))`,
  GEN_TAC THEN REWRITE_TAC[GSYM ALL_MEM; FORALL_PAIR_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a b. EDGE_SET (THICK C) a b ==> THICK_OK C a b`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[EDGE_SET] THEN STRIP_TAC THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!a b. EDGE_SET (THICK C) a b ==> EDGE_SET (THICK C) b a`
  ASSUME_TAC THENL [REWRITE_TAC[EDGE_SET] THEN MESON_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[THICK_OK]) THEN
  SUBGOAL_THEN `!x y. (x,y) IN OUTER C ==> x <= RING_SIZE C /\
                                           y <= RING_SIZE C`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `x:num`; `y:num`]
      OUTER_RING) THEN
    ASM_REWRITE_TAC[RING_NEXT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 <= RING_SIZE C` ASSUME_TAC THENL
     [ASM_MESON_TAC[FREE_OK; RING_SIZE]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SPARSE; ADJ_FREE; TRI; NEXT_FREE] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[NOT_LE]; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Lists as functions; the four bytes of a row.                              *)
(* ------------------------------------------------------------------------- *)

let SUF = new_definition
 `SUF (f:num->num) k l <=> !i. i < LENGTH l ==> f (k + i) = EL i l`;;

let SUF_CONS = prove
 (`!f k x l. SUF f k (CONS x l) <=> f k = x /\ SUF f (k + 1) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUF; LENGTH] THEN EQ_TAC THENL
   [DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
      REWRITE_TAC[EL; HD; ADD_CLAUSES; LT_0];
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
      ASM_REWRITE_TAC[EL; TL; LT_SUC;
        ARITH_RULE `k + SUC i = (k + 1) + i`]];
    STRIP_TAC THEN INDUCT_TAC THEN ASM_REWRITE_TAC[EL; HD; TL; ADD_CLAUSES;
      LT_SUC] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `i:num` th) THEN
      ASM_REWRITE_TAC[ARITH_RULE `(k + 1) + i = SUC (k + i)`] THEN
      NO_TAC)]);;

let SUF_APPEND = prove
 (`!f l1 l2 k. SUF f k (APPEND l1 l2) <=>
               SUF f k l1 /\ SUF f (k + LENGTH l1) l2`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[APPEND; SUF_CONS; LENGTH; ADD_CLAUSES] THENL
   [REWRITE_TAC[SUF; LENGTH; LT]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `(k + 1) + n = SUC (k + n)`; CONJ_ASSOC]);;

let SUF_SHIFT = prove
 (`!f k l. SUF f k l <=> SUF (\i. f (k + i)) 0 l`,
  REWRITE_TAC[SUF; ADD_CLAUSES]);;

let SUF_EL = prove
 (`!l. SUF (\i. EL i l) 0 l`,
  REWRITE_TAC[SUF; ADD_CLAUSES]);;

let FOUR_BYTES = prove
 (`!b0 b1 b2 b3. b0 < 256 /\ b1 < 256 /\ b2 < 256 /\ b3 < 256
     ==> BYT (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) 0 = b0 /\
         BYT (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) 1 = b1 /\
         BYT (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) 2 = b2 /\
         BYT (b0 + 256 * (b1 + 256 * (b2 + 256 * b3))) 3 = b3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[BYT] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[DIV_1; ARITH_RULE `65536 = 256 * 256 /\
                                 16777216 = 256 * 256 * 256`] THEN
  REWRITE_TAC[GSYM DIV_DIV] THEN
  SUBGOAL_THEN `!b x. b < 256 ==> (b + 256 * x) DIV 256 = x /\
                                  (b + 256 * x) MOD 256 = b`
   (fun th -> ASM_SIMP_TAC[th]) THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ; MATCH_MP_TAC MOD_UNIQ] THENL
     [EXISTS_TAC `b:num`; EXISTS_TAC `x:num`] THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[MOD_LT]]);;

(* ------------------------------------------------------------------------- *)
(* The data of one configuration and of a list of them.                      *)
(* ------------------------------------------------------------------------- *)

let CONF_OK = new_definition
 `CONF_OK C l1 l2 <=>
    0 < RING_SIZE C /\ RING_SIZE C <= 14 /\ RING_SIZE C <= LENGTH l1 /\
    (!T0. SUF T0 0 l1 ==> TABOK T0 (LENGTH l1) /\ SOUND C T0 (LENGTH l1)) /\
    (if THICK C = [] then l2 = []
     else LENGTH (THICK C) <= 4 /\
          SPARSE (FREE C) (OUTER C) (EDGE_SET (THICK C)) /\
          RING_SIZE C <= LENGTH l2 /\
          !T0. SUF T0 0 l2
               ==> TABOK T0 (LENGTH l2) /\ COMPLETE C T0 (LENGTH l2))`;;

let DATA = define
 `(DATA [] l <=> l = [0]) /\
  (DATA (CONS C Cs) l <=>
     ?l1 l2 l'. CONF_OK C l1 l2 /\ DATA Cs l' /\
       l = CONS (RING_SIZE C) (CONS (LENGTH l1) (APPEND l1
             (CONS (LENGTH l2) (APPEND l2 l')))))`;;

let DATA_LENGTH = prove
 (`!Cs l. DATA Cs l ==> 0 < LENGTH l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[DATA] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[LENGTH; LT_0]);;

let DATA_ONE = prove
 (`!C l1 l2 l' D x.
     CONF_OK C l1 l2 /\ 0 < LENGTH l' /\
     SUF D x (CONS (RING_SIZE C) (CONS (LENGTH l1) (APPEND l1
                (CONS (LENGTH l2) (APPEND l2 l'))))) /\
     x + LENGTH (CONS (RING_SIZE C) (CONS (LENGTH l1) (APPEND l1
                (CONS (LENGTH l2) (APPEND l2 l'))))) <= 100000
     ==> CONFAT D x /\ SUF D (NEXTCF D x) l' /\
         NEXTCF D x + LENGTH l' <= 100000 /\
         (CHECKED D x ==> REDUCED C)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUF_CONS; SUF_APPEND; LENGTH;
    LENGTH_APPEND] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CONF_OK]) THEN
  ABBREV_TAC `m1 = LENGTH (l1:num list)` THEN
  ABBREV_TAC `m2 = LENGTH (l2:num list)` THEN
  SUBGOAL_THEN `D (x + 1) = m1 /\ D (x + m1 + 2) = m2 /\
                NEXTCF D x = x + m1 + 3 + m2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NEXTCF] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `x + m1 + 2 = ((x + 1) + 1) + m1` SUBST1_TAC THENL
     [ARITH_TAC; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `SUF (\i. D ((x + 2) + i)) 0 l1 /\
                SUF (\i. D ((x + 2) + m1 + 1 + i)) 0 l2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `SUF D ((x + 1) + 1) l1`;
      UNDISCH_TAC `SUF D ((((x + 1) + 1) + m1) + 1) l2`] THEN
    GEN_REWRITE_TAC LAND_CONV [SUF_SHIFT] THEN MATCH_MP_TAC EQ_IMP THEN
    AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
    ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\i. (D:num->num) ((x + 2) + i)` o
    check (fun th -> can (find_term ((=) `SOUND`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[CONFAT] THEN ASM_REWRITE_TAC[TABLE_AT] THEN
  SUBGOAL_THEN
   `(~(m2 = 0) ==> ~(THICK C = [])) /\
    (THICK C = [] ==> m2 = 0) /\
    (~(THICK C = [])
     ==> LENGTH (THICK C) <= 4 /\
         SPARSE (FREE C) (OUTER C) (EDGE_SET (THICK C)) /\
         RING_SIZE C <= m2 /\
         TABOK (\i. D ((x + 2) + m1 + 1 + i)) m2 /\
         COMPLETE C (\i. D ((x + 2) + m1 + 1 + i)) m2)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `THICK C = []` THEN ASM_REWRITE_TAC[] THENL
     [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      UNDISCH_TAC `LENGTH ([]:num list) = m2` THEN REWRITE_TAC[LENGTH] THEN
      MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC
        `\i. (D:num->num) ((x + 2) + m1 + 1 + i)` o check (fun th ->
          can (find_term ((=) `COMPLETE`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    UNDISCH_TAC `0 < LENGTH (l':num list)` THEN
    UNDISCH_TAC `x + SUC (SUC (m1 + SUC (m2 + LENGTH (l':num list))))
                 <= 100000` THEN ARITH_TAC;
    DISCH_TAC THEN REWRITE_TAC[ARITH_RULE `(x + m1 + 3) + i =
                                           (x + 2) + m1 + 1 + i`] THEN
    REPEAT CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_ARITH_TAC];
    UNDISCH_TAC `SUF D (((((x + 1) + 1) + m1) + 1) + m2) l'` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC;
    ASM_ARITH_TAC;
    DISCH_TAC THEN MATCH_MP_TAC CHECKED_REDUCED THEN
    MAP_EVERY EXISTS_TAC [`D:num->num`; `x:num`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let DATA_CHAIN = prove
 (`!Cs l D x.
     DATA Cs l /\ SUF D x l /\ x + LENGTH l <= 100000
     ==> ?a. CHAIN D x a /\
             ((!y. MEM y a ==> CHECKED D y) ==> ALL REDUCED Cs)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[DATA] THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `[]:num list` THEN
    REWRITE_TAC[CHAIN; MEM; ALL] THEN
    UNDISCH_TAC `SUF D x l` THEN ASM_REWRITE_TAC[SUF_CONS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPECL [`h:num#(num#num)list#(num list)list`; `l1:num list`;
    `l2:num list`; `l':num list`; `D:num->num`; `x:num`] DATA_ONE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[DATA_LENGTH]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l':num list`; `D:num->num`;
    `NEXTCF D x`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:num list`
    STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `CONS (x:num) a` THEN ASM_REWRITE_TAC[CHAIN; MEM; ALL] THEN
  ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The conditions in a form for checking them by a few inferences for each   *)
(* pair of neighbours and each entry of the tables.  In table 1 the numbers  *)
(* of the edges are given by lists y next to the rows (from index 1), in     *)
(* table 2 by the list es of the edges.                                      *)
(* ------------------------------------------------------------------------- *)

let NUMAT = define
 `(NUMAT (u:num) [] (l:num list) = 0) /\
  (NUMAT u (CONS v t) l = if v = u then HD l else NUMAT u t (TL l))`;;

let IX = new_definition `IX C y v u = NUMAT u (ROW C v) (EL v y)`;;

let ALLROWS = define
 `(ALLROWS (P:num->num->bool) k [] <=> T) /\
  (ALLROWS P k (CONS l t) <=> ALL (P k) l /\ ALLROWS P (k + 1) t)`;;

let ALLI = define
 `(ALLI (P:num->num->bool) k [] <=> T) /\
  (ALLI P k (CONS w t) <=> (!q. q < 4 ==> P k (BYT w q)) /\
                           ALLI P (k + 1) t)`;;

let DART1 = new_definition
 `DART1 C T0 m y v u <=>
    IX C y v u < m /\ IX C y u v = IX C y v u /\
    (v <= RING_SIZE C /\ u = RING_PRED (RING_SIZE C) v \/
     LINKED T0 (IX C y v u) (IX C y v (NEXT_IN (ROW C v) u)))`;;

let RINGIX = new_definition
 `RINGIX C y n <=>
    !i. i < n ==> IX C y (i + 1) (RING_SUCC (RING_SIZE C) (i + 1)) = i`;;

let EB = new_definition
 `EB m j b <=> b = 127 \/ j < b /\ b < m \/ j + 64 < b /\ b < m + 64`;;

let XX = new_definition `XX C u v <=> EDGE_SET (THICK C) u v`;;

let SE = new_definition
 `SE es j u v <=> SAME_EDGE (\j. FST (EL j es)) (\j. SND (EL j es)) j u v`;;

let ENT = new_definition
 `ENT C es j b <=> ENTRY C (EDGE_SET (THICK C)) (\j. FST (EL j es))
                     (\j. SND (EL j es)) j b`;;

let EB2 = new_definition
 `EB2 C es m j b <=> b = 127 \/ EB m j b /\ ENT C es j b`;;

let ES = new_definition
 `ES C e <=> MEM (SND e) (ROW C (FST e)) /\ ~XX C (FST e) (SND e)`;;

let RINGSE = new_definition
 `RINGSE C es n <=>
    !i. i < n ==> SE es i (i + 1) (RING_SUCC (RING_SIZE C) (i + 1))`;;

(* the four bytes of a row, and an entry of a row *)

let BYTS = new_definition
 `BYTS w b0 b1 b2 b3 <=> BYT w 0 = b0 /\ BYT w 1 = b1 /\
                         BYT w 2 = b2 /\ BYT w 3 = b3`;;

let EN = new_definition
 `EN T0 (j:num) b <=> ?q. q < 4 /\ BYT (T0 j) q = b`;;

let ALLROWS_EL = prove
 (`!P l k. ALLROWS P k l ==> !i. i < LENGTH l ==> ALL (P (k + i)) (EL i l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ALLROWS; LENGTH; LT] THEN
  GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM LT] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[EL; HD; TL; ADD_CLAUSES; LT_SUC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `(k + 1) + i = SUC (k + i)`] THEN MESON_TAC[]);;

let ALLROWS_ROW = prove
 (`!C P v u. ALLROWS P 1 (ROWS C) /\ MEM u (ROW C v) ==> P v u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1 <= v /\ v <= LENGTH (ROWS C)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[MEM_ROW]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v - 1` o MATCH_MP ALLROWS_EL) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= v ==> 1 + v - 1 = v`; GSYM ALL_MEM] THEN
  DISCH_THEN MATCH_MP_TAC THEN UNDISCH_TAC `MEM u (ROW C v)` THEN
  ASM_REWRITE_TAC[ROW]);;

let ALLI_EL = prove
 (`!P f l k. ALLI P k l /\ SUF f k l
             ==> !i q. i < LENGTH l /\ q < 4
                       ==> P (k + i) (BYT (f (k + i)) q)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH; CONJUNCT1 LT];
    REWRITE_TAC[ALLI; LENGTH; SUF_CONS]] THEN
  X_GEN_TAC `k:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN INDUCT_TAC THENL
   [ASM_SIMP_TAC[ADD_CLAUSES];
    ASM_REWRITE_TAC[LT_SUC; ARITH_RULE `k + SUC i = (k + 1) + i`]]);;

let TABOK_EVAL = prove
 (`!T0 l m. LENGTH l = m /\ 2 <= m /\ m <= 61 /\ SUF T0 0 l /\
            ALLI (EB m) 0 l ==> TABOK T0 m`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TABOK] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`EB m`; `T0:num->num`; `l:num list`; `0`] ALLI_EL) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; EB] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let SOUND_EVAL = prove
 (`!C T0 m y.
     FREE_OK C /\ m <= 61 /\ RINGIX C y (RING_SIZE C) /\
     ALLROWS (DART1 C T0 m y) 1 (ROWS C)
     ==> SOUND C T0 m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SOUND_LOCAL THEN
  EXISTS_TAC `IX C y` THEN ASM_REWRITE_TAC[RING_NEXT_SUCC] THEN
  SUBGOAL_THEN `!v u. MEM u (ROW C v) ==> DART1 C T0 m y v u` MP_TAC THENL
   [ASM_MESON_TAC[ALLROWS_ROW]; REWRITE_TAC[DART1] THEN DISCH_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[RINGIX]) THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]);;

let EB2_EB = prove
 (`!C es m l k. ALLI (EB2 C es m) k l ==> ALLI (EB m) k l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_SIMP_TAC[ALLI] THEN REWRITE_TAC[EB2] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `BYT h q = 127` THENL
   [ASM_REWRITE_TAC[EB]; ASM_MESON_TAC[]]);;

let COMPLETE_EVAL = prove
 (`!C T0 l m es.
     FREE_OK C /\ LENGTH l = m /\ LENGTH es = m /\ 2 <= m /\ m <= 61 /\
     RING_SIZE C <= m /\ SUF T0 0 l /\ RINGSE C es (RING_SIZE C) /\
     ALL (ES C) es /\ ALLI (EB2 C es m) 0 l
     ==> TABOK T0 m /\ COMPLETE C T0 m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC TABOK_EVAL THEN EXISTS_TAC `l:num list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[EB2_EB]; ALL_TAC] THEN
  MATCH_MP_TAC COMPLETE_LOCAL THEN
  MAP_EVERY EXISTS_TAC [`\j. FST (EL j (es:(num#num)list))`;
                        `\j. SND (EL j (es:(num#num)list))`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    UNDISCH_TAC `ALL (ES C) es` THEN REWRITE_TAC[GSYM ALL_EL] THEN
    DISCH_THEN(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[ES; XX];
    RULE_ASSUM_TAC(REWRITE_RULE[RINGSE; SE; GSYM RING_NEXT_SUCC]) THEN
    ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`EB2 C es m`; `T0:num->num`; `l:num list`; `0`]
      ALLI_EL) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN
    DISCH_THEN(MP_TAC o SPECL [`j:num`; `q:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`BYT (T0 (j:num)) q`,`b:num`) THEN GEN_TAC THEN
    REWRITE_TAC[EB2; EB; ENT] THEN
    ASM_CASES_TAC `b = 127` THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC]);;

(* the inferences *)

let tb_three th =
  let a,th = CONJ_PAIR th in let b,c = CONJ_PAIR th in a,b,c;;
let tb_four th =
  let a,th = CONJ_PAIR th in let b,c,d = tb_three th in a,b,c,d;;

let tb_row,tb_ring_size,tb_thick,tb_rows = (tb_four o prove)
 (`(C = (r,X,x) ==> m + 1 = v ==> (m < LENGTH (x:(num list)list) <=> T)
    ==> EL m x = l ==> ROW C v = l) /\
   (C = (r,X,x:(num list)list) ==> RING_SIZE C = r) /\
   (C = (r,X,x:(num list)list) ==> THICK C = X) /\
   (C = (r,X,x:(num list)list) ==> ROWS C = x)`,
  REWRITE_TAC[RING_SIZE; THICK] THEN CONJ_TAC THENL
   [ALL_TAC; SIMP_TAC[ROWS]] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ROW; ROWS; ADD_SUB; ARITH_RULE `1 <= m + 1 /\
    (m + 1 <= n <=> m < n)`] THEN SIMP_TAC[]);;

let tb_mem1,tb_mem2 = (CONJ_PAIR o prove)
 (`(MEM (u:num) (CONS u t)) /\ (MEM u t ==> MEM u (CONS v t))`,
  SIMP_TAC[MEM]);;

let tb_mem = prove
 (`ROW C v = l ==> MEM u l ==> MEM u (ROW C v)`,SIMP_TAC[]);;

let tb_next = prove
 (`ROW C v = CONS h t ==> NEXT_FROM h (CONS h t) u = w
   ==> NEXT_IN (ROW C v) u = w`,
  SIMP_TAC[NEXT_IN; HD]);;

let tb_look1,tb_look2 = (CONJ_PAIR o prove)
 (`(NUMAT u (CONS u t) (CONS a l) = a) /\
   ((v = u <=> F) ==> NUMAT u t l = a ==> NUMAT u (CONS v t) (CONS b l) = a)`,
  SIMP_TAC[NUMAT; HD; TL]);;

let tb_ix = prove
 (`ROW C v = l ==> EL v y = n ==> NUMAT u l n = a ==> IX C y v u = a`,
  SIMP_TAC[IX]);;

let tb_en = (CONJUNCTS o prove)
 (`(T0 j = w ==> BYTS w b0 b1 b2 b3 ==> EN T0 j b0) /\
   (T0 j = w ==> BYTS w b0 b1 b2 b3 ==> EN T0 j b1) /\
   (T0 j = w ==> BYTS w b0 b1 b2 b3 ==> EN T0 j b2) /\
   (T0 j = w ==> BYTS w b0 b1 b2 b3 ==> EN T0 j b3)`,
  REWRITE_TAC[BYTS; EN] THEN REPEAT STRIP_TAC THENL
   [EXISTS_TAC `0`; EXISTS_TAC `1`; EXISTS_TAC `2`; EXISTS_TAC `3`] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let tb_link1,tb_link2 = (CONJ_PAIR o prove)
 (`((a < b <=> T) ==> EN T0 a b ==> LINKED T0 a b) /\
   ((b < a <=> T) ==> EN T0 b a ==> LINKED T0 a b)`,
  SIMP_TAC[LINKED; EN]);;

let tb_dart = prove
 (`NEXT_IN (ROW C v) u = w ==> IX C y v u = a ==> IX C y u v = a ==>
   IX C y v w = b ==> (a < m <=> T) ==> LINKED T0 a b ==>
   ALL (DART1 C T0 m y v) t ==> ALL (DART1 C T0 m y v) (CONS u t)`,
  SIMP_TAC[ALL; DART1]);;

let tb_wrap = prove
 (`RING_SIZE C = r ==> (v <= r <=> T) ==> RING_PRED r v = u ==>
   IX C y v u = a ==> IX C y u v = a ==> (a < m <=> T) ==>
   ALL (DART1 C T0 m y v) t ==> ALL (DART1 C T0 m y v) (CONS u t)`,
  SIMP_TAC[ALL; DART1]);;

let tb_all_nil,tb_allrows_nil,tb_allrows,tb_alli_nil = (tb_four o prove)
 (`ALL (P:B->bool) [] /\ ALLROWS Q k [] /\
   (ALL (Q k) l ==> k + 1 = n ==> ALLROWS Q n t ==> ALLROWS Q k (CONS l t)) /\
   ALLI Q k []`,
  REWRITE_TAC[ALL; ALLROWS; ALLI] THEN SIMP_TAC[]);;

let tb_alli = prove
 (`BYTS w b0 b1 b2 b3 ==> Q k b0 ==> Q k b1 ==> Q k b2 ==> Q k b3 ==>
   k + 1 = n ==> ALLI Q n t ==> ALLI Q k (CONS w t)`,
  REWRITE_TAC[BYTS; ALLI] THEN REPEAT STRIP_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC o MATCH_MP
    (ARITH_RULE `q < 4 ==> q = 0 \/ q = 1 \/ q = 2 \/ q = 3`)) THEN
  ASM_REWRITE_TAC[]);;

let tb_ringix0,tb_ringix,tb_ringse0,tb_ringse = (tb_four o prove)
 (`RINGIX C y 0 /\
   (RINGIX C y i ==> i + 1 = n ==> RING_SIZE C = r ==> RING_SUCC r n = s ==>
    IX C y n s = i ==> RINGIX C y n) /\
   RINGSE C es 0 /\
   (RINGSE C es i ==> i + 1 = n ==> RING_SIZE C = r ==> RING_SUCC r n = s ==>
    SE es i n s ==> RINGSE C es n)`,
  REWRITE_TAC[RINGIX; RINGSE; CONJUNCT1 LT] THEN CONJ_TAC THEN DISCH_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REPEAT DISCH_TAC THEN
  X_GEN_TAC `k:num` THEN
  REWRITE_TAC[ARITH_RULE `k < i + 1 <=> k = i \/ k < i`] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let tb_eb127,tb_eb1,tb_eb2 = (tb_three o prove)
 (`EB m j 127 /\
   ((j < b <=> T) ==> (b < m <=> T) ==> EB m j b) /\
   (c + 64 = b ==> (j < c <=> T) ==> (c < m <=> T) ==> EB m j b)`,
  REWRITE_TAC[EB] THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[] THEN ARITH_TAC);;

let tb_xx0,tb_xx1,tb_xx2,tb_xx3 = (tb_four o prove)
 (`(THICK C = X ==> (EDGE_SET X u v <=> b) ==> (XX C u v <=> b)) /\
   (EDGE_SET [] u v <=> F) /\
   ((u = p /\ v = q <=> F) ==> (u = q /\ v = p <=> F) ==>
    (EDGE_SET X u v <=> b) ==> (EDGE_SET (CONS (p,q) X) u v <=> b)) /\
   ((EDGE_SET (CONS (u,v) X) u v <=> T) /\
    (EDGE_SET (CONS (v,u) X) u v <=> T))`,
  REWRITE_TAC[XX; EDGE_SET; MEM; PAIR_EQ] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let tb_ne1,tb_ne2 = (CONJ_PAIR o prove)
 (`((u = p <=> F) ==> (u:num = p /\ v:num = q <=> F)) /\
   ((v = q <=> F) ==> (u:num = p /\ v:num = q <=> F))`,
  SIMP_TAC[]);;

let tb_se1,tb_se2 = (CONJ_PAIR o prove)
 (`(EL j es = (u,v) ==> SE es j u v) /\ (EL j es = (u,v) ==> SE es j v u)`,
  SIMP_TAC[SE; SAME_EDGE]);;

let tb_ft = (CONJUNCTS o prove)
 (`(RING_SIZE C = r ==> (r < u <=> T) ==>
    MEM v (ROW C u) ==> MEM w (ROW C v) ==> MEM u (ROW C w) ==>
    NEXT_IN (ROW C v) u = w ==> NEXT_IN (ROW C w) v = u ==>
    NEXT_IN (ROW C u) w = v ==> FINITE_TRI C u v w) /\
   (RING_SIZE C = r ==> (r < v <=> T) ==>
    MEM v (ROW C u) ==> MEM w (ROW C v) ==> MEM u (ROW C w) ==>
    NEXT_IN (ROW C v) u = w ==> NEXT_IN (ROW C w) v = u ==>
    NEXT_IN (ROW C u) w = v ==> FINITE_TRI C u v w) /\
   (RING_SIZE C = r ==> (r < w <=> T) ==>
    MEM v (ROW C u) ==> MEM w (ROW C v) ==> MEM u (ROW C w) ==>
    NEXT_IN (ROW C v) u = w ==> NEXT_IN (ROW C w) v = u ==>
    NEXT_IN (ROW C u) w = v ==> FINITE_TRI C u v w)`,
  SIMP_TAC[FINITE_TRI]);;

let tb_ent = (CONJUNCTS o prove)
 (`(FINITE_TRI C u v w ==> (XX C u v <=> F) ==> (XX C v w <=> F) ==>
    (XX C w u <=> F) ==> (b < 64 <=> T) ==> SE es j u v ==> SE es b v w ==>
    ENT C es j b) /\
   (FINITE_TRI C u v w ==> (XX C u v <=> F) ==> (XX C v w <=> F) ==>
    (XX C w u <=> F) ==> (b < 64 <=> T) ==> SE es b u v ==> SE es j v w ==>
    ENT C es j b) /\
   (FINITE_TRI C u v w ==> (XX C w u <=> T) ==> c + 64 = b ==>
    SE es j u v ==> SE es c v w ==> ENT C es j b) /\
   (FINITE_TRI C u v w ==> (XX C w u <=> T) ==> c + 64 = b ==>
    SE es c u v ==> SE es j v w ==> ENT C es j b)`,
  REWRITE_TAC[ENT; ENTRY; SE; XX] THEN REPEAT CONJ_TAC THEN
  REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:num`; `v:num`; `w:num`] THEN
  ASM_REWRITE_TAC[] THEN TRY(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  ASM_REWRITE_TAC[ARITH_RULE `~(c + 64 < 64)`; ADD_SUB]);;

let tb_ebb127,tb_ebb = (CONJ_PAIR o prove)
 (`EB2 C es m j 127 /\ (EB m j b ==> ENT C es j b ==> EB2 C es m j b)`,
  SIMP_TAC[EB2]);;

let tb_es = prove
 (`MEM v (ROW C u) ==> (XX C u v <=> F) ==> ALL (ES C) t
   ==> ALL (ES C) (CONS (u,v) t)`,
  SIMP_TAC[ALL; ES]);;

let tb_thick_ok = prove
 (`MEM b (ROW C a) ==> MEM a (ROW C b) ==> RING_SIZE C = r ==>
   (r < a <=> T) \/ (r < b <=> T) ==>
   NEXT_IN (ROW C b) a = w ==> (XX C b w <=> F) ==> (XX C w a <=> F) ==>
   NEXT_IN (ROW C a) b = z ==> (XX C a z <=> F) ==> (XX C z b <=> F) ==>
   ALL (\(a,b). THICK_OK C a b /\ THICK_OK C b a) t ==>
   ALL (\(a,b). THICK_OK C a b /\ THICK_OK C b a) (CONS (a,b) t)`,
  REWRITE_TAC[ALL; THICK_OK; XX] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let tb_length,tb_el0,tb_el = (tb_three o prove)
 (`(LENGTH (t:B list) = i ==> i + 1 = n ==> LENGTH (CONS h t) = n) /\
   EL 0 (CONS (h:B) t) = h /\
   (EL i t = (e:B) ==> i + 1 = n ==> EL n (CONS h t) = e)`,
  REWRITE_TAC[LENGTH; EL; HD; ADD1] THEN CONJ_TAC THEN
  REPEAT DISCH_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[GSYM ADD1; EL; TL]);;

let tb_suf1,tb_suf2 = (CONJ_PAIR o prove)
 (`(SUF T0 k (CONS w t) ==> T0 k = w) /\
   (SUF T0 k (CONS w t) ==> k + 1 = n ==> SUF T0 n t)`,
  SIMP_TAC[SUF_CONS] THEN MESON_TAC[]);;

let tb_bytes = prove
 (`(b0 < 256 <=> T) ==> (b1 < 256 <=> T) ==> (b2 < 256 <=> T) ==>
   (b3 < 256 <=> T) ==> b2 + 256 * b3 = x ==> b1 + 256 * x = y ==>
   b0 + 256 * y = w ==> BYTS w b0 b1 b2 b3`,
  REWRITE_TAC[] THEN REPLICATE_TAC 4 DISCH_TAC THEN
  REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN REWRITE_TAC[BYTS] THEN
  MATCH_MP_TAC FOUR_BYTES THEN ASM_REWRITE_TAC[]);;

let tb_conf1 = prove
 (`FREE_OK C ==> RING_SIZE C = r ==> ROWS C = x ==> LENGTH l = m ==>
   2 <= m /\ m <= 61 ==> ALLI (EB m) 0 l ==> RINGIX C y r ==>
   (SUF T0 0 l ==> ALLROWS (DART1 C T0 m y) 1 x)
   ==> SUF T0 0 l ==> TABOK T0 (LENGTH l) /\ SOUND C T0 (LENGTH l)`,
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC TABOK_EVAL THEN EXISTS_TAC `l:num list` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SOUND_EVAL THEN EXISTS_TAC `y:(num list)list` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

let tb_conf2 = prove
 (`FREE_OK C ==> RING_SIZE C = r ==> LENGTH l = m ==>
   LENGTH es = m ==> 2 <= m /\ m <= 61 ==> r <= m ==>
   ALLI (EB2 C es m) 0 l ==> RINGSE C es r ==> ALL (ES C) es
   ==> !T0. SUF T0 0 l ==> TABOK T0 (LENGTH l) /\ COMPLETE C T0 (LENGTH l)`,
  REPEAT DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPLETE_EVAL THEN
  MAP_EVERY EXISTS_TAC [`l:num list`; `es:(num#num)list`] THEN
  ASM_REWRITE_TAC[]);;

let tb_done1,tb_done2 = (CONJ_PAIR o prove)
 (`(RING_SIZE C = r ==> 0 < r /\ r <= 14 /\ r <= m ==> LENGTH l1 = m ==>
    (!T0. SUF T0 0 l1 ==> TABOK T0 (LENGTH l1) /\ SOUND C T0 (LENGTH l1)) ==>
    THICK C = [] ==> CONF_OK C l1 []) /\
   (RING_SIZE C = r ==> 0 < r /\ r <= 14 /\ r <= m ==> LENGTH l1 = m ==>
    (!T0. SUF T0 0 l1 ==> TABOK T0 (LENGTH l1) /\ SOUND C T0 (LENGTH l1)) ==>
    THICK C = CONS e X ==> LENGTH (CONS e X) <= 4 ==> r <= n ==>
    FREE_OK C ==>
    ALL (\(a,b). THICK_OK C a b /\ THICK_OK C b a) (CONS e X) ==>
    LENGTH l2 = n ==>
    (!T0. SUF T0 0 l2 ==> TABOK T0 (LENGTH l2) /\ COMPLETE C T0 (LENGTH l2))
    ==> CONF_OK C l1 l2)`,
  CONJ_TAC THEN REPEAT DISCH_TAC THEN REWRITE_TAC[CONF_OK] THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `C:num#(num#num)list#(num list)list` SPARSE_LOCAL) THEN
  ASM_REWRITE_TAC[NOT_CONS_NIL] THEN SIMP_TAC[] THEN ASM_MESON_TAC[]);;

type_invention_error := false;;
