(* ========================================================================= *)
(* The tables of constraints in the data of the program are right: the       *)
(* colourings of the first table of a configuration are tri-colourings of    *)
(* its free completion, and all tri-colourings modulo the contract are among *)
(* those of the second one (up to a permutation of the colours).  With what  *)
(* the program has checked this gives (3.2) for the configuration.           *)
(* ========================================================================= *)

needs "verify.ml";;
needs "rsst_good.ml";;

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
  SUBGOAL_THEN
   `!v u w. MEM u (ROW C v) /\ NEXT_IN (ROW C v) u = w /\ MEM w (ROW C v) /\
            ~((u,v) IN OUTER C)
            ==> ~(CM (d (ix v u)) = CM (d ((ix:num->num->num) v w)))`
  (LABEL_TAC "corner") THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (SUBST1_TAC o SYM) STRIP_ASSUME_TAC)) THEN
    MATCH_MP_TAC LINKED_DIFFER THEN
    MAP_EVERY EXISTS_TAC [`T0:num->num`; `m:num`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v':num`; `u':num`] o check (fun th ->
      can (find_term ((=) `LINKED`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC
      ACCEPT_TAC) THEN
    SUBGOAL_THEN `(u',v') IN OUTER C` MP_TAC THENL
     [ALL_TAC; ASM_REWRITE_TAC[]] THEN
    MATCH_MP_TAC RING_PRED_OUTER THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[MEM_ROW]; ALL_TAC] THEN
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
   [USE_THEN "corner" (MP_TAC o SPECL [`v:num`; `u:num`; `w:num`]) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "corner" (MP_TAC o SPECL [`w:num`; `v:num`; `u:num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    USE_THEN "corner" (MP_TAC o SPECL [`u:num`; `w:num`; `v:num`]) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;
