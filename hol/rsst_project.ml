(* ========================================================================= *)
(* RSST (3.3): a projection of the free completion.  The map around a vertex *)
(* of K is determined by the degree and by the neighbours in K (GAPS), and   *)
(* these maps agree at the vertices of the ring.                             *)
(* ========================================================================= *)

needs "rsst_rigid.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Two cycles of the same size.                                              *)
(* ------------------------------------------------------------------------- *)

let CYCLE_INJ2 = prove
 (`!(f:B->B) s x y. CYCLE f s /\ FINITE s /\ x IN s /\ y IN s /\ f x = f y
                    ==> x = y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->B`; `s:B->bool`] CYCLE_INJ) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CYCLE]) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let CYCLE_ENUM = prove
 (`!(f:B->B) s a. CYCLE f s /\ FINITE s /\ a IN s
     ==> 0 < CARD s /\ FPOW f (CARD s) a = a /\
         (!y. y IN s ==> ?k. k < CARD s /\ FPOW f k a = y) /\
         (!i j. i < CARD s /\ j < CARD s /\ FPOW f i a = FPOW f j a
                ==> i = j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->B`; `s:B->bool`; `a:B`] ORBIT_PERIOD) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[CYCLE; CYCLE_INJ2]; ALL_TAC] THEN
  SUBGOAL_THEN `{FPOW (f:B->B) k a | k | k IN (:num)} = s` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNIV] THEN X_GEN_TAC `y:B` THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `k:num` SUBST1_TAC) THEN
      SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC FPOW_IN THEN
      ASM_MESON_TAC[CYCLE]; ASM_MESON_TAC[CYCLE]]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:num` STRIP_ASSUME_TAC) THEN
  SUBST1_TAC(ASSUME `CARD (s:B->bool) = p`) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:B` THEN
    SUBGOAL_THEN `y IN s <=> y IN IMAGE (\k. FPOW (f:B->B) k a) {k | k < p}`
    SUBST1_TAC THENL
     [AP_TERM_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\k. FPOW (f:B->B) k a`; `{k:num | k < p}`]
    CARD_IMAGE_EQ_INJ) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  SUBGOAL_THEN `CARD (IMAGE (\k. FPOW (f:B->B) k a) {k | k < p}) = p`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (free_in `IMAGE:(num->B)->(num->bool)
    ->B->bool` o concl)) THEN FIRST_ASSUM ACCEPT_TAC);;

let CYCLE_ISO = prove
 (`!(f:B->B) s (f':C->C) s' a a'.
     CYCLE f s /\ CYCLE f' s' /\ FINITE s /\ FINITE s' /\ CARD s = CARD s' /\
     a IN s /\ a' IN s'
     ==> ?p. p a = a' /\ (!x. x IN s ==> p x IN s' /\ p (f x) = f' (p x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. FPOW f' k (a':C) IN s'` ASSUME_TAC THENL
   [MATCH_MP_TAC FPOW_IN THEN ASM_MESON_TAC[CYCLE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:B->B`; `s:B->bool`; `a:B`] CYCLE_ENUM) THEN
  MP_TAC(ISPECL [`f':C->C`; `s':C->bool`; `a':C`] CYCLE_ENUM) THEN
  ASM_REWRITE_TAC[] THEN ABBREV_TAC `n = CARD (s':C->bool)` THEN
  STRIP_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `\x. FPOW f' (@k. k < n /\ FPOW (f:B->B) k a = x) (a':C)` THEN
  SUBGOAL_THEN
   `!k. k < n ==> (@j. j < n /\ FPOW (f:B->B) j a = FPOW f k a) = k`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SELECT_UNIQUE THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[] THEN EQ_TAC THENL
     [STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    can (find_term ((=) `(=):num->num->bool`)) (concl th) &&
    not (can (find_term is_select) (concl th))))) THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[FPOW]; ALL_TAC] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?k. k < n /\ FPOW (f:B->B) k a = x`
   (X_CHOOSE_THEN `k:num` (CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)))
  THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[GSYM(CONJUNCT2 FPOW)] THEN
  ASM_CASES_TAC `SUC k < n` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `SUC k = n` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN ASM_SIMP_TAC[FPOW]);;

(* a map that respects the cycles is one to one and onto *)

let CYCLE_MAP = prove
 (`!(f:B->B) s (f':C->C) s' p.
     CYCLE f s /\ CYCLE f' s' /\ FINITE s /\ FINITE s' /\ CARD s = CARD s' /\
     ~(s = {}) /\ (!x. x IN s ==> p x IN s' /\ p (f x) = f' (p x))
     ==> (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y) /\
         (!y. y IN s' ==> ?x. x IN s /\ p x = y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `IMAGE (p:B->C) s = s'` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CYCLE_CLOSED] o
      check (free_in `f':C->C` o concl)) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    ASM_REWRITE_TAC[IMAGE_EQ_EMPTY; SUBSET; FORALL_IN_IMAGE] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN DISCH_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `(f:B->B) x` THEN ASM_MESON_TAC[CYCLE]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM SET_TAC[]] THEN
  MP_TAC(ISPECL [`p:B->C`; `s:B->bool`] CARD_IMAGE_EQ_INJ) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Extending a map from the elements of J.                                   *)
(* ------------------------------------------------------------------------- *)

let EXTEND_1 = prove
 (`!J (f:B->B) s (f':C->C) s' q a.
     CYCLE f s /\ CYCLE f' s' /\ FINITE s /\ FINITE s' /\ CARD s = CARD s' /\
     a IN s /\ a IN J /\ (!x. x IN s /\ x IN J ==> q x IN s') /\
     (!x. x IN s /\ x IN J /\ f x IN J ==> f' (q x) = q (f x)) /\
     (!x. x IN s /\ x IN J ==> x = a \/ f x IN J)
     ==> ?p. (!x. x IN s /\ x IN J ==> p x = q x) /\
             (!x. x IN s ==> p x IN s' /\ p (f x) = f' (p x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->B`; `s:B->bool`; `f':C->C`; `s':C->bool`; `a:B`;
    `(q:B->C) a`] CYCLE_ISO) THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:B->C` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!k x. x IN s /\ x IN J /\ FPOW (f:B->B) k x = a
                      ==> (p:B->C) x = q x` ASSUME_TAC THENL
   [INDUCT_TAC THENL [REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[FPOW_SUC] THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:B = a` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) x IN J /\ f x IN s` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[CYCLE]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPECL [`f':C->C`; `s':C->bool`] CYCLE_INJ2) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ASM_MESON_TAC[CYCLE]]);;

let RUN = new_definition
 `RUN (f:B->B) J a x <=>
    ?k. FPOW f k x = a /\ !j. j <= k ==> FPOW f j x IN J`;;

let RUN_THMS = prove
 (`!(f:B->B) J a.
     (a IN J ==> RUN f J a a) /\
     (!x. x IN J /\ RUN f J a (f x) ==> RUN f J a x) /\
     (!x. RUN f J a x ==> x IN J /\ (x = a \/ RUN f J a (f x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RUN] THEN REPEAT CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `0` THEN
    ASM_SIMP_TAC[FPOW; LE];
    X_GEN_TAC `x:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
      (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `SUC k` THEN ASM_REWRITE_TAC[FPOW_SUC] THEN
    INDUCT_TAC THEN ASM_REWRITE_TAC[FPOW_SUC; LE_SUC; LE_0] THEN
    ASM_REWRITE_TAC[FPOW];
    X_GEN_TAC `x:B` THEN DISCH_THEN(X_CHOOSE_THEN `k:num`
      STRIP_ASSUME_TAC) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[LE_0; FPOW]; ALL_TAC] THEN
    ASM_CASES_TAC `k = 0` THENL
     [ASM_MESON_TAC[FPOW]; DISJ2_TAC] THEN
    SUBGOAL_THEN `?m. k = SUC m` (CHOOSE_THEN SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[num_CASES]; ALL_TAC] THEN
    EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[GSYM FPOW_SUC] THEN
    ASM_SIMP_TAC[LE_SUC]]);;

let RUN_CASES = prove
 (`!(f:B->B) s J a b.
     CYCLE f s /\ a IN s /\ a IN J /\ b IN J /\
     (!x. x IN s /\ x IN J ==> x = a \/ x = b \/ f x IN J)
     ==> !x. x IN s /\ x IN J ==> RUN f J a x \/ RUN f J b x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k x. x IN s /\ x IN J /\ FPOW (f:B->B) k x = a
                      ==> RUN f J a x \/ RUN f J b x` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[FPOW] THEN ASM_MESON_TAC[RUN_THMS]; ALL_TAC] THEN
    REWRITE_TAC[FPOW_SUC] THEN X_GEN_TAC `y:B` THEN STRIP_TAC THEN
    ASM_CASES_TAC `y:B = a` THENL [ASM_MESON_TAC[RUN_THMS]; ALL_TAC] THEN
    ASM_CASES_TAC `y:B = b` THENL [ASM_MESON_TAC[RUN_THMS]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:B->B) y IN J /\ f y IN s` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[CYCLE]; ALL_TAC] THEN
    SUBGOAL_THEN `RUN f J a ((f:B->B) y) \/ RUN f J b (f y)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ASM_MESON_TAC[RUN_THMS]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[CYCLE]]);;

(* the run that begins after the gap f b ends at a *)

let RUN_OTHER = prove
 (`!(f:B->B) s J a b.
     CYCLE f s /\ a IN s /\ a IN J /\ b IN s /\ b IN J /\
     ~(f a IN J) /\ ~(f b IN J) /\ ~(f a = f b) /\ f (f b) IN J /\
     (!x. x IN s /\ x IN J ==> x = a \/ x = b \/ f x IN J)
     ==> RUN f J a (f (f b))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[TAUT `p <=> ~p ==> F`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `!x. x IN s ==> (f:B->B) x IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLE]; ALL_TAC] THEN
  SUBGOAL_THEN `RUN f J b ((f:B->B) (f b))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:B->B`; `s:B->bool`; `J:B->bool`; `a:B`; `b:B`]
      RUN_CASES) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `(f:B->B) (f b)`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->B) b INSERT {x | x IN s /\ RUN f J b x} = s` MP_TAC
  THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CYCLE_CLOSED]) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[NOT_INSERT_EMPTY; SUBSET; IN_INSERT; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `x:B = b` THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_MESON_TAC[RUN_THMS];
    REWRITE_TAC[EXTENSION; IN_INSERT; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `(f:B->B) a`) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[RUN_THMS]]);;

let NOT_CROSSED = prove
 (`!(f:B->B) s (f':C->C) s' p J a b.
     CYCLE f s /\ CYCLE f' s' /\ a IN s /\ a IN J /\ b IN s /\ b IN J /\
     ~(f a IN J) /\ ~(f b IN J) /\ ~(f a = f b) /\ f (f b) IN J /\
     (!x. x IN s /\ x IN J ==> x = a \/ x = b \/ f x IN J) /\
     (!x. x IN s ==> p x IN s') /\
     (!x y. x IN s /\ y IN s /\ p x = p y ==> x = y) /\
     (!x. x IN s /\ x IN J ==> p (f x) = f' (p x))
     ==> ~(f' (p (f a)) = p (f (f b)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. x IN s ==> (f:B->B) x IN s` ASSUME_TAC THENL
   [ASM_MESON_TAC[CYCLE]; ALL_TAC] THEN
  SUBGOAL_THEN `RUN f J a ((f:B->B) (f b))` ASSUME_TAC THENL
   [MATCH_MP_TAC RUN_OTHER THEN EXISTS_TAC `s:B->bool` THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (p:B->C) (f a INSERT {x | x IN s /\ RUN f J a x}) = s'`
  MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CYCLE_CLOSED] o
      check (free_in `f':C->C` o concl)) THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
    REWRITE_TAC[IMAGE_EQ_EMPTY; NOT_INSERT_EMPTY; SUBSET; FORALL_IN_IMAGE;
                IN_INSERT; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN REWRITE_TAC[IN_IMAGE; IN_INSERT; IN_ELIM_THM] THEN
    STRIP_TAC THENL
     [EXISTS_TAC `(f:B->B) (f b)` THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `(f:B->B) x` THEN
    SUBGOAL_THEN `(x:B) IN J` ASSUME_TAC THENL
     [ASM_MESON_TAC[RUN_THMS]; ASM_SIMP_TAC[]] THEN
    ASM_MESON_TAC[RUN_THMS];
    REWRITE_TAC[EXTENSION] THEN
    DISCH_THEN(MP_TAC o SPEC `(p:B->C) (f(b:B))`) THEN
    ASM_SIMP_TAC[IN_IMAGE; IN_INSERT; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `x:B` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    ASM_MESON_TAC[RUN_THMS]]);;

let EXTEND_2 = prove
 (`!J (f:B->B) s (f':C->C) s' q a b.
     CYCLE f s /\ CYCLE f' s' /\ FINITE s /\ FINITE s' /\ CARD s = CARD s' /\
     a IN s /\ a IN J /\ b IN s /\ b IN J /\ ~(a = b) /\
     ~(f a IN J) /\ ~(f b IN J) /\
     (!x. x IN s ==> x IN J \/ x = f a \/ x = f b) /\
     (!x. x IN s /\ x IN J ==> x = a \/ x = b \/ f x IN J) /\
     (!x. x IN s /\ x IN J ==> q x IN s') /\
     (!x y. x IN s /\ x IN J /\ y IN s /\ y IN J /\ q x = q y ==> x = y) /\
     (!x. x IN s /\ x IN J /\ f x IN J ==> f' (q x) = q (f x)) /\
     (!y. y IN s /\ y IN J ==> ~(f' (q a) = q y) /\ ~(f' (q b) = q y))
     ==> ?p. (!x. x IN s /\ x IN J ==> p x = q x) /\
             (!x. x IN s ==> p x IN s' /\ p (f x) = f' (p x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!x. x IN s ==> (f:B->B) x IN s) /\
                (!x. x IN s' ==> (f':C->C) x IN s')`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[CYCLE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN s /\ y IN s /\ (f:B->B) x = f y ==> x = y`
  ASSUME_TAC THENL [ASM_MESON_TAC[CYCLE_INJ2]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. x IN s' /\ y IN s' /\ (f':C->C) x = f' y ==> x = y`
  ASSUME_TAC THENL [ASM_MESON_TAC[CYCLE_INJ2]; ALL_TAC] THEN
  SUBGOAL_THEN `~((f:B->B) a = f b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->B) (f a) IN J /\ f (f b) IN J` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!c. c IN s /\ ~((f:B->B) c IN J) /\ (c = a \/ c = b)
                      ==> f (f c) IN J`
     (fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_REWRITE_TAC[]) THEN
    X_GEN_TAC `c:B` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN ASSUME_TAC)) THEN
    SUBGOAL_THEN `~((f:B->B) c = a) /\ ~(f c = b)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `~((f:B->B) (f c) = f a) /\ ~(f (f c) = f b)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN DISCH_TAC THENL
       [UNDISCH_TAC `~((f:B->B) c = a)`; UNDISCH_TAC `~((f:B->B) c = b)`] THEN
      REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `f (f c) IN J \/ f (f c) = (f:B->B) a \/ f (f c) = f b`
    MP_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  ABBREV_TAC `p = \x. if x = (f:B->B) a then f' (q a) else
                      if x = f b then (f':C->C) (q b) else q x` THEN
  SUBGOAL_THEN `(p:B->C) (f a) = f' (q a) /\ p (f b) = f' (q b) /\
                (!x. x IN J ==> p x = q x)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:B. x IN s ==> (p:B->C) x IN s'` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x IN J \/ x = (f:B->B) a \/ x = f b` MP_TAC THENL
     [ASM_SIMP_TAC[]; STRIP_TAC THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:B. x IN s /\ y IN s /\ (p:B->C) x = p y ==> x = y`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(x IN J \/ x = (f:B->B) a \/ x = f b) /\
                  (y IN J \/ y = f a \/ y = f b)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `(p:B->C) x = p y` THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN s' ==> ?x. x IN s /\ (p:B->C) x = y`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:B->bool`; `s':C->bool`; `p:B->C`]
      SURJECTIVE_IFF_INJECTIVE_GEN) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s /\ x IN J ==> (p:B->C) (f x) = f' (p x)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `x = a \/ x = b \/ (f:B->B) x IN J` MP_TAC THENL
     [ASM_SIMP_TAC[]; STRIP_TAC THEN ASM_SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `!c. c = a \/ c = b
    ==> (f':C->C) (p ((f:B->B) c)) = p (f (f a)) \/
        f' (p (f c)) = p (f (f b))` ASSUME_TAC THENL
   [X_GEN_TAC `c:B` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(c:B) IN s /\ ~((f:B->B) c IN J)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?z. z IN s /\ (p:B->C) z = f' (p ((f:B->B) c))`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `?w. w IN s /\ (f:B->B) w = z` STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC CYCLE_PRED THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~((w:B) IN J)` ASSUME_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `w = (f:B->B) c` (fun th -> ASM_MESON_TAC[th]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `w = (f:B->B) a \/ w = f b` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `!c d. (c = a /\ d = b \/ c = b /\ d = a)
    ==> ~((f':C->C) (p ((f:B->B) c)) = p (f (f d)))` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NOT_CROSSED THEN
    MAP_EVERY EXISTS_TAC [`s:B->bool`; `s':C->bool`; `J:B->bool`] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (is_disj o concl)) THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `p:B->C` THEN ASM_SIMP_TAC[] THEN
  X_GEN_TAC `x:B` THEN DISCH_TAC THEN
  SUBGOAL_THEN `x IN J \/ x = (f:B->B) a \/ x = f b` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  STRIP_TAC THENL
   [ASM_SIMP_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

let EXTEND = prove
 (`!R J (f:B->B) s (f':C->C) s' q.
     CYCLE f s /\ CYCLE f' s' /\ FINITE s /\ FINITE s' /\ CARD s = CARD s' /\
     3 <= CARD s /\ GAPS R J f s /\
     (!x. x IN s /\ x IN J ==> q x IN s') /\
     (!x y. x IN s /\ x IN J /\ y IN s /\ y IN J /\ q x = q y ==> x = y) /\
     (!x. x IN s /\ x IN J /\ f x IN J ==> f' (q x) = q (f x)) /\
     (!x y. x IN s /\ x IN J /\ y IN s /\ y IN J /\ f' (q x) = q y ==> R x y)
     ==> ?p. (!x. x IN s /\ x IN J ==> p x = q x) /\
             (!x. x IN s ==> p x IN s' /\ p (f x) = f' (p x))`,
  REPEAT GEN_TAC THEN
  REPLICATE_TAC 6 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `a:B` STRIP_ASSUME_TAC o
    GEN_REWRITE_RULE I [GAPS]) STRIP_ASSUME_TAC) THENL
   [MATCH_MP_TAC EXTEND_1 THEN EXISTS_TAC `a:B` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EXTEND_2 THEN MAP_EVERY EXISTS_TAC [`a:B`; `b:B`] THEN
    REPLICATE_TAC 17 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC])] THEN
  SUBGOAL_THEN `!c y. (c = a \/ c = b) /\ y IN s /\ y IN J /\
                      (f':C->C) (q c) = q (y:B) ==> F`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `c IN s /\ c IN J /\ (f:B->B) y = c` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f':C->C`; `s':C->bool`; `(q:B->C) c`; `(q:B->C) y`]
    CYCLE_TWO) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(MP_TAC o AP_TERM `CARD:(C->bool)->num`) THEN
  SUBGOAL_THEN `3 <= CARD (s':C->bool) /\
                CARD {(q:B->C) c,q y} <= 2` MP_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN ARITH_TAC;
    ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The projection, if f preserves the orientation.                           *)
(* ------------------------------------------------------------------------- *)

let TRIANGULAR = new_definition
 `TRIANGULAR (G:(A->bool)#(A->A->bool)#(A->A->A)) <=>
    ROTATION G /\ !u v. ADJ G u v ==> TRI G u v (NEXT G v u)`;;

let TRI_CYCLE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w. TRI G u v w <=> TRI G v w u`,
  REWRITE_TAC[TRI] THEN MESON_TAC[]);;

let TRIANGULAR_TRI = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     TRIANGULAR G /\ ADJ G u v /\ NEXT G v u = w ==> TRI G u v w`,
  REWRITE_TAC[TRIANGULAR] THEN MESON_TAC[]);;

let APPEARS_1 = new_definition
 `APPEARS_1 C (G:(A->bool)#(A->A->bool)#(A->A->A)) f <=>
    (!u v. u IN INNER C /\ v IN INNER C /\ f u = f v ==> u = v) /\
    (!u. u IN INNER C
         ==> f u IN VERT G /\ DEG G (f u) = LENGTH (ROW C u)) /\
    (!u v. u IN INNER C /\ v IN INNER C
           ==> (ADJ (FREE C) u v <=> ADJ G (f u) (f v))) /\
    (!u v w. u IN INNER C /\ v IN INNER C /\ w IN INNER C /\
             TRI (FREE C) u v w ==> TRI G (f u) (f v) (f w))`;;

let FREE_CASES = prove
 (`!C. MEM C GOOD
       ==> (!u. u IN INNER C ==> u IN VERT (FREE C) /\ ~(u IN RING C)) /\
           (!u v. ADJ (FREE C) u v
                  ==> ADJ (FREE C) v u /\
                      (u IN INNER C \/ u IN RING C) /\
                      (v IN INNER C \/ v IN RING C)) /\
           (!u v. ADJ (FREE C) u v /\ u IN RING C /\ v IN RING C
                  ==> v = RING_SUCC (RING_SIZE C) u \/
                      u = RING_SUCC (RING_SIZE C) v)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_FREE) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u. u IN VERT (FREE C) <=> u IN INNER C \/ u IN RING C`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_FREE_VERT; INNER; RING; IN_ELIM_THM] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[INNER; RING; IN_ELIM_THM] THEN ARITH_TAC;
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`; `v:num`]
      FREE_OK_EDGE) THEN
    ASM_SIMP_TAC[GOOD_FREE_OK; GSYM ADJ_FREE] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[RING; IN_ELIM_THM]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]]);;

let ROTATION_AT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u.
     ROTATION G ==> CYCLE (NEXT G u) {v | ADJ G u v} /\
                    FINITE {v | ADJ G u v}`,
  SIMP_TAC[ROTATION_FINITE_ADJ] THEN SIMP_TAC[ROTATION_CYCLE]);;

(* the map around a vertex of K *)

let AROUND_MAP = new_definition
 `AROUND_MAP C (G:(A->bool)#(A->A->bool)#(A->A->A)) f u p <=>
    (!x. ADJ (FREE C) u x /\ x IN INNER C ==> p x = f x) /\
    (!x. ADJ (FREE C) u x
         ==> ADJ G (f u) (p x) /\
             p (NEXT (FREE C) u x) = NEXT G (f u) (p x)) /\
    (!x y. ADJ (FREE C) u x /\ ADJ (FREE C) u y /\ p x = p y ==> x = y) /\
    (!y. ADJ G (f u) y ==> ?x. ADJ (FREE C) u x /\ p x = y)`;;

let AROUND = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f u.
     MEM C GOOD /\ TRIANGULAR G /\ APPEARS_1 C G f /\ u IN INNER C
     ==> ?p. AROUND_MAP C G f u p`,
  REWRITE_TAC[AROUND_MAP] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FREE_CASES) THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [TRIANGULAR]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [APPEARS_1]) THEN
  SUBGOAL_THEN `CYCLE (NEXT (FREE C) u) {v | ADJ (FREE C) u v} /\
                CYCLE (NEXT G (f u)) {v:A | ADJ G (f(u:num)) v} /\
                FINITE {v | ADJ (FREE C) u v} /\
                FINITE {v:A | ADJ G (f u) v} /\
                CARD {v | ADJ (FREE C) u v} = CARD {v:A | ADJ G (f u) v} /\
                3 <= CARD {v | ADJ (FREE C) u v}`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`FREE C`; `u:num`] ROTATION_AT) THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `(f:num->A) u`]
      ROTATION_AT) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:num` o check (fun th ->
      can (find_term ((=) `3`)) (concl th))) THEN
    SUBGOAL_THEN `DEG G ((f:num->A) u) = LENGTH (ROW C u)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `u IN VERT (FREE C)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[GSYM DEG] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ADJ (FREE C)`; `INNER C`; `NEXT (FREE C) u`;
    `{v | ADJ (FREE C) u v}`; `NEXT G ((f:num->A) u)`;
    `{v:A | ADJ G (f(u:num)) v}`; `f:num->A`] EXTEND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `x:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `TRI (FREE C) x u (NEXT (FREE C) u x)` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `TRI G (f x) (f u) ((f:num->A) (NEXT (FREE C) u x))`
      MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        SIMP_TAC[TRI]];
      MAP_EVERY X_GEN_TAC [`x:num`; `y:num`] THEN STRIP_TAC THEN
      SUBGOAL_THEN `TRI G (f x) (f u) ((f:num->A) y)` MP_TAC THENL
       [MATCH_MP_TAC TRIANGULAR_TRI THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[]; REWRITE_TAC[TRI] THEN ASM_MESON_TAC[ROTATION_ADJ]]];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `p:num->A` THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`NEXT (FREE C) u`;
    `{v | ADJ (FREE C) u v}`; `NEXT G ((f:num->A) u)`;
    `{v:A | ADJ G (f(u:num)) v}`; `p:num->A`] CYCLE_MAP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o
      AP_TERM `CARD:(num->bool)->num`) THEN
    ASM_REWRITE_TAC[CARD_CLAUSES] THEN ASM_ARITH_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* the maps around the vertices of K agree *)

let AGREE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f i y z p q.
     MEM C GOOD /\ TRIANGULAR G /\ AROUND_MAP C G f y p /\
     AROUND_MAP C G f z q /\ y IN INNER C /\ z IN INNER C /\
     ADJ (FREE C) i y /\ NEXT (FREE C) i y = z
     ==> p i = q i`,
  REWRITE_TAC[AROUND_MAP] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(!u v. ADJ (FREE C) u v ==> ADJ (FREE C) v u) /\
                ~(y IN RING C)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FREE_CASES) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `TRI (FREE C) y i z` MP_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN
    DISCH_THEN(MP_TAC o el 2 o CONJUNCTS) THEN
    DISCH_THEN(MP_TAC o SPECL [`y:num`; `i:num`]) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[TRI] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `ADJ (FREE C) y z /\ ADJ (FREE C) z i` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:num->A) z = f z /\ (q:num->A) y = f y`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:num->A) i = NEXT G (f y) (f(z:num))` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `NEXT G (f z) ((q:num->A) i) = f(y:num) /\ ADJ G (f z) (q i)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
    `(q:num->A) i`; `(f:num->A) z`; `(f:num->A) y`] TRIANGULAR_TRI) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[TRIANGULAR; ROTATION_ADJ]; ALL_TAC] THEN
  SIMP_TAC[TRI]);;

let AGREE_ALL = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f h i y.
     MEM C GOOD /\ TRIANGULAR G /\
     (!u. u IN INNER C ==> AROUND_MAP C G f u (h u)) /\
     i IN RING C /\ y IN INNER C /\ ADJ (FREE C) i y
     ==> h y i = h (NEXT (FREE C) i (RING_SUCC (RING_SIZE C) i)) i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!x. x IN RING C ==> ~(x IN INNER C)) /\
    (!x. ADJ (FREE C) i x /\ ~(x IN INNER C) ==> x IN RING C) /\
    (!x. ADJ (FREE C) i x /\ x IN RING C
         ==> x = RING_SUCC (RING_SIZE C) i \/ i = RING_SUCC (RING_SIZE C) x)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP FREE_CASES) THEN
    UNDISCH_TAC `i IN RING C` THEN MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `t = NEXT (FREE C) i (RING_SUCC (RING_SIZE C) i)` THEN
  SUBGOAL_THEN `t IN INNER C` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `{y | ADJ (FREE C) i y /\
                     (y IN INNER C ==> (h:num->num->A) y i = h t i)} =
                {y | ADJ (FREE C) i y}` MP_TAC THENL
   [ALL_TAC; ASM SET_TAC[]] THEN
  MP_TAC(ISPECL [`FREE C`; `i:num`] ROTATION_AT) THEN
  ASM_REWRITE_TAC[CYCLE_CLOSED; IN_ELIM_THM] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT1) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [SET_TAC[];
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
    EXISTS_TAC `RING_PRED (RING_SIZE C) i` THEN
    SUBGOAL_THEN `RING_PRED (RING_SIZE C) i IN RING C /\
                  ADJ (FREE C) i (RING_PRED (RING_SIZE C) i)` MP_TAC THENL
     [ASM_SIMP_TAC[]; STRIP_TAC THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `x:num` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    ASM_CASES_TAC `x IN INNER C` THENL
     [SUBGOAL_THEN `(h:num->num->A) x i = h t i` (SUBST1_TAC o SYM) THENL
       [ASM_SIMP_TAC[]; CONV_TAC SYM_CONV] THEN
      MATCH_MP_TAC AGREE THEN
      MAP_EVERY EXISTS_TAC [`C:num#(num#num)list#(num list)list`;
        `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `x:num`;
        `NEXT (FREE C) i x`] THEN
      CONV_TAC(ONCE_DEPTH_CONV ETA_CONV) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x IN RING C` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x = RING_SUCC (RING_SIZE C) i \/
                  i = RING_SUCC (RING_SIZE C) x` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `x = RING_PRED (RING_SIZE C) i` ASSUME_TAC THENL
     [UNDISCH_TAC `i = RING_SUCC (RING_SIZE C) x` THEN
      UNDISCH_TAC `x IN RING C` THEN
      REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC; RING_PRED] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `NEXT (FREE C) i x = RING_SUCC (RING_SIZE C) i /\
                  RING_SUCC (RING_SIZE C) i IN RING C`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBST1_TAC(ASSUME `x = RING_PRED (RING_SIZE C) i`) THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
          free_in `RING_PRED` (concl th) && is_forall (concl th))) THEN
        REWRITE_TAC[ASSUME `i IN RING C`] THEN SIMP_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `i IN RING C` THEN
      REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `NEXT (FREE C) i x IN INNER C` THEN
    SUBST1_TAC(ASSUME `NEXT (FREE C) i x = RING_SUCC (RING_SIZE C) i`) THEN
    ASM_MESON_TAC[]]);;

let AROUND_MAP_CONG = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f u p q.
     MEM C GOOD /\ AROUND_MAP C G f u p /\
     (!x. ADJ (FREE C) u x ==> q x = p x)
     ==> AROUND_MAP C G f u q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[AROUND_MAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. ADJ (FREE C) u x ==> ADJ (FREE C) u (NEXT (FREE C) u x)`
  ASSUME_TAC THENL [ASM_MESON_TAC[GOOD_RIGID; ROTATION]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x. ADJ (FREE C) u x /\ (p:num->A) x = y` MP_TAC THENL
   [ASM_SIMP_TAC[]; MATCH_MP_TAC MONO_EXISTS THEN ASM_SIMP_TAC[]]);;

let GLUE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f.
     MEM C GOOD /\ TRIANGULAR G /\ APPEARS_1 C G f
     ==> ?g. (!u. u IN INNER C ==> g u = f u) /\
             (!u. u IN INNER C ==> AROUND_MAP C G f u g)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FREE_CASES) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u. ?p. u IN INNER C ==> AROUND_MAP C G (f:num->A) u p`
  MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC AROUND THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `h:num->num->A`) THEN
  ABBREV_TAC `t = \i. NEXT (FREE C) i (RING_SUCC (RING_SIZE C) i)` THEN
  EXISTS_TAC `\x. if x IN INNER C then (f:num->A) x
                  else (h:num->num->A) (t x) x` THEN
  SIMP_TAC[] THEN X_GEN_TAC `u:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `AROUND_MAP C (G:(A->bool)#(A->A->bool)#(A->A->A)) f u (h u)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC AROUND_MAP_CONG THEN
  EXISTS_TAC `(h:num->num->A) u` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
   [ASM_MESON_TAC[AROUND_MAP]; ALL_TAC] THEN
  EXPAND_TAC "t" THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC AGREE_ALL THEN
  MAP_EVERY EXISTS_TAC [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
    `f:num->A`] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* triangles of the free completion *)

let FREE_OUTER = prove
 (`!C. MEM C GOOD
       ==> !u v. (u,v) IN OUTER C
                 ==> u IN RING C /\ v = RING_SUCC (RING_SIZE C) u /\
                     v IN RING C`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN RING C ==> RING_SUCC (RING_SIZE C) i IN RING C`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!d. d IN OUTER C
    ==> d IN {d | FST d IN RING C /\
                  SND d = RING_SUCC (RING_SIZE C) (FST d)}` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM] THEN ASM_MESON_TAC[]] THEN
  REWRITE_TAC[OUTER; REGION; IN_UNIV] THEN
  GEN_REWRITE_TAC (BINDER_CONV o LAND_CONV) [IN_ELIM_THM] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN X_GEN_TAC `d:num#num` THEN
  X_GEN_TAC `k:num` THEN DISCH_THEN SUBST1_TAC THEN
  SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC FPOW_IN THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; FACE] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `RING_PRED (RING_SIZE C) (RING_SUCC (RING_SIZE C) i) = i`
    ASSUME_TAC THENL
     [UNDISCH_TAC `i IN RING C` THEN
      REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC; RING_PRED] THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `RING_SUCC (RING_SIZE C) i` o
      check (free_in `RING_PRED` o concl)) THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_FREE) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN ARITH_TAC]);;

let FREE_TRIANGLES = prove
 (`!C. MEM C GOOD
       ==> !u v w. TRI (FREE C) u v w
                   ==> (~((u,v) IN OUTER C) <=>
                        u IN INNER C \/ v IN INNER C \/ w IN INNER C)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FREE_CASES) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_FREE) THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[TRI] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN RING C ==> RING_SUCC (RING_SIZE C) i IN RING C`
  ASSUME_TAC THENL
   [REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i IN RING C ==> (i,RING_SUCC (RING_SIZE C) i) IN OUTER C`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i - 1` o check (fun th ->
      free_in `OUTER` (concl th))) THEN
    ASM_SIMP_TAC[RING_NEXT_SUCC; SUB_ADD] THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]; ALL_TAC] THEN
  EQ_TAC THENL
   [DISCH_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM]) THEN
    SUBGOAL_THEN `u IN RING C /\ v IN RING C` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `v = RING_SUCC (RING_SIZE C) u \/
                  u = RING_SUCC (RING_SIZE C) v` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    DISCH_TAC THEN DISCH_TAC THEN
    MP_TAC(SPEC `C:num#(num#num)list#(num list)list` FREE_OUTER) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`u:num`; `v:num`]) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `RING_PRED (RING_SIZE C) v = u` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `u IN RING C` THEN
      REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC; RING_PRED] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `w = RING_SUCC (RING_SIZE C) v` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The projection.                                                           *)
(* ------------------------------------------------------------------------- *)

let RING_AT = prove
 (`!C i. MEM C GOOD /\ i IN RING C
         ==> RING_SUCC (RING_SIZE C) i IN RING C /\
             RING_PRED (RING_SIZE C) (RING_SUCC (RING_SIZE C) i) = i /\
             ~(RING_SUCC (RING_SIZE C) (RING_SUCC (RING_SIZE C) i) = i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN
  DISCH_THEN(MP_TAC o el 4 o CONJUNCTS) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP FREE_CASES) THEN
  DISCH_THEN(MP_TAC o SPEC `RING_SUCC (RING_SIZE C) i` o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `RING_SUCC (RING_SIZE C) i IN RING C /\
                RING_PRED (RING_SIZE C) (RING_SUCC (RING_SIZE C) i) = i`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `i IN RING C` THEN
    REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC; RING_PRED] THEN ARITH_TAC;
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `RING_PRED (RING_SIZE C) i = RING_SUCC (RING_SIZE C) i`
    ASSUME_TAC THENL
     [UNDISCH_TAC
       `RING_SUCC (RING_SIZE C) (RING_SUCC (RING_SIZE C) i) = i` THEN
      UNDISCH_TAC `i IN RING C` THEN
      REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC; RING_PRED] THEN ARITH_TAC;
      ASM_MESON_TAC[]]]);;

let RING_CORNER = prove
 (`!C i. MEM C GOOD /\ i IN RING C
         ==> ?t. t IN INNER C /\ TRI (FREE C) i t (RING_SUCC (RING_SIZE C) i)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `NEXT (FREE C) i (RING_SUCC (RING_SIZE C) i)` THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o CONJUNCT2 o CONJUNCT2) THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i:num`] RING_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  GEN_REWRITE_TAC I [GSYM TRI_CYCLE] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `RING_SUCC (RING_SIZE C) i` o
      check (free_in `RING_PRED` o concl) o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ASM_MESON_TAC[]]);;

let INNER_CORNER = prove
 (`!C a b. MEM C GOOD /\ b IN INNER C /\ ADJ (FREE C) a b
           ==> TRI (FREE C) a b (NEXT (FREE C) b a)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP GOOD_RIGID) THEN
  DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `a:num`] RING_AT) THEN
  FIRST_ASSUM(MP_TAC o SPEC `b:num` o CONJUNCT1 o MATCH_MP FREE_CASES) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let mentions t th = can (find_term ((=) t)) (concl th)
and around = `AROUND_MAP:num#(num#num)list#(num list)list->
  (A->bool)#(A->A->bool)#(A->A->A)->(num->A)->num->(num->A)->bool`;;

(* what the seven clauses need *)

let CLAUSES = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     MEM C GOOD /\ TRIANGULAR G /\ APPEARS_1 C G f /\
     (!u. u IN INNER C ==> g u = f u) /\
     (!u. u IN INNER C ==> AROUND_MAP C G f u g)
     ==> (!u v w. TRI (FREE C) u v w /\ ~((u,v) IN OUTER C)
                  ==> TRI G (g u) (g v) (g w)) /\
         (!b x z. b IN INNER C /\ TRI G x (g b) z
                  ==> ?a c. TRI (FREE C) a b c /\ ~((a,b) IN OUTER C) /\
                            x = g a /\ z = g c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u v w. v IN INNER C /\ TRI (FREE C) u v w
                        ==> TRI G (g u) (g v) ((g:num->A) w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC TRIANGULAR_TRI THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o check (mentions around)) THEN
    ASM_REWRITE_TAC[AROUND_MAP] THEN STRIP_TAC THEN
    UNDISCH_TAC `TRI (FREE C) u v w` THEN REWRITE_TAC[TRI] THEN STRIP_TAC THEN
    SUBGOAL_THEN `ADJ (FREE C) v u` ASSUME_TAC THENL
     [ASM_MESON_TAC[FREE_CASES]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:num` o check (fun th ->
      is_forall (concl th) && mentions `NEXT G ((f:num->A) v)` th)) THEN
    SUBGOAL_THEN `(f:num->A) v = g v` SUBST1_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]] THEN
    ASM_MESON_TAC[TRIANGULAR; ROTATION_ADJ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `u IN INNER C \/ v IN INNER C \/ w IN INNER C`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[FREE_TRIANGLES];
      ONCE_REWRITE_TAC[TRI_CYCLE] THEN ONCE_REWRITE_TAC[TRI_CYCLE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[TRI_CYCLE];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ONCE_REWRITE_TAC[TRI_CYCLE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[TRI_CYCLE]];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `b:num` o check (mentions around)) THEN
    ASM_REWRITE_TAC[AROUND_MAP] THEN STRIP_TAC THEN
    UNDISCH_TAC `TRI G x ((g:num->A) b) z` THEN
    ASM_SIMP_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [TRI] THEN STRIP_TAC THEN
    SUBGOAL_THEN `?a. ADJ (FREE C) b a /\ g a = (x:A)` STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_MESON_TAC[TRIANGULAR; ROTATION_ADJ]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`a:num`; `NEXT (FREE C) b a`] THEN
    SUBGOAL_THEN `TRI (FREE C) a b (NEXT (FREE C) b a)` ASSUME_TAC THENL
     [MATCH_MP_TAC INNER_CORNER THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[FREE_CASES]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[FREE_TRIANGLES]; ASM_MESON_TAC[]]]);;
let FREE_SYM = prove
 (`!C. MEM C GOOD
       ==> !u v. ADJ (FREE C) u v
                 ==> ADJ (FREE C) v u /\ u IN VERT (FREE C) /\
                     v IN VERT (FREE C)`,
  GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP GOOD_FREE) THEN
  FIRST_ASSUM ACCEPT_TAC);;

let TO_INNER = prove
 (`!C u. MEM C GOOD /\ u IN VERT (FREE C)
         ==> u IN INNER C \/ ?t. t IN INNER C /\ ADJ (FREE C) t u`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `u IN INNER C` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `u IN RING C` ASSUME_TAC THENL
   [POP_ASSUM MP_TAC THEN POP_ASSUM MP_TAC THEN
    REWRITE_TAC[IN_FREE_VERT; INNER; RING; IN_ELIM_THM] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`]
    RING_CORNER) THEN
  ASM_REWRITE_TAC[TRI] THEN ASM_MESON_TAC[FREE_SYM]);;

let AROUND_ADJ = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     MEM C GOOD /\ ROTATION G /\ (!u. u IN INNER C ==> g u = f u) /\
     (!u. u IN INNER C ==> AROUND_MAP C G f u g)
     ==> (!u v. ADJ (FREE C) u v /\ u IN INNER C
                ==> ADJ G (g u) (g v) /\ ADJ G (g v) (g u)) /\
         (!u x y. u IN INNER C /\ ADJ (FREE C) u x /\ ADJ (FREE C) u y /\
                  g x = g y ==> x = y)`,
  REWRITE_TAC[AROUND_MAP] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[]; ASM_MESON_TAC[ROTATION_ADJ]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `u:num` o check (fun th ->
      mentions `NEXT (FREE C)` th)) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN ASM_REWRITE_TAC[]]);;

let GLUE_ADJ = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) g.
     MEM C GOOD /\ ROTATION G /\
     (!u v. ADJ (FREE C) u v /\ u IN INNER C
            ==> ADJ G (g u) (g v) /\ ADJ G (g v) (g u)) /\
     (!u v w. TRI (FREE C) u v w /\ ~((u,v) IN OUTER C)
              ==> TRI G (g u) (g v) (g w))
     ==> !u v. ADJ (FREE C) u v ==> ADJ G (g u) (g v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i IN RING C
      ==> ADJ G (g(RING_SUCC (RING_SIZE C) i)) ((g:num->A) i) /\
          ADJ G (g i) (g(RING_SUCC (RING_SIZE C) i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i:num`]
      RING_CORNER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `TRI G (g i) (g t)
                        ((g:num->A) (RING_SUCC (RING_SIZE C) i))` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[FREE_TRIANGLES];
      REWRITE_TAC[TRI] THEN ASM_MESON_TAC[ROTATION_ADJ]]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `u IN INNER C` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `v IN INNER C` THENL
   [ASM_MESON_TAC[FREE_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `u IN RING C /\ v IN RING C` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[FREE_CASES]; ALL_TAC] THEN
  SUBGOAL_THEN `v = RING_SUCC (RING_SIZE C) u \/
                u = RING_SUCC (RING_SIZE C) v`
  (DISJ_CASES_THEN SUBST1_TAC) THENL
   [ASM_MESON_TAC[FREE_CASES]; ASM_SIMP_TAC[]; ASM_SIMP_TAC[]]);;

let GLUE_INJ = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     MEM C GOOD /\ APPEARS_1 C G f /\ (!u. u IN INNER C ==> g u = f u) /\
     (!u v. ADJ (FREE C) u v /\ u IN INNER C
            ==> ADJ G (g u) (g v) /\ ADJ G (g v) (g u)) /\
     (!u x y. u IN INNER C /\ ADJ (FREE C) u x /\ ADJ (FREE C) u y /\
              g x = g y ==> x = y)
     ==> !u v. u IN VERT (FREE C) /\ v IN INNER C /\ g u = g v ==> u = v`,
  REWRITE_TAC[APPEARS_1] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`]
    TO_INNER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ G ((g:num->A) t) (g u)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ (FREE C) t v` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]]);;

let GLUE_BACK = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     MEM C GOOD /\ (!u. u IN INNER C ==> g u = f u) /\
     (!b x z. b IN INNER C /\ TRI G x (g b) z
              ==> ?a c. TRI (FREE C) a b c /\ ~((a,b) IN OUTER C) /\
                        x = g a /\ z = g c)
     ==> !x y z. TRI G x y z /\
           (x IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C) \/
            z IN IMAGE f (INNER C))
           ==> ?u v w. TRI (FREE C) u v w /\ ~((u,v) IN OUTER C) /\
                       x = g u /\ y = g v /\ z = g w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y z. TRI G x y z /\ y IN IMAGE f (INNER C)
     ==> ?u v w. TRI (FREE C) u v w /\ v IN INNER C /\
                 x = g u /\ y = g v /\ z = (g:num->A) w`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_IMAGE] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`x':num`; `x:A`; `z:A`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  MP_TAC(SPEC `C:num#(num#num)list#(num list)list` FREE_TRIANGLES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`z:A`; `x:A`; `y:A`] o check
      (mentions `IMAGE (f:num->A)`));
    FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`; `z:A`] o check
      (mentions `IMAGE (f:num->A)`));
    FIRST_X_ASSUM(MP_TAC o SPECL [`y:A`; `z:A`; `x:A`] o check
      (mentions `IMAGE (f:num->A)`))] THEN
  (ANTS_TAC THENL [ASM_MESON_TAC[TRI_CYCLE]; ASM_MESON_TAC[TRI_CYCLE]]));;

let PROJECT_1 = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f.
     MEM C GOOD /\ TRIANGULAR G /\ APPEARS_1 C G f
     ==> ?g. PROJECTION C G f g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR]; ALL_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`] GLUE) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `g:num->A` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`]
    CLAUSES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`]
    AROUND_ADJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `g:num->A`] GLUE_ADJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`]
    GLUE_INJ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`]
    GLUE_BACK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[PROJECTION] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`]
      TO_INNER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THENL
     [ASM_MESON_TAC[APPEARS_1]; ASM_MESON_TAC[ROTATION_ADJ]];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `u':num = u` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[FREE_SYM];
      ASM_MESON_TAC[]];
    REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
    REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`; `z:A`] o check
        (mentions `IMAGE (f:num->A)`) o check (is_forall o concl));
      FIRST_X_ASSUM(MP_TAC o SPECL [`z:A`; `y:A`; `x:A`] o check
        (mentions `IMAGE (f:num->A)`) o check (is_forall o concl))] THEN
    (ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; MESON_TAC[]])]);;

(* ------------------------------------------------------------------------- *)
(* The mirror image, for the f that reverse the orientation.                 *)
(* ------------------------------------------------------------------------- *)

let MIRROR = new_definition
 `MIRROR (G:(A->bool)#(A->A->bool)#(A->A->A)) = (VERT G,ADJ G,PREV G)`;;

let MIRROR_PARTS = prove
 (`!G:(A->bool)#(A->A->bool)#(A->A->A).
     VERT (MIRROR G) = VERT G /\ ADJ (MIRROR G) = ADJ G /\
     NEXT (MIRROR G) = PREV G`,
  REWRITE_TAC[MIRROR; VERT; ADJ; NEXT; FST; SND]);;

let CYCLE_INVERSE = prove
 (`!(f:B->B) h s.
     CYCLE f s /\ FINITE s /\ (!x. x IN s ==> h x IN s /\ f (h x) = x)
     ==> CYCLE h s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->B`; `s:B->bool`] CYCLE_INJ2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `CYCLE (f:B->B) s` THEN REWRITE_TAC[CYCLE_CLOSED] THEN
  STRIP_TAC THEN CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
  ASM_CASES_TAC `s DIFF p:B->bool = {}` THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s DIFF p:B->bool = s` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [SET_TAC[]; REWRITE_TAC[IN_DIFF]] THEN
    X_GEN_TAC `x:B` THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `(h:B->B) (f x) = x` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    ASM SET_TAC[]]);;

let PREV_WORKS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v.
     ROTATION G /\ ADJ G u v
     ==> ADJ G u (PREV G u v) /\ NEXT G u (PREV G u v) = v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[PREV] THEN
  CONV_TAC SELECT_CONV THEN
  MP_TAC(ISPECL [`NEXT (G:(A->bool)#(A->A->bool)#(A->A->A)) u`;
    `{v:A | ADJ G u v}`; `v:A`] CYCLE_PRED) THEN
  ASM_SIMP_TAC[ROTATION_AT; IN_ELIM_THM]);;

let TRIANGULAR_MIRROR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)).
     TRIANGULAR G ==> TRIANGULAR (MIRROR G) /\
                      !u v w. TRI (MIRROR G) u v w <=> TRI G w v u`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `ROTATION (MIRROR (G:(A->bool)#(A->A->bool)#(A->A->A)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ROTATION_CYCLE; MIRROR_PARTS] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[ROTATION]; ASM_MESON_TAC[ROTATION_ADJ]; GEN_TAC] THEN
    MATCH_MP_TAC CYCLE_INVERSE THEN
    EXISTS_TAC `NEXT (G:(A->bool)#(A->A->bool)#(A->A->A)) u` THEN
    ASM_SIMP_TAC[ROTATION_AT; IN_ELIM_THM; PREV_WORKS]; ALL_TAC] THEN
  SUBGOAL_THEN `!u x y:A. ADJ G u x /\ ADJ G u y /\ NEXT G u x = NEXT G u y
                          ==> x = y` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`NEXT (G:(A->bool)#(A->A->bool)#(A->A->A)) u`;
      `{v:A | ADJ G u v}`] CYCLE_INJ2) THEN
    ASM_SIMP_TAC[ROTATION_AT; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u x y:A. ADJ G u x /\ ADJ G u y
                          ==> (PREV G u y = x <=> NEXT G u x = y)`
  ASSUME_TAC THENL [ASM_MESON_TAC[PREV_WORKS]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v w:A. TRI (MIRROR G) u v w <=> TRI G w v u`
  ASSUME_TAC THENL
   [REWRITE_TAC[TRI; MIRROR_PARTS] THEN ASM_MESON_TAC[ROTATION_ADJ];
    ASM_REWRITE_TAC[TRIANGULAR; MIRROR_PARTS]] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `v:A`; `u:A`]
    PREV_WORKS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; STRIP_TAC] THEN
  MATCH_MP_TAC TRIANGULAR_TRI THEN ASM_MESON_TAC[ROTATION_ADJ]);;

let TRIANGLE_MIRROR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     TRIANGULAR G
     ==> (TRIANGLE (MIRROR G) {} u v w <=> TRIANGLE G {} u v w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP TRIANGULAR_MIRROR) THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY] THEN CONV_TAC TAUT);;

let PROJECTION_MIRROR = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g.
     TRIANGULAR G ==> (PROJECTION C (MIRROR G) f g <=> PROJECTION C G f g)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[PROJECTION; MIRROR_PARTS; TRIANGLE_MIRROR]);;

let RSST_3_3 = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f.
     MEM C GOOD /\ TRIANGULATION G /\ APPEARS C G f
     ==> ?g. PROJECTION C G f g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `TRIANGULAR (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL
   [REWRITE_TAC[TRIANGULAR] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[TRIANGULATION; PLANE];
      ASM_SIMP_TAC[TRIANGULATION_TRI]]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRIANGULAR_MIRROR) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [APPEARS]) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [MATCH_MP_TAC PROJECT_1 THEN REWRITE_TAC[APPEARS_1] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `?g. PROJECTION C (MIRROR G) (f:num->A) g` MP_TAC THENL
     [MATCH_MP_TAC PROJECT_1 THEN
      REWRITE_TAC[APPEARS_1; MIRROR_PARTS; DEG] THEN
      REWRITE_TAC[GSYM DEG] THEN
      REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[PROJECTION_MIRROR]]]);;

type_invention_error := false;;
