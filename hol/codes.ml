(* ========================================================================= *)
(* The mathematics behind the reducibility program, without the program.     *)
(*                                                                           *)
(* A colouring u of the ring by -1, 0, 1 is seen as the integer VAL r u with *)
(* balanced ternary digits u 0, ..., u (r - 1).  The index IDX r c of a      *)
(* colouring c in live is abs (VAL r u), for u the colouring c with the      *)
(* colours permuted such that the last edge of the ring gets 0 (both ways to *)
(* do that give the same index).                                             *)
(*                                                                           *)
(* A signed matching is found by scanning the edges of the ring from 0 on,   *)
(* with a stack (SCAN).  Its matches are (J h,I h) for h < k, with sign S h. *)
(* The program makes for each of them a record: a number COL and choices CH  *)
(* such that the codes CODES COL CH (k - 1) are the VAL r u for the u that   *)
(* fit the matching.                                                         *)
(*                                                                           *)
(* KOK r K: K is a consistent set that is closed under permutation of the    *)
(* colours.  If the indices of all colourings in K are live then every c in  *)
(* K gets the three marks (MARK_2, MARK_48).                                 *)
(* ========================================================================= *)

needs "stillreal.ml";;
needs "rsst.ml";;

prioritize_int();;
type_invention_error := true;;

let COLOUR_INT = prove
 (`!x. COLOUR x <=> -- &1 <= x /\ x <= &1`,
  REWRITE_TAC[COLOUR] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Balanced ternary numbers.                                                 *)
(* ------------------------------------------------------------------------- *)

let VAL = define
 `(VAL 0 (u:num->int) = &0) /\
  (VAL (SUC n) u = VAL n u + u n * &3 pow n)`;;

let POW3_POS = prove
 (`!n. &1 <= (&3:int) pow n`,
  INDUCT_TAC THEN REWRITE_TAC[INT_POW] THEN ASM_INT_ARITH_TAC);;

let VAL_BOUND = prove
 (`!n u. (!i. i < n ==> COLOUR (u i))
         ==> &2 * abs(VAL n u) <= &3 pow n - &1`,
  INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[VAL; INT_POW] THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:num->int`) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  REWRITE_TAC[COLOUR] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let VAL_EXT = prove
 (`!n u v. (!i. i < n ==> u i = v i) ==> VAL n u = VAL n v`,
  INDUCT_TAC THEN REWRITE_TAC[VAL; LT] THEN REPEAT STRIP_TAC THEN
  BINOP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let VAL_NEG = prove
 (`!n u. VAL n (\i. --(u i)) = --(VAL n u)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[VAL] THEN INT_ARITH_TAC);;

let VAL_UPD = prove
 (`!n u p a. p < n
             ==> VAL n (\i. if i = p then a else u i) =
                 VAL n u + (a - u p) * &3 pow p`,
  INDUCT_TAC THEN REWRITE_TAC[LT; VAL] THEN REPEAT STRIP_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `VAL n (\i. if i = n then a else u i) = VAL n u`
    SUBST1_TAC THENL
     [MATCH_MP_TAC VAL_EXT THEN SIMP_TAC[LT_REFL] THEN
      MESON_TAC[LT_REFL]; INT_ARITH_TAC];
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(n = p:num)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; INT_ARITH_TAC]]);;

let VAL_INJ = prove
 (`!n u v. (!i. i < n ==> COLOUR (u i)) /\ (!i. i < n ==> COLOUR (v i)) /\
           VAL n u = VAL n v
           ==> !i. i < n ==> u i = v i`,
  INDUCT_TAC THEN REWRITE_TAC[VAL; LT] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(u:num->int) n = v n` ASSUME_TAC THENL
   [MP_TAC(SPECL [`n:num`; `u:num->int`] VAL_BOUND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `v:num->int`] VAL_BOUND) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `n:num` POW3_POS) THEN
    UNDISCH_TAC `VAL n u + u n * &3 pow n = VAL n v + v n * &3 pow n` THEN
    SUBGOAL_THEN `COLOUR (u(n:num)) /\ COLOUR (v n)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[COLOUR] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    INT_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:num->int`; `v:num->int`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN
      UNDISCH_TAC `VAL n u + u n * &3 pow n = VAL n v + v n * &3 pow n` THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Permutations of the colours, the index of a colouring.                    *)
(* ------------------------------------------------------------------------- *)

let CPERM = new_definition
 `CPERM (f:int->int) <=>
    (!x. COLOUR x ==> COLOUR (f x)) /\
    (!x y. COLOUR x /\ COLOUR y /\ f x = f y ==> x = y)`;;

let FORALL_COLOUR = prove
 (`!P. (!x. COLOUR x ==> P x) <=> P (-- &1) /\ P (&0) /\ P (&1)`,
  REWRITE_TAC[COLOUR] THEN MESON_TAC[]);;

let CPERM_FINITE = prove
 (`!f. CPERM f <=>
         COLOUR (f (-- &1)) /\ COLOUR (f (&0)) /\ COLOUR (f (&1)) /\
         ~(f (-- &1) = f (&0)) /\ ~(f (-- &1) = f (&1)) /\
         ~(f (&0) = f (&1))`,
  GEN_TAC THEN REWRITE_TAC[CPERM; GSYM IMP_IMP] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM; FORALL_COLOUR] THEN
  CONV_TAC INT_REDUCE_CONV THEN MESON_TAC[]);;

let ACT = new_definition
 `ACT r (f:int->int) (c:num->int) = \i:num. if i < r then f (c i) else &0`;;

let CNEXT = new_definition
 `CNEXT (a:int) = if a = -- &1 then &0 else if a = &0 then &1 else -- &1`;;

let SH = new_definition
 `SH (a:int) x = if x = a then &0 else if x = CNEXT a then &1 else -- &1`;;

let UNSH = new_definition
 `UNSH (a:int) y = if y = &0 then a else if y = &1 then CNEXT a
                   else CNEXT (CNEXT a)`;;

let IDX = new_definition
 `IDX r (c:num->int) =
    num_of_int (abs (VAL r (\i. SH (c (r - 1)) (c i))))`;;

(* a statement about finitely many colours, by cases *)

let COLOUR_CASES_TAC =
  REWRITE_TAC[COLOUR] THEN REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) ORELSE
         DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[SH; UNSH; CNEXT] THEN CONV_TAC INT_REDUCE_CONV;;

let SH_COLOUR = prove
 (`!a x. COLOUR (SH a x)`,
  REWRITE_TAC[SH; COLOUR] THEN REPEAT GEN_TAC THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[]);;

let SH_SELF = prove(`!a. SH a a = &0`,REWRITE_TAC[SH]);;

let UNSH_COLOUR = prove
 (`!a x. COLOUR a ==> COLOUR (UNSH a x)`,
  REWRITE_TAC[UNSH; CNEXT; COLOUR] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  REPEAT COND_CASES_TAC THEN CONV_TAC INT_REDUCE_CONV);;

let UNSH_SH = prove
 (`!a x. COLOUR a /\ COLOUR x ==> UNSH a (SH a x) = x`,
  COLOUR_CASES_TAC);;

let SH_UNSH = prove
 (`!a x. COLOUR a /\ COLOUR x ==> SH a (UNSH a x) = x`,
  COLOUR_CASES_TAC);;

let UNSH_NEG = prove
 (`!a x. COLOUR a /\ COLOUR x ==> SH a (UNSH a (--x)) = --x`,
  COLOUR_CASES_TAC);;

let COLOUR_NEG = prove
 (`!x. COLOUR (--x) <=> COLOUR x`,
  REWRITE_TAC[COLOUR] THEN INT_ARITH_TAC);;

let CPERM_SH = prove
 (`!a. COLOUR a ==> CPERM (SH a) /\ CPERM (\x. --(SH a x)) /\
                    CPERM (UNSH a) /\ CPERM (\x. UNSH a (--x))`,
  REWRITE_TAC[FORALL_COLOUR; CPERM_FINITE; SH; UNSH; CNEXT; COLOUR] THEN
  CONV_TAC INT_REDUCE_CONV);;

(* a permutation that sends a to 0 is SH a or its negation *)

let CPERM_ZERO = prove
 (`!f a. CPERM f /\ COLOUR a /\ f a = &0
         ==> (!x. COLOUR x ==> f x = SH a x) \/
             (!x. COLOUR x ==> f x = --(SH a x))`,
  GEN_TAC THEN ONCE_REWRITE_TAC[TAUT
    `a /\ b /\ c ==> d <=> b ==> a ==> c ==> d`] THEN
  REWRITE_TAC[FORALL_COLOUR; CPERM_FINITE; SH; CNEXT; COLOUR] THEN
  CONV_TAC INT_REDUCE_CONV THEN REPEAT CONJ_TAC THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let RING_COLOUR = prove
 (`!r c. c IN RING_COLOURINGS r <=>
         !i. if i < r then COLOUR (c i) else c i = &0`,
  REWRITE_TAC[RING_COLOURINGS; IN_ELIM_THM]);;

let RING_LT = prove
 (`!r c i. c IN RING_COLOURINGS r /\ i < r ==> COLOUR (c i)`,
  REWRITE_TAC[RING_COLOUR] THEN MESON_TAC[]);;

let ACT_RING = prove
 (`!r f c. CPERM f /\ c IN RING_COLOURINGS r
           ==> ACT r f c IN RING_COLOURINGS r`,
  REWRITE_TAC[RING_COLOUR; ACT; CPERM] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let ACT_ACT = prove
 (`!r f g c. c IN RING_COLOURINGS r /\ (!x. COLOUR x ==> g (f x) = x)
             ==> ACT r g (ACT r f c) = c`,
  REWRITE_TAC[RING_COLOUR; ACT; FUN_EQ_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:num`) THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

(* the index from any permutation that sends the last colour to 0 *)

let IDX_ACT = prove
 (`!r f c. 0 < r /\ CPERM f /\ c IN RING_COLOURINGS r /\ f (c (r - 1)) = &0
           ==> num_of_int (abs (VAL r (ACT r f c))) = IDX r c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[IDX] THEN AP_TERM_TAC THEN
  MP_TAC(SPECL [`f:int->int`; `(c:num->int) (r - 1)`] CPERM_ZERO) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RING_LT THEN
    EXISTS_TAC `r:num` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THENL
   [AP_TERM_TAC;
    GEN_REWRITE_TAC RAND_CONV [GSYM INT_ABS_NEG] THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM VAL_NEG]] THEN
  MATCH_MP_TAC VAL_EXT THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ACT] THEN
  SUBGOAL_THEN `COLOUR (c(i:num))` ASSUME_TAC THENL
   [ASM_MESON_TAC[RING_LT]; ALL_TAC; ASM_MESON_TAC[RING_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* colourings with the same index differ by a permutation *)

let IDX_EQ = prove
 (`!r c d. 0 < r /\ c IN RING_COLOURINGS r /\ d IN RING_COLOURINGS r /\
           IDX r c = IDX r d
           ==> ?f. CPERM f /\ d = ACT r f c`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `COLOUR (c (r - 1)) /\ COLOUR (d (r - 1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC RING_LT THEN EXISTS_TAC `r:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. i < r ==> SH (c (r - 1)) (c i) = SH (d (r - 1)) (d i)) \/
    (!i. i < r ==> --(SH (c (r - 1)) (c i)) = SH (d (r - 1)) (d i))`
  DISJ_CASES_TAC THENL
   [UNDISCH_TAC `IDX r c = IDX r d` THEN REWRITE_TAC[IDX] THEN
    DISCH_THEN(MP_TAC o AP_TERM `int_of_num`) THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
    REWRITE_TAC[INT_ARITH `abs x = abs y <=> x = y \/ --x = y:int`] THEN
    REWRITE_TAC[GSYM VAL_NEG] THEN
    DISCH_THEN(DISJ_CASES_THEN (fun th ->
      MP_TAC(MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] VAL_INJ) th))) THEN
    REWRITE_TAC[SH_COLOUR; COLOUR_NEG] THEN SIMP_TAC[];
    EXISTS_TAC `\x. UNSH (d (r - 1)) (SH (c (r - 1)) x)`;
    EXISTS_TAC `\x. UNSH (d (r - 1)) (--(SH (c (r - 1)) x))`] THEN
  (CONJ_TAC THENL
    [MP_TAC(SPEC `(c:num->int) (r - 1)` CPERM_SH) THEN
     MP_TAC(SPEC `(d:num->int) (r - 1)` CPERM_SH) THEN
     ASM_REWRITE_TAC[] THEN REWRITE_TAC[CPERM] THEN
     REPEAT(DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) ORELSE
            DISCH_THEN STRIP_ASSUME_TAC) THEN
     CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
     REWRITE_TAC[FUN_EQ_THM; ACT] THEN X_GEN_TAC `i:num` THEN
     COND_CASES_TAC THENL
      [ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
       MATCH_MP_TAC UNSH_SH THEN ASM_MESON_TAC[RING_LT];
       ASM_MESON_TAC[RING_COLOUR]]]));;

let IDX_LT = prove
 (`!r c. 0 < r ==> 2 * IDX r c + 1 <= 3 EXP (r - 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?n. r = SUC n` (X_CHOOSE_THEN `n:num` SUBST1_TAC) THENL
   [ASM_MESON_TAC[num_CASES; LT_REFL]; ALL_TAC] THEN
  REWRITE_TAC[SUC_SUB1; IDX; VAL; SH_SELF; GSYM INT_OF_NUM_LE;
              GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL;
              GSYM INT_OF_NUM_POW] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN
  MP_TAC(SPECL [`n:num`; `\i. SH (c n) (c(i:num))`] VAL_BOUND) THEN
  REWRITE_TAC[SH_COLOUR] THEN INT_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Signed matchings with the matches (J h,I h), h < k, and the colourings    *)
(* that fit them.  The colour of the unmatched edges is 1 if the last edge   *)
(* of the ring is matched (on), otherwise 0; O h says which of the two       *)
(* possibilities match h has.                                                *)
(* ------------------------------------------------------------------------- *)

let KOK = new_definition
 `KOK r K <=> CONSISTENT r K /\
              !f c. CPERM f /\ c IN K ==> ACT r f c IN K`;;

let FITS_ACT = prove
 (`!r x c M f. CPERM f /\ COLOUR x /\ c IN RING_COLOURINGS r /\
               SIGNED_MATCHING r M /\ FITS r x c M
               ==> FITS r (f x) (ACT r f c) M`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FITS; ACT; CPERM; SIGNED_MATCHING] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GSYM o C MATCH_MP (ASSUME `i:num < r`)) THEN
    DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    ASM_MESON_TAC[RING_LT];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `i < r /\ j:num < r` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LT_TRANS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(c:num->int) i = c j <=> s` (SUBST1_TAC o SYM) THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[RING_LT]]]);;

let MS = new_definition
 `MS k (I0:num->num) (J:num->num) (S:num->bool) =
    {((J h,I0 h),S h) | h | h < k}`;;

let MATCHOK = new_definition
 `MATCHOK r k (I0:num->num) (J:num->num) <=>
    (!h. h < k ==> J h < I0 h /\ I0 h < r) /\
    (!h g. h < k /\ g < k /\ ~(h = g)
           ==> ~(I0 h = I0 g) /\ ~(J h = J g) /\ ~(I0 h = J g))`;;

let BASE = new_definition `BASE on = if on then &1 else &0:int`;;
let AEND = new_definition
 `AEND on o1 = if on then if o1 then -- &1 else &0
               else if o1 then -- &1 else &1:int`;;
let BEND = new_definition
 `BEND on s1 o1 = AEND on (if s1 then o1 else ~o1)`;;

let UM = new_recursive_definition num_RECURSION
 `(UM on 0 (I0:num->num) (J:num->num) (S:num->bool) (O:num->bool) =
     \p. BASE on) /\
  (UM on (SUC k) I0 J S O =
     \p. if p = J k then BEND on (S k) (O k)
         else if p = I0 k then AEND on (O k) else UM on k I0 J S O p)`;;

let UM_COLOUR = prove
 (`!on k I0 J S O p. COLOUR (UM on k I0 J S O p)`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[UM; BASE; BEND; AEND] THEN
  REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COLOUR]);;

let UM_OTHER = prove
 (`!on k I0 J S O p. (!h. h < k ==> ~(p = I0 h) /\ ~(p = J h))
                     ==> UM on k I0 J S O p = BASE on`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[UM; LT] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

let MATCHOK_SUC = prove
 (`!r k I0 J. MATCHOK r (SUC k) I0 J
              ==> MATCHOK r k I0 J /\ J k < I0 k /\ I0 k < r /\
                  !h. h < k ==> ~(I0 h = I0 k) /\ ~(J h = J k) /\
                                ~(I0 h = J k) /\ ~(J h = I0 k)`,
  REWRITE_TAC[MATCHOK; LT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_MESON_TAC[LT_REFL]);;

let UM_AT = prove
 (`!on r k I0 J S O. MATCHOK r k I0 J
        ==> !h. h < k ==> UM on k I0 J S O (I0 h) = AEND on (O h) /\
                          UM on k I0 J S O (J h) = BEND on (S h) (O h)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[LT] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MATCHOK_SUC) THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[UM] THEN
  ASM_SIMP_TAC[ARITH_RULE `a < b ==> ~(b = a:num)`] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`I0:num->num`; `J:num->num`; `S:num->bool`;
                                `O:num->bool`]) THEN
  ASM_SIMP_TAC[]);;

let AEND_COLOUR = prove
 (`!on o1. COLOUR (AEND on o1) /\ ~(AEND on o1 = BASE on) /\
           (!o2. AEND on o1 = AEND on o2 <=> (o1 <=> o2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[AEND; BASE; COLOUR] THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN
  BOOL_CASES_TAC `on:bool` THEN BOOL_CASES_TAC `o1:bool` THEN
  TRY(BOOL_CASES_TAC `o2:bool`) THEN CONV_TAC INT_REDUCE_CONV);;

let MS_IN = prove
 (`!k I0 J S i j s. ((j,i),s) IN MS k I0 J S <=>
                    ?h. h < k /\ j = J h /\ i = I0 h /\ (s <=> S h)`,
  REWRITE_TAC[MS; IN_ELIM_THM; PAIR_EQ] THEN MESON_TAC[]);;

let UM_FITS = prove
 (`!on r k I0 J S O. MATCHOK r k I0 J
     ==> FITS r (BASE on)
              (\p. if p < r then UM on k I0 J S O p else &0)
              (MS k I0 J S)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FITS; MS_IN] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`on:bool`; `S:num->bool`; `O:num->bool`] o
    MATCH_MP (REWRITE_RULE[RIGHT_IMP_FORALL_THM]
      (GENL [`r:num`; `k:num`; `I0:num->num`; `J:num->num`; `on:bool`;
             `S:num->bool`; `O:num->bool`] (SPEC_ALL UM_AT)))) THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN SIMP_TAC[] THEN DISCH_TAC THEN EQ_TAC THENL
     [GEN_REWRITE_TAC I [GSYM CONTRAPOS_THM] THEN
      REWRITE_TAC[NOT_EXISTS_THM] THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC UM_OTHER THEN ASM_MESON_TAC[];
      REWRITE_TAC[LEFT_OR_DISTRIB] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[BEND; AEND_COLOUR]];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i < r /\ j < r:num` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[MATCHOK]) THEN
      ASM_MESON_TAC[LT_TRANS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[BEND; AEND_COLOUR] THEN CONV_TAC TAUT]);;

(* ------------------------------------------------------------------------- *)
(* The record of a signed matching: its codes are the values of the          *)
(* colourings that fit (and that have 0 for the last edge of the ring).      *)
(* ------------------------------------------------------------------------- *)

let TT = new_definition
 `TT (I0:num->num) (J:num->num) (S:num->bool) h =
    &3 pow (I0 h) + (if S h then &3 pow (J h) else --(&3 pow (J h))):int`;;

let CH = new_definition
 `CH on I0 J S h = if on then TT I0 J S h else &2 * TT I0 J S h`;;

let COL = new_recursive_definition num_RECURSION
 `(COL r on (I0:num->num) (J:num->num) (S:num->bool) 0 =
     if on then VAL r (\i. &1) else &0) /\
  (COL r on I0 J S (SUC k) =
     COL r on I0 J S k +
     (if on then --(&3 pow (I0 k)) -
                 (if S k then &3 pow (J k) else &2 * &3 pow (J k))
      else TT I0 J S k))`;;

let CSUM = new_recursive_definition num_RECURSION
 `(CSUM (ch:num->int) (O:num->bool) 0 = &0) /\
  (CSUM ch O (SUC n) = CSUM ch O n + (if O n then ch n else &0))`;;

let VAL_ZERO = prove
 (`!n. VAL n (\i. &0) = &0`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[VAL] THEN INT_ARITH_TAC);;

let VAL_UM = prove
 (`!on r I0 J S O k. MATCHOK r k I0 J
     ==> VAL r (UM on k I0 J S O) =
         COL r on I0 J S k - CSUM (CH on I0 J S) O k`,
  REPEAT GEN_TAC THEN SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[UM; COL; CSUM; BASE] THEN
    COND_CASES_TAC THEN REWRITE_TAC[VAL_ZERO; INT_SUB_RZERO]; ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP MATCHOK_SUC) THEN
  SUBGOAL_THEN `UM on (SUC k) I0 J S O =
    \p. if p = J k then BEND on (S k) (O k)
        else (\p. if p = I0 k then AEND on (O k)
                  else UM on k I0 J S O p) p`
  SUBST1_TAC THENL [REWRITE_TAC[UM]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `\p. if p = (I0:num->num) k then AEND on (O k)
                              else UM on k I0 J S O p`;
                `(J:num->num) k`; `BEND on (S(k:num)) (O k)`] VAL_UPD) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LT_TRANS]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`r:num`; `UM on k I0 J S O`; `(I0:num->num) k`;
                `AEND on (O(k:num))`] VAL_UPD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `UM on k I0 J S O (I0 k) = BASE on /\
                UM on k I0 J S O (J k) = BASE on` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC UM_OTHER THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `a < b ==> ~(a = b:num)`] THEN
  REWRITE_TAC[COL; CSUM; CH; TT; BEND; AEND; BASE] THEN
  BOOL_CASES_TAC `on:bool` THEN BOOL_CASES_TAC `(S:num->bool) k` THEN
  BOOL_CASES_TAC `(O:num->bool) k` THEN REWRITE_TAC[] THEN
  INT_ARITH_TAC);;

let CSUM_EXT = prove
 (`!ch O O' n. (!h. h < n ==> (O h <=> O' h)) ==> CSUM ch O n = CSUM ch O' n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[CSUM; LT] THEN DISCH_TAC THEN BINOP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]; ASM_SIMP_TAC[]]);;

let MEM_CODES = prove
 (`!col ch n e. MEM e (CODES col ch n) <=>
                ?O. e = col - CSUM (\h. ch (h + 2)) O n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[CODES; MEM; CSUM; INT_SUB_RZERO] THEN
  ASM_REWRITE_TAC[MEM_APPEND; MEM_MAP] THEN EQ_TAC THENL
   [DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_TAC `O:num->bool`)
      (X_CHOOSE_THEN `e':int` (CONJUNCTS_THEN2
        (X_CHOOSE_TAC `O:num->bool`) SUBST1_TAC))) THENL
     [EXISTS_TAC `\h. h < n /\ (O:num->bool) h`;
      EXISTS_TAC `\h. h = n \/ (O:num->bool) h`] THEN
    REWRITE_TAC[LT_REFL] THENL
     [SUBGOAL_THEN `CSUM (\h. ch (h + 2)) (\h. h < n /\ O h) n =
                    CSUM (\h. ch (h + 2)) O n` SUBST1_TAC;
      SUBGOAL_THEN `CSUM (\h. ch (h + 2)) (\h. h = n \/ O h) n =
                    CSUM (\h. ch (h + 2)) O n` SUBST1_TAC] THEN
    TRY(MATCH_MP_TAC CSUM_EXT THEN SIMP_TAC[] THEN
        MESON_TAC[LT_REFL]) THEN
    ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `O:num->bool` SUBST1_TAC) THEN
    ASM_CASES_TAC `(O:num->bool) n` THEN ASM_REWRITE_TAC[] THENL
     [DISJ2_TAC THEN
      EXISTS_TAC `col - CSUM (\h. ch (h + 2)) O n` THEN
      CONJ_TAC THENL [MESON_TAC[]; INT_ARITH_TAC];
      DISJ1_TAC THEN EXISTS_TAC `O:num->bool` THEN INT_ARITH_TAC]]);;

(* the choices as the program has them: ch i for 2 <= i *)

let CHI = new_definition
 `CHI on I0 J S i = CH on I0 J S (i - 2)`;;

let MEM_CODES_CHI = prove
 (`!col on I0 J S n e. MEM e (CODES col (CHI on I0 J S) n) <=>
                       ?O. e = col - CSUM (CH on I0 J S) O n`,
  REWRITE_TAC[MEM_CODES; CHI; ADD_SUB; ETA_AX]);;

(* the last match (if any) contains the last edge of the ring iff on *)

let LASTOK = new_definition
 `LASTOK r on k (I0:num->num) (J:num->num) <=>
    if on then 0 < k /\ I0 (k - 1) = r - 1
    else !h. h < k ==> ~(I0 h = r - 1) /\ ~(J h = r - 1)`;;

let CODE_FITS = prove
 (`!r on k I0 J S e.
     0 < r /\ MATCHOK r k I0 J /\ LASTOK r on k I0 J /\
     MEM e (CODES (COL r on I0 J S k) (CHI on I0 J S) (k - 1))
     ==> ?u. u IN RING_COLOURINGS r /\ u (r - 1) = &0 /\ VAL r u = e /\
             FITS r (BASE on) u (MS k I0 J S)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_CODES_CHI] THEN STRIP_TAC THEN
  ABBREV_TAC `O' = \h. h < k - 1 /\ (O:num->bool) h` THEN
  EXISTS_TAC `\p. if p < r then UM on k I0 J S O' p else &0` THEN
  ASM_SIMP_TAC[UM_FITS] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[RING_COLOUR] THEN GEN_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[UM_COLOUR];
    ASM_SIMP_TAC[ARITH_RULE `0 < r ==> r - 1 < r`] THEN
    UNDISCH_TAC `LASTOK r on k I0 J` THEN REWRITE_TAC[LASTOK] THEN
    COND_CASES_TAC THENL
     [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (SUBST1_TAC o SYM)) THEN
      MP_TAC(SPECL [`on:bool`; `r:num`; `k:num`; `I0:num->num`; `J:num->num`;
                    `S:num->bool`; `O':num->bool`] UM_AT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `k - 1`) THEN
      ASM_SIMP_TAC[ARITH_RULE `0 < r ==> r - 1 < r`] THEN
      DISCH_THEN(K ALL_TAC) THEN EXPAND_TAC "O'" THEN
      REWRITE_TAC[LT_REFL; AEND];
      DISCH_TAC THEN
      MP_TAC(SPECL [`on:bool`; `k:num`; `I0:num->num`; `J:num->num`;
        `S:num->bool`; `O':num->bool`; `r - 1`] UM_OTHER) THEN
      ASM_REWRITE_TAC[BASE] THEN ASM_MESON_TAC[]];
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `VAL r (UM on k I0 J S O')` THEN
    CONJ_TAC THENL [MATCH_MP_TAC VAL_EXT THEN SIMP_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[VAL_UM] THEN AP_TERM_TAC THEN
    ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[CSUM; ARITH] THEN
    SUBGOAL_THEN `?n. k = SUC n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
     [ASM_MESON_TAC[num_CASES]; ALL_TAC] THEN
    REWRITE_TAC[CSUM; SUC_SUB1] THEN EXPAND_TAC "O'" THEN
    REWRITE_TAC[SUC_SUB1; LT_REFL; INT_ADD_RID] THEN
    MATCH_MP_TAC CSUM_EXT THEN SIMP_TAC[]]);;

let MATCHOK_LT = prove
 (`!r k I0 J. MATCHOK r k I0 J ==> !h. h < k ==> I0 h < r /\ J h < r`,
  REWRITE_TAC[MATCHOK] THEN MESON_TAC[LT_TRANS]);;

let FITS_MS = prove
 (`!r x u k I0 J S. MATCHOK r k I0 J /\ FITS r x u (MS k I0 J S)
     ==> (!h. h < k ==> ~(u (I0 h) = x) /\ ~(u (J h) = x) /\
                        (u (J h) = u (I0 h) <=> S h)) /\
         (!i. i < r /\ (!h. h < k ==> ~(i = I0 h) /\ ~(i = J h))
              ==> u i = x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FITS; MS_IN; MATCHOK] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "b"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `h:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `I0 (h:num) < r /\ J h < r:num` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[LT_TRANS]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [REMOVE_THEN "a" (MP_TAC o SPEC `(I0:num->num) h`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC [`(J:num->num) h`; `(S:num->bool) h`] THEN
      DISJ2_TAC THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "a" (MP_TAC o SPEC `(J:num->num) h`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MAP_EVERY EXISTS_TAC [`(I0:num->num) h`; `(S:num->bool) h`] THEN
      DISJ1_TAC THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "b" MATCH_MP_TAC THEN EXISTS_TAC `h:num` THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REMOVE_THEN "a" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `~q ==> (~p <=> q) ==> p`) THEN
    ASM_MESON_TAC[]]);;

let FITS_CODE = prove
 (`!r on k I0 J S u.
     0 < r /\ MATCHOK r k I0 J /\ LASTOK r on k I0 J /\
     u IN RING_COLOURINGS r /\ u (r - 1) = &0 /\
     FITS r (BASE on) u (MS k I0 J S) /\
     (~on ==> 0 < k /\ u (I0 (k - 1)) = &1)
     ==> MEM (VAL r u)
             (CODES (COL r on I0 J S k) (CHI on I0 J S) (k - 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MEM_CODES_CHI] THEN
  EXISTS_TAC `\h. u ((I0:num->num) h) = -- &1` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP MATCHOK_LT) THEN
  MP_TAC(SPECL [`r:num`; `BASE on`; `u:num->int`; `k:num`; `I0:num->num`;
                `J:num->num`; `S:num->bool`] FITS_MS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `!h:num. h < k ==> COLOUR (u (I0 h:num)) /\ COLOUR (u (J h))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RING_LT THEN EXISTS_TAC `r:num` THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < k ==> ~(u ((I0:num->num) (k - 1)) = -- &1)`
  ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_CASES_TAC `on:bool` THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[LASTOK]) THEN
      UNDISCH_TAC `if on then 0 < k /\ I0 (k - 1) = r - 1
        else !h. h < k ==> ~(I0 h = r - 1) /\ ~(J h = r - 1)` THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_REWRITE_TAC[] THEN INT_ARITH_TAC;
      ASM_SIMP_TAC[] THEN INT_ARITH_TAC]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `VAL r (UM on k I0 J S (\h. u ((I0:num->num) h) = -- &1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VAL_EXT THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `?h:num. h < k /\ (i:num = I0 h \/ i = J h)` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `h:num` (CONJUNCTS_THEN2 ASSUME_TAC
        ASSUME_TAC)) THEN
      MP_TAC(SPECL [`on:bool`; `r:num`; `k:num`; `I0:num->num`; `J:num->num`;
        `S:num->bool`; `\h. u ((I0:num->num) h) = -- &1`] UM_AT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `h:num`) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(u (I0 (h:num):num) = BASE on) /\
        ~(u (J h:num) = BASE on) /\
        (u (J h) = u (I0 h) <=> S h) /\ COLOUR (u (I0 h)) /\
        COLOUR (u (J h))` MP_TAC THENL
       [ASM_SIMP_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
      ASM_REWRITE_TAC[COLOUR; BEND; AEND; BASE] THEN
      BOOL_CASES_TAC `on:bool` THEN BOOL_CASES_TAC `(S:num->bool) h` THEN
      REWRITE_TAC[] THEN STRIP_TAC THEN
      REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV;
      MP_TAC(SPECL [`on:bool`; `k:num`; `I0:num->num`; `J:num->num`;
        `S:num->bool`; `\h. u ((I0:num->num) h) = -- &1`; `i:num`]
        UM_OTHER) THEN
      RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM; DE_MORGAN_THM;
        TAUT `~(a /\ (b \/ c)) <=> a ==> ~b /\ ~c`]) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ASM_SIMP_TAC[VAL_UM] THEN AP_TERM_TAC THEN
    ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[CSUM; ARITH] THEN
    SUBGOAL_THEN `?n. k = SUC n` (X_CHOOSE_THEN `n:num` SUBST_ALL_TAC) THENL
     [MP_TAC(SPEC `k:num` num_CASES) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CSUM; SUC_SUB1] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SUC_SUB1; LT_0]) THEN
    ASM_REWRITE_TAC[INT_ADD_RID]]);;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The scan of the digits f 0, ..., f (r - 1): 1 is the first edge of a      *)
(* match, 2 the second one, 0 an unmatched edge.  The state is the stack     *)
(* (its height sp and the edges ST h on it) and the matches so far.          *)
(* ------------------------------------------------------------------------- *)

let SCAN = new_recursive_definition num_RECURSION
 `(SCAN f 0 = SOME (0,(\h:num. 0),0,(\h:num. 0),(\h:num. 0))) /\
  (SCAN f (SUC i) = OBIND (SCAN f i) (\(sp,ST,k,I0,J).
     if f i = 1 then SOME (sp + 1,UPD ST sp i,k,I0,J)
     else if f i = 2
     then if sp = 0 then NONE
          else SOME (sp - 1,ST,k + 1,UPD I0 k i,UPD J k (ST (sp - 1)))
     else SOME (sp,ST,k,I0,J)))`;;

let SCAN_EXT = prove
 (`!f g n. (!i. i < n ==> f i = g i) ==> SCAN f n = SCAN g n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SCAN; LT] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `SCAN f n = SCAN g n /\ f n = (g:num->num) n`
   (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ALL_TAC] THEN ASM_SIMP_TAC[]);;

(* what holds for all digits *)

let SCANOK = new_definition
 `SCANOK f i (sp,ST,k,I0,J) <=>
    sp + 2 * k <= i /\
    (!h. h < sp ==> ST h < i /\ f (ST h) = 1) /\
    (!h g. h < g /\ g < sp ==> ST h < ST g) /\
    (!h. h < k ==> J h < I0 h /\ I0 h < i /\ f (I0 h) = 2 /\ f (J h) = 1) /\
    (!h g. h < k /\ g < k /\ ~(h = g) ==> ~(I0 h = I0 g) /\ ~(J h = J g)) /\
    (!h g. h < sp /\ g < k ==> ~(ST h = J g)) /\
    (0 < i /\ f (i - 1) = 2 ==> 0 < k /\ I0 (k - 1) = i - 1)`;;

let SCANOK_START = prove
 (`!f. SCANOK f 0 (0,(\h. 0),0,(\h. 0),(\h. 0))`,
  REWRITE_TAC[SCANOK; LT; ARITH]);;

let SCANOK_PUSH = prove
 (`!f i sp ST k I0 J. SCANOK f i (sp,ST,k,I0,J) /\ f i = 1
     ==> SCANOK f (SUC i) (sp + 1,UPD ST sp i,k,I0,J)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SCANOK; UPD] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUC_SUB1; ARITH_EQ] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    X_GEN_TAC `h:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[LT] THEN ASM_MESON_TAC[ARITH_RULE
      `h < sp + 1 /\ ~(h = sp) ==> h < sp`];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `~(h:num = sp) /\ h < sp` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ASM_SIMP_TAC[LT];
    REPEAT GEN_TAC THEN STRIP_TAC THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[LT_ANTISYM; LT_TRANS];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_ARITH_TAC]]);;

let SCANOK_SKIP = prove
 (`!f i sp ST k I0 J. SCANOK f i (sp,ST,k,I0,J) /\ ~(f i = 2)
     ==> SCANOK f (SUC i) (sp,ST,k,I0,J)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SCANOK] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUC_SUB1] THEN ASM_SIMP_TAC[LT] THEN ASM_ARITH_TAC);;

let SCANOK_POP = prove
 (`!f i sp ST k I0 J. SCANOK f i (sp,ST,k,I0,J) /\ f i = 2 /\ ~(sp = 0)
     ==> SCANOK f (SUC i)
           (sp - 1,ST,k + 1,UPD I0 k i,UPD J k (ST (sp - 1)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SCANOK; UPD] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ST (sp - 1) < i /\ f (ST (sp - 1):num) = 1`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[SUC_SUB1; ADD_SUB; ARITH_RULE `0 < k + 1`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    X_GEN_TAC `h:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `h < sp:num` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[LT]];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `h:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[LT] THEN
    SUBGOAL_THEN `h < k:num` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`h:num`; `g:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `h:num = k` THEN ASM_CASES_TAC `g:num = k` THEN
    ASM_REWRITE_TAC[] THENL
     [ASM_MESON_TAC[];
      SUBGOAL_THEN `g < k /\ sp - 1 < sp` STRIP_ASSUME_TAC THENL
       [NARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[LT_REFL]; ASM_SIMP_TAC[]];
      SUBGOAL_THEN `h < k /\ sp - 1 < sp` STRIP_ASSUME_TAC THENL
       [NARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[LT_REFL]; ASM_MESON_TAC[]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    MAP_EVERY X_GEN_TAC [`h:num`; `g:num`] THEN STRIP_TAC THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `(ST:num->num) h < ST (sp - 1)` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ARITH_TAC];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let SCAN_OK = prove
 (`!f i sp ST k I0 J. SCAN f i = SOME (sp,ST,k,I0,J)
                      ==> SCANOK f i (sp,ST,k,I0,J)`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[SCAN] THENL
   [REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[SCANOK_START]; ALL_TAC] THEN
  REWRITE_TAC[OBIND_SOME; EXISTS_PAIR_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `sp0:num` (X_CHOOSE_THEN `ST0:num->num`
   (X_CHOOSE_THEN `k0:num` (X_CHOOSE_THEN `I1:num->num`
     (X_CHOOSE_THEN `J1:num->num` (CONJUNCTS_THEN2
       (ANTE_RES_THEN ASSUME_TAC) MP_TAC)))))) THEN
  REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[injectivity "option"; distinctness "option"; PAIR_EQ] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN (SUBST1_TAC o SYM)) THENL
   [MATCH_MP_TAC SCANOK_PUSH; MATCH_MP_TAC SCANOK_POP;
    MATCH_MP_TAC SCANOK_SKIP] THEN
  ASM_REWRITE_TAC[]);;

let SCAN_MATCH = prove
 (`!f r ST k I0 J. 0 < r /\ SCAN f r = SOME (0,ST,k,I0,J)
     ==> MATCHOK r k I0 J /\ LASTOK r (f (r - 1) = 2) k I0 J /\ 2 * k <= r`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (MP_TAC o MATCH_MP SCAN_OK)) THEN
  REWRITE_TAC[SCANOK; MATCHOK; LASTOK; LT; ADD_CLAUSES] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `f ((I0:num->num) h) = 2 /\ f ((J:num->num) g) = 1`
    MP_TAC THENL [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[] THEN ARITH_TAC];
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `h:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `J h < I0 h /\ I0 h < r /\ f (I0 (h:num):num) = 2`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The digits of a signed matching: the scan finds its matches.              *)
(* ------------------------------------------------------------------------- *)

let DGM = new_definition
 `DGM (M:(num#num)#bool->bool) i =
    if ?j s. ((j,i),s) IN M then 2
    else if ?j s. ((i,j),s) IN M then 1 else 0`;;

let MATCHING_TWO = prove
 (`!r M. SIGNED_MATCHING r M
         ==> !j i s j' i' s'. ((j,i),s) IN M ==> ((j',i'),s') IN M
             ==> (i = i' \/ j = j' ==> j = j' /\ i = i' /\ (s <=> s')) /\
                 ~(i = j') /\ ~(j < j' /\ j' < i /\ i < i')`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SIGNED_MATCHING] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "lt") (LABEL_TAC "m")) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  USE_THEN "lt" (MP_TAC o SPECL [`j:num`; `i:num`; `s:bool`]) THEN
  USE_THEN "lt" (MP_TAC o SPECL [`j':num`; `i':num`; `s':bool`]) THEN
  USE_THEN "m" (MP_TAC o SPECL [`j:num`; `i:num`; `s:bool`; `j':num`;
                                `i':num`; `s':bool`]) THEN
  REMOVE_THEN "lt" (K ALL_TAC) THEN REMOVE_THEN "m" (K ALL_TAC) THEN
  ASM_REWRITE_TAC[PAIR_EQ] THEN
  ASM_CASES_TAC `j:num = j' /\ i:num = i' /\ (s <=> s')` THENL
   [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~((j:num = j' /\ i:num = i') /\ (s <=> s'))`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN ARITH_TAC);;

let PUSH_SET = prove
 (`!ST sp i j. (?h. h < sp + 1 /\ UPD ST sp i h = j) <=>
               (?h. h < sp /\ ST h = j) \/ j = i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[UPD] THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `h:num` MP_TAC) THEN
    ASM_CASES_TAC `h:num = sp` THEN ASM_REWRITE_TAC[] THENL
     [MESON_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN DISJ1_TAC THEN EXISTS_TAC `h:num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `h:num`
      STRIP_ASSUME_TAC) ASSUME_TAC) THENL
     [EXISTS_TAC `h:num` THEN
      SUBGOAL_THEN `~(h = sp:num) /\ h < sp + 1` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
      EXISTS_TAC `sp:num` THEN
      ASM_REWRITE_TAC[ARITH_RULE `sp < sp + 1`]]]);;

let TWO a b =
  USE_THEN "m" (fun th -> MP_TAC(MATCH_MP (MATCH_MP th (ASSUME a))
                                          (ASSUME b)));;

let SCAN_FINDS = prove
 (`!r M. SIGNED_MATCHING r M
     ==> !i. ?sp ST k I0 J.
            SCAN (DGM M) i = SOME (sp,ST,k,I0,J) /\
            (!j. (?h. h < sp /\ ST h = j) <=>
                 j < i /\ ?i' s. ((j,i'),s) IN M /\ i <= i') /\
            (!j i'. (?h. h < k /\ J h = j /\ I0 h = i') <=>
                    i' < i /\ ?s. ((j,i'),s) IN M)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th ->
    LABEL_TAC "m" (MATCH_MP MATCHING_TWO th) THEN
    LABEL_TAC "lt" (CONJUNCT1 (REWRITE_RULE[SIGNED_MATCHING] th))) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[SCAN; injectivity "option"; PAIR_EQ] THEN
    REPEAT(EXISTS_TAC `0` ORELSE EXISTS_TAC `\h:num. 0`) THEN
    REWRITE_TAC[LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `sp:num` (X_CHOOSE_THEN `ST:num->num`
   (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `I0:num->num`
    (X_CHOOSE_THEN `J:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "mt")))))))) THEN
  ASM_REWRITE_TAC[SCAN; OBIND] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SCAN_OK) THEN REWRITE_TAC[SCANOK] THEN
  STRIP_TAC THEN
  ASM_CASES_TAC `?j s. ((j,i),s) IN (M:(num#num)#bool->bool)` THENL
   [SUBGOAL_THEN `DGM M i = 2` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[DGM]; ALL_TAC] THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `j0:num` (X_CHOOSE_TAC `s0:bool`)) THEN
    SUBGOAL_THEN `?h0. h0 < sp /\ (ST:num->num) h0 = j0`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
    SUBGOAL_THEN `(ST:num->num) (sp - 1) = j0` ASSUME_TAC THENL
     [ASM_CASES_TAC `h0 = sp - 1` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(ST:num->num) h0 < ST (sp - 1) /\ sp - 1 < sp`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC; ALL_TAC] THEN
        NARITH_TAC; ALL_TAC] THEN
      USE_THEN "st" (MP_TAC o SPEC `(ST:num->num) (sp - 1)`) THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p <=> q) ==> r`) THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
        (X_CHOOSE_THEN `i1:num` (X_CHOOSE_THEN `s1:bool`
          STRIP_ASSUME_TAC))) THEN
      TWO `((j0,i),s0) IN (M:(num#num)#bool->bool)`
          `((ST (sp - 1):num,i1),s1) IN (M:(num#num)#bool->bool)` THEN
      NARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(sp = 0)` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_EQ; injectivity "option"; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC [`sp - 1`; `ST:num->num`; `k + 1`;
      `UPD I0 k i`; `UPD J k j0`] THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN
      SUBGOAL_THEN `(?h. h < sp - 1 /\ ST h = j:num) <=>
                    (?h. h < sp /\ ST h = j) /\ ~(j = j0)` SUBST1_TAC THENL
       [EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THEN
          CONJ_TAC THENL
           [EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN NARITH_TAC;
            SUBGOAL_THEN `(ST:num->num) h < ST (sp - 1)` MP_TAC THENL
             [FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
              ASM_REWRITE_TAC[] THEN ARITH_TAC]];
          DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `h:num`
            STRIP_ASSUME_TAC) ASSUME_TAC) THEN
          EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[] THEN
          ASM_CASES_TAC `h = sp - 1` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
          NARITH_TAC]; ALL_TAC] THEN
      USE_THEN "st" (fun th -> REWRITE_TAC[th]) THEN EQ_TAC THENL
       [DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `i1:num` (X_CHOOSE_THEN `s1:bool`
            STRIP_ASSUME_TAC))) ASSUME_TAC) THEN
        CONJ_TAC THENL [NARITH_TAC; ALL_TAC] THEN
        MAP_EVERY EXISTS_TAC [`i1:num`; `s1:bool`] THEN
        ASM_REWRITE_TAC[] THEN
        TWO `((j0,i),s0) IN (M:(num#num)#bool->bool)`
            `((j,i1),s1) IN (M:(num#num)#bool->bool)` THEN
        NARITH_TAC;
        DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
          (X_CHOOSE_THEN `i1:num` (X_CHOOSE_THEN `s1:bool`
            STRIP_ASSUME_TAC))) THEN
        TWO `((j0,i),s0) IN (M:(num#num)#bool->bool)`
            `((j,i1),s1) IN (M:(num#num)#bool->bool)` THEN
        DISCH_THEN(fun th -> MP_TAC th THEN ASSUME_TAC th) THEN
        SUBGOAL_THEN `~(i:num = i1)` ASSUME_TAC THENL
         [NARITH_TAC; ALL_TAC] THEN
        STRIP_TAC THEN CONJ_TAC THENL
         [CONJ_TAC THENL [NARITH_TAC; ALL_TAC] THEN
          MAP_EVERY EXISTS_TAC [`i1:num`; `s1:bool`] THEN
          ASM_REWRITE_TAC[] THEN NARITH_TAC;
          ASM_MESON_TAC[]]];
      MAP_EVERY X_GEN_TAC [`j:num`; `i':num`] THEN
      SUBGOAL_THEN
       `(?h. h < k + 1 /\ UPD J k j0 h = j /\ UPD I0 k i h = i') <=>
        (?h. h < k /\ J h = j /\ I0 h = i') \/ j = j0 /\ i' = i`
      SUBST1_TAC THENL
       [REWRITE_TAC[ARITH_RULE `h < k + 1 <=> h = k \/ h < k`; UPD] THEN
        EQ_TAC THENL
         [DISCH_THEN(X_CHOOSE_THEN `h:num` STRIP_ASSUME_TAC) THENL
           [DISJ2_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
            ASM_REWRITE_TAC[];
            DISJ1_TAC THEN EXISTS_TAC `h:num` THEN
            REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
              is_eq (concl th) && is_cond (lhs (concl th))))) THEN
            SUBGOAL_THEN `~(h = k:num)` ASSUME_TAC THENL
             [NARITH_TAC; ASM_REWRITE_TAC[]] THEN
            REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]];
          DISCH_THEN(DISJ_CASES_THEN2 (X_CHOOSE_THEN `h:num`
            STRIP_ASSUME_TAC) STRIP_ASSUME_TAC) THENL
           [EXISTS_TAC `h:num` THEN
            SUBGOAL_THEN `~(h = k:num)` ASSUME_TAC THENL
             [NARITH_TAC; ASM_REWRITE_TAC[]];
            EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]]; ALL_TAC] THEN
      USE_THEN "mt" (fun th -> REWRITE_TAC[th; LT]) THEN
      ASM_CASES_TAC `i':num = i` THENL
       [ASM_REWRITE_TAC[LT_REFL] THEN EQ_TAC THENL
         [DISCH_THEN SUBST1_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        DISCH_THEN(X_CHOOSE_TAC `s1:bool`) THEN
        TWO `((j0,i),s0) IN (M:(num#num)#bool->bool)`
            `((j,i),s1) IN (M:(num#num)#bool->bool)` THEN
        MESON_TAC[];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j i'. (i' < SUC i /\ ?s. ((j,i'),s) IN M) <=>
                       i' < i /\ ?s. ((j,i'),s) IN (M:(num#num)#bool->bool)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LT] THEN
    ASM_CASES_TAC `i':num = i` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(?j s. ((j,i),s) IN (M:(num#num)#bool->bool))` THEN
    MESON_TAC[LT_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `!j i' s. ((j,i'),s) IN M /\ i <= i' <=>
                         ((j,i'),s) IN (M:(num#num)#bool->bool) /\ i < i'`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN ASM_CASES_TAC `i':num = i` THENL
     [ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(?j s. ((j,i),s) IN (M:(num#num)#bool->bool))` THEN
    MESON_TAC[LT_REFL];
      AP_TERM_TAC THEN UNDISCH_TAC `~(i':num = i)` THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `?j s. ((i,j),s) IN (M:(num#num)#bool->bool)` THENL
   [SUBGOAL_THEN `DGM M i = 1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[DGM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[injectivity "option"; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC [`sp + 1`; `UPD ST sp i`; `k:num`; `I0:num->num`;
      `J:num->num`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN
    REWRITE_TAC[PUSH_SET] THEN
    ASM_REWRITE_TAC[LT] THEN
    ASM_CASES_TAC `j:num = i` THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(X_CHOOSE_THEN `j1:num` (X_CHOOSE_TAC `s1:bool`)) THEN
      MAP_EVERY EXISTS_TAC [`j1:num`; `s1:bool`] THEN
      ASM_REWRITE_TAC[LE_SUC_LT] THEN
      USE_THEN "lt" (MP_TAC o C MATCH_MP
        (ASSUME `((i,j1),s1) IN (M:(num#num)#bool->bool)`)) THEN
      SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LE_SUC_LT];
    SUBGOAL_THEN `DGM M i = 0` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[DGM]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ARITH_EQ; injectivity "option"; PAIR_EQ] THEN
    MAP_EVERY EXISTS_TAC [`sp:num`; `ST:num->num`; `k:num`; `I0:num->num`;
      `J:num->num`] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN REWRITE_TAC[LT] THEN
    ASM_CASES_TAC `j:num = i` THENL
     [ASM_REWRITE_TAC[LT_REFL] THEN
      UNDISCH_TAC `~(?j s. ((i,j),s) IN (M:(num#num)#bool->bool))` THEN
      MESON_TAC[];
      ASM_REWRITE_TAC[LE_SUC_LT]]]);;

let DIG = new_definition `DIG w i = (w DIV 3 EXP i) MOD 3`;;

let DIG_EXISTS = prove
 (`!f. (!i:num. f i < 3)
       ==> !n. ?w. w < 3 EXP n /\ !i. i < n ==> DIG w i = f i`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [EXISTS_TAC `0` THEN REWRITE_TAC[EXP; LT] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `w + 3 EXP n * f (n:num)` THEN
  FIRST_X_ASSUM(ASSUME_TAC o SPEC `n:num` o
    check (fun th -> not (is_imp (snd (strip_forall (concl th)))))) THEN
  CONJ_TAC THENL
   [REWRITE_TAC[EXP] THEN
    SUBGOAL_THEN `3 EXP n * f (n:num) <= 3 EXP n * 2` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_LCANCEL] THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[LT] THEN X_GEN_TAC `i:num` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC) THENL
   [REWRITE_TAC[DIG] THEN
    ASM_SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; DIV_LT; ADD_CLAUSES;
                 MOD_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `DIG (w + 3 EXP n * f (n:num)) i = DIG w i`
   (fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[DIG] THEN
  SUBGOAL_THEN `?d. n = i + SUC d` (X_CHOOSE_THEN `d:num` SUBST1_TAC) THENL
   [EXISTS_TAC `n - i - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[EXP_ADD; EXP; GSYM MULT_ASSOC] THEN
  SIMP_TAC[DIV_MULT_ADD; EXP_EQ_0; ARITH_EQ; MOD_MULT_ADD]);;

let DIG_TOP = prove
 (`!r w. 0 < r /\ w < 3 EXP r
         ==> (DIG w (r - 1) = 2 <=> 2 * 3 EXP (r - 1) <= w)`,
  REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `r:num` num_CASES) THEN
  REWRITE_TAC[LT_REFL; SUC_SUB1; LT_0; EXP; DIG] THEN DISCH_TAC THEN
  SUBGOAL_THEN `w DIV 3 EXP n < 3` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  MP_TAC(SPECL [`3 EXP n`; `w:num`; `2`] LE_RDIV_EQ) THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[ARITH_RULE `a * 2 = 2 * a`] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `w DIV 3 EXP n < 3` THEN ARITH_TAC);;

let DIG_ZERO = prove
 (`!i. DIG 0 i = 0`,
  REWRITE_TAC[DIG; DIV_0; MOD_0]);;

(* every signed matching is found from some number w *)

let MATCHING_SCAN = prove
 (`!r M. 0 < r /\ SIGNED_MATCHING r M
     ==> ?w ST k I0 J S.
           w < 3 EXP r /\ SCAN (DIG w) r = SOME (0,ST,k,I0,J) /\
           MS k I0 J S = M /\ (0 < k ==> 0 < w) /\
           (DIG w (r - 1) = 2 <=> ?j s. ((j,r - 1),s) IN M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `DGM M` DIG_EXISTS) THEN ANTS_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[DGM] THEN
    REPEAT COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` STRIP_ASSUME_TAC o SPEC `r:num`) THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:num` o MATCH_MP SCAN_FINDS) THEN
  DISCH_THEN(X_CHOOSE_THEN `sp:num` (X_CHOOSE_THEN `ST:num->num`
   (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `I0:num->num`
    (X_CHOOSE_THEN `J:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
     (CONJUNCTS_THEN2 (LABEL_TAC "st") (LABEL_TAC "mt")))))))) THEN
  SUBGOAL_THEN `!j i s. ((j,i),s) IN (M:(num#num)#bool->bool)
                        ==> j < i /\ i < r`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o
      GEN_REWRITE_RULE I [SIGNED_MATCHING]) THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `sp = 0` SUBST_ALL_TAC THENL
   [ASM_CASES_TAC `sp = 0` THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "st" (MP_TAC o SPEC `(ST:num->num) 0`) THEN
    MATCH_MP_TAC(TAUT `p /\ ~q ==> (p <=> q) ==> r`) THEN CONJ_TAC THENL
     [EXISTS_TAC `0` THEN ASM_SIMP_TAC[LT_NZ];
      ASM_MESON_TAC[NOT_LE]]; ALL_TAC] THEN
  SUBGOAL_THEN `SCAN (DIG w) r = SOME (0,ST,k,I0,J)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC SCAN_EXT THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w:num`; `ST:num->num`; `k:num`; `I0:num->num`;
    `J:num->num`; `\h:num. ((J h,I0 h),T) IN (M:(num#num)#bool->bool)`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; MS_IN] THEN
    MAP_EVERY X_GEN_TAC [`j:num`; `i:num`; `s:bool`] THEN
    REMOVE_THEN "mt" (MP_TAC o SPECL [`j:num`; `i:num`]) THEN
    FIRST_ASSUM(MP_TAC o SPECL [`j:num`; `i:num`; `s:bool`; `j:num`; `i:num`;
      `~s`] o MATCH_MP MATCHING_TWO) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `i:num`]) THEN
    BOOL_CASES_TAC `s:bool` THEN MESON_TAC[];
    DISCH_TAC THEN REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP SCAN_OK) THEN
    REWRITE_TAC[SCANOK; DIG_ZERO; ARITH_EQ] THEN ASM_MESON_TAC[];
    ASM_SIMP_TAC[ARITH_RULE `0 < r ==> r - 1 < r`; DGM] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[ARITH_EQ]]);;

prioritize_int();;

(* ------------------------------------------------------------------------- *)
(* The colourings in a consistent set K get their marks.                     *)
(* ------------------------------------------------------------------------- *)

let CPERM_INVERSE = prove
 (`!f. CPERM f ==> ?g. CPERM g /\ (!x. COLOUR x ==> g (f x) = x) /\
                       (!x. COLOUR x ==> f (g x) = x)`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\y:int. if y = f (-- &1:int) then -- &1:int
                      else if y = f (&0:int) then &0 else &1` THEN
  UNDISCH_TAC `CPERM f` THEN
  REWRITE_TAC[CPERM_FINITE; FORALL_COLOUR] THEN
  REWRITE_TAC[COLOUR] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_neg o concl))) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC INT_REDUCE_CONV);;

let BASE_COLOUR = prove
 (`!on. COLOUR (BASE on)`,
  GEN_TAC THEN REWRITE_TAC[BASE; COLOUR] THEN COND_CASES_TAC THEN
  REWRITE_TAC[]);;

let CODES_LIVE = prove
 (`!r K L f x M on k I0 J S.
     0 < r /\ (!c. c IN K ==> L (IDX r c)) /\ CPERM f /\ COLOUR x /\
     f x = BASE on /\ SIGNED_MATCHING r M /\ MS k I0 J S = M /\
     (!c. c IN RING_COLOURINGS r /\ FITS r x c M ==> c IN K) /\
     MATCHOK r k I0 J /\ LASTOK r on k I0 J
     ==> !e. MEM e (CODES (COL r on I0 J S k) (CHI on I0 J S) (k - 1))
             ==> L (num_of_int (abs e))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r:num`; `on:bool`; `k:num`; `I0:num->num`; `J:num->num`;
                `S:num->bool`; `e:int`] CODE_FITS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:num->int` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `f:int->int` CPERM_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ACT r g u IN K` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ACT_RING] THEN
    SUBGOAL_THEN `x = g (BASE on):int` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; MATCH_MP_TAC FITS_ACT] THEN
    ASM_REWRITE_TAC[BASE_COLOUR] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
  SUBGOAL_THEN `ACT r f (ACT r g u) = u` ASSUME_TAC THENL
   [MATCH_MP_TAC ACT_ACT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `f:int->int`; `ACT r g u`] IDX_ACT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ACT_RING] THEN
    ASM_SIMP_TAC[ACT; ARITH_RULE `0 < r ==> r - 1 < r`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[COLOUR]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

(* the record of the matching M for a colouring c and the colour x *)

let RECORD_FOR = new_definition
 `RECORD_FOR r (L:num->bool) c on neg <=>
    ?w ST k I0 J S e.
       0 < w /\ w < 3 EXP r /\ SCAN (DIG w) r = SOME (0,ST,k,I0,J) /\
       (DIG w (r - 1) = 2 <=> on) /\
       MEM e (CODES (COL r on I0 J S k) (CHI on I0 J S) (k - 1)) /\
       num_of_int (abs e) = IDX r c /\ (on ==> (e < &0 <=> neg)) /\
       !e'. MEM e' (CODES (COL r on I0 J S k) (CHI on I0 J S) (k - 1))
            ==> L (num_of_int (abs e'))`;;

let MARK_GEN = prove
 (`!r K L c f x M on neg w ST k I0 J S.
     0 < r /\ w < 3 EXP r /\ SCAN (DIG w) r = SOME (0,ST,k,I0,J) /\
     MS k I0 J S = M /\ (0 < k ==> 0 < w) /\
     (DIG w (r - 1) = 2 <=> ?j s. ((j,r - 1),s) IN M) /\
     (!c. c IN K ==> L (IDX r c)) /\ c IN RING_COLOURINGS r /\
     CPERM f /\ COLOUR x /\ f x = BASE on /\ f (c (r - 1)) = &0 /\
     SIGNED_MATCHING r M /\ FITS r x c M /\
     (!c'. c' IN RING_COLOURINGS r /\ FITS r x c' M ==> c' IN K) /\
     (if on then (VAL r (ACT r f c) < &0 <=> neg)
      else 0 < k /\ f (c (I0 (k - 1))) = &1)
     ==> RECORD_FOR r L c on neg`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RECORD_FOR] THEN
  MP_TAC(SPECL [`DIG w`; `r:num`; `ST:num->num`; `k:num`; `I0:num->num`;
                `J:num->num`] SCAN_MATCH) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ACT r f c IN RING_COLOURINGS r /\ ACT r f c (r - 1) = &0 /\
                FITS r (BASE on) (ACT r f c) M` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ACT_RING] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[ACT; ARITH_RULE `0 < r ==> r - 1 < r`];
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand (concl th) = `BASE on`)) THEN
      MATCH_MP_TAC FITS_ACT THEN ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  ABBREV_TAC `u = ACT r f c` THEN
  SUBGOAL_THEN `(DIG w (r - 1) = 2 <=> on)`
   (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN
              FIRST_X_ASSUM(K ALL_TAC o check (fun t ->
                is_iff (concl t) && is_exists (rand (concl t)))) THEN
              ASSUME_TAC th) THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `FITS r (BASE on) u M` THEN REWRITE_TAC[FITS] THEN
    DISCH_THEN(MP_TAC o SPEC `r - 1` o CONJUNCT1) THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < r ==> r - 1 < r`] THEN
    SUBGOAL_THEN `!j s. ~(((r - 1,j),s) IN (M:(num#num)#bool->bool))`
     (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT STRIP_TAC THEN
      UNDISCH_TAC `SIGNED_MATCHING r M` THEN REWRITE_TAC[SIGNED_MATCHING] THEN
      DISCH_THEN(MP_TAC o SPECL [`r - 1`; `j:num`; `s:bool`] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[BASE] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC INT_REDUCE_CONV]; ALL_TAC] THEN
  SUBGOAL_THEN `0 < k` ASSUME_TAC THENL
   [ASM_CASES_TAC `on:bool` THENL
     [UNDISCH_TAC `LASTOK r on k I0 J` THEN
      ASM_REWRITE_TAC[LASTOK] THEN STRIP_TAC;
      UNDISCH_TAC `if on then (VAL r u < &0 <=> neg)
        else 0 < k /\ f (c ((I0:num->num) (k - 1)):int) = &1` THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`w:num`; `ST:num->num`; `k:num`; `I0:num->num`;
    `J:num->num`; `S:num->bool`; `VAL r u`] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    MATCH_MP_TAC FITS_CODE THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(ASSUME_TAC o EQF_INTRO) THEN
    UNDISCH_TAC `if on then (VAL r u < &0 <=> neg)
      else 0 < k /\ f (c ((I0:num->num) (k - 1)):int) = &1` THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "u" THEN REWRITE_TAC[ACT] THEN
    SUBGOAL_THEN `(I0:num->num) (k - 1) < r` ASSUME_TAC THENL
     [MATCH_MP_TAC(MESON[MATCHOK_LT]
       `MATCHOK r k I0 J /\ h < k ==> (I0:num->num) h < r`) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    EXPAND_TAC "u" THEN MATCH_MP_TAC IDX_ACT THEN ASM_REWRITE_TAC[];
    DISCH_THEN(ASSUME_TAC o EQT_INTRO) THEN
    UNDISCH_TAC `if on then (VAL r u < &0 <=> neg)
      else 0 < k /\ f (c ((I0:num->num) (k - 1)):int) = &1` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC CODES_LIVE THEN
    MAP_EVERY EXISTS_TAC [`K:(num->int)->bool`; `f:int->int`; `x:int`;
      `M:(num#num)#bool->bool`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

let CONSISTENT_AT = prove
 (`!r K c x. KOK r K /\ c IN K /\ COLOUR x
     ==> c IN RING_COLOURINGS r /\
         ?M. SIGNED_MATCHING r M /\ FITS r x c M /\
             !c'. c' IN RING_COLOURINGS r /\ FITS r x c' M ==> c' IN K`,
  REWRITE_TAC[KOK; CONSISTENT; SUBSET] THEN MESON_TAC[]);;

let ABS_NUM_ZERO = prove
 (`!e. num_of_int (abs e) = 0 <=> e = &0`,
  GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

let ZERO_COLOUR = prove
 (`COLOUR (&0) /\ COLOUR (&1) /\ COLOUR (-- &1)`,
  REWRITE_TAC[COLOUR]);;

let MARK_ON = prove
 (`!r K L c neg.
     0 < r /\ (!c. c IN K ==> L (IDX r c)) /\ KOK r K /\ c IN K /\
     (IDX r c = 0 ==> ~neg)
     ==> RECORD_FOR r L c T neg`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c IN RING_COLOURINGS r` ASSUME_TAC THENL
   [ASM_MESON_TAC[CONSISTENT_AT; ZERO_COLOUR]; ALL_TAC] THEN
  SUBGOAL_THEN `COLOUR (c (r - 1))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LT THEN EXISTS_TAC `r:num` THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < r ==> r - 1 < r`]; ALL_TAC] THEN
  SUBGOAL_THEN `?f. CPERM f /\ f (c (r - 1)) = &0 /\
                    (VAL r (ACT r f c) < &0 <=> neg)`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC `v = VAL r (ACT r (SH (c (r - 1))) c)` THEN
    SUBGOAL_THEN `VAL r (ACT r (\x. --(SH (c (r - 1)) x)) c) = --v`
    ASSUME_TAC THENL
     [EXPAND_TAC "v" THEN REWRITE_TAC[GSYM VAL_NEG] THEN
      MATCH_MP_TAC VAL_EXT THEN SIMP_TAC[ACT]; ALL_TAC] THEN
    SUBGOAL_THEN `v = &0 ==> ~neg` ASSUME_TAC THENL
     [DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MP_TAC(SPECL [`r:num`; `SH (c (r - 1))`; `c:num->int`] IDX_ACT) THEN
      ASM_SIMP_TAC[CPERM_SH; SH_SELF] THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ABS_NUM_ZERO];
      ALL_TAC] THEN
    ASM_CASES_TAC `v:int < &0 <=> neg` THENL
     [EXISTS_TAC `SH (c (r - 1))`;
      EXISTS_TAC `\x. --(SH (c (r - 1)) x)`] THEN
    ASM_SIMP_TAC[CPERM_SH; SH_SELF; INT_NEG_0] THEN
    MATCH_MP_TAC(TAUT `!z l. (z ==> ~n) /\ (~l /\ ~z ==> m) /\ (l ==> ~m) /\
                           (z ==> ~m) /\ ~(l <=> n) ==> (m <=> n)`) THEN
    MAP_EVERY EXISTS_TAC [`v:int = &0`; `v:int < &0`] THEN
    ASM_REWRITE_TAC[] THEN
    BOOL_CASES_TAC `neg:bool` THEN REWRITE_TAC[] THEN INT_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `f:int->int` CPERM_INVERSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `g:int->int` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `COLOUR (g (&1))` ASSUME_TAC THENL
   [ASM_MESON_TAC[CPERM; ZERO_COLOUR]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `K:(num->int)->bool`; `c:num->int`; `g(&1):int`]
    CONSISTENT_AT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(num#num)#bool->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`r:num`; `M:(num#num)#bool->bool`] MATCHING_SCAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `ST:num->num`
   (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `I0:num->num`
    (X_CHOOSE_THEN `J:num->num` (X_CHOOSE_THEN `S:num->bool`
     STRIP_ASSUME_TAC)))))) THEN
  MATCH_MP_TAC MARK_GEN THEN
  MAP_EVERY EXISTS_TAC [`K:(num->int)->bool`; `f:int->int`; `g(&1):int`;
    `M:(num#num)#bool->bool`; `w:num`; `ST:num->num`; `k:num`;
    `I0:num->num`; `J:num->num`; `S:num->bool`] THEN
  ASM_REWRITE_TAC[BASE] THEN ASM_SIMP_TAC[ZERO_COLOUR]);;

let CPERM_PAIR = prove
 (`!a b. COLOUR a /\ COLOUR b /\ ~(b = a)
         ==> ?f. CPERM f /\ f a = &0 /\ f b = &1`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`a:int`; `b:int`] SH_COLOUR) THEN
  REWRITE_TAC[COLOUR] THEN
  SUBGOAL_THEN `~(SH a b = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[SH] THEN COND_CASES_TAC THEN
    CONV_TAC INT_REDUCE_CONV; ALL_TAC] THEN
  STRIP_TAC THENL
   [EXISTS_TAC `\x. --(SH a x)`; EXISTS_TAC `SH a`] THEN
  ASM_SIMP_TAC[CPERM_SH; SH_SELF] THEN INT_ARITH_TAC);;

let MARK_OFF = prove
 (`!r K L c neg.
     0 < r /\ (!c. c IN K ==> L (IDX r c)) /\ KOK r K /\ c IN K /\
     ~(IDX r c = 0)
     ==> RECORD_FOR r L c F neg`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `c IN RING_COLOURINGS r` ASSUME_TAC THENL
   [ASM_MESON_TAC[CONSISTENT_AT; ZERO_COLOUR]; ALL_TAC] THEN
  SUBGOAL_THEN `COLOUR (c (r - 1))` ASSUME_TAC THENL
   [MATCH_MP_TAC RING_LT THEN EXISTS_TAC `r:num` THEN
    ASM_SIMP_TAC[ARITH_RULE `0 < r ==> r - 1 < r`]; ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `K:(num->int)->bool`; `c:num->int`;
                `(c:num->int) (r - 1)`] CONSISTENT_AT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:(num#num)#bool->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`r:num`; `M:(num#num)#bool->bool`] MATCHING_SCAN) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `w:num` (X_CHOOSE_THEN `ST:num->num`
   (X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `I0:num->num`
    (X_CHOOSE_THEN `J:num->num` (X_CHOOSE_THEN `S:num->bool`
     STRIP_ASSUME_TAC)))))) THEN
  UNDISCH_TAC `FITS r (c (r - 1)) c M` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN MP_TAC th) THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [FITS] THEN
  DISCH_THEN(LABEL_TAC "u" o CONJUNCT1) THEN
  SUBGOAL_THEN `0 < k` ASSUME_TAC THENL
   [REWRITE_TAC[LT_NZ] THEN DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `~(IDX r c = 0)` THEN REWRITE_TAC[IDX; ABS_NUM_ZERO] THEN
    MATCH_MP_TAC(MESON[VAL_ZERO; VAL_EXT]
     `(!i. i < n ==> u i = &0) ==> VAL n u = &0`) THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(c:num->int) i = c (r - 1)` SUBST1_TAC THENL
     [REMOVE_THEN "u" (MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "M" THEN REWRITE_TAC[MS_IN; LT];
      REWRITE_TAC[SH_SELF]]; ALL_TAC] THEN
  MP_TAC(SPECL [`DIG w`; `r:num`; `ST:num->num`; `k:num`; `I0:num->num`;
                `J:num->num`] SCAN_MATCH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(I0:num->num) (k - 1) < r` ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[MATCHOK_LT]
     `MATCHOK r k I0 J /\ h < k ==> (I0:num->num) h < r`) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(c ((I0:num->num) (k - 1)) = (c:num->int) (r - 1)) /\
                COLOUR (c (I0 (k - 1)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REMOVE_THEN "u" (MP_TAC o SPEC `(I0:num->num) (k - 1)`) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[NOT_FORALL_THM; NOT_CLAUSES] THEN
      EXPAND_TAC "M" THEN REWRITE_TAC[MS_IN] THEN
      ASM_MESON_TAC[ARITH_RULE `0 < k ==> k - 1 < k`];
      MATCH_MP_TAC RING_LT THEN EXISTS_TAC `r:num` THEN
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `?f. CPERM f /\ f (c (r - 1)) = &0 /\
                    f (c ((I0:num->num) (k - 1))) = &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`(c:num->int) (r - 1)`;
      `(c:num->int) ((I0:num->num) (k - 1))`] CPERM_PAIR) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MARK_GEN THEN
  MAP_EVERY EXISTS_TAC [`K:(num->int)->bool`; `f:int->int`;
    `(c:num->int) (r - 1)`; `M:(num#num)#bool->bool`; `w:num`;
    `ST:num->num`; `k:num`; `I0:num->num`; `J:num->num`;
    `S:num->bool`] THEN
  ASM_REWRITE_TAC[BASE]);;
