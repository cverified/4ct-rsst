(* ========================================================================= *)
(* The triangle table of the program for (4.4): the places around w (PV),    *)
(* the places that occur in the table (PLACED) and its entries (EDGED).  The *)
(* triangles of the table are there (PV_TRIS), and two places without an     *)
(* entry are different vertices that are not adjacent (PLACED_PAIR).         *)
(* ========================================================================= *)

needs "rsst_outlet.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The positions of the program: for n spokes i the spoke i, the hat n + i   *)
(* between the spokes i and i + 1, the vertices 2n + i, 3n + i, 4n + i over  *)
(* the spoke i, and the hub 5n.  If w has 12 or more neighbours then n = 12  *)
(* and only the spokes 1, ..., 10 are used.                                  *)
(* ------------------------------------------------------------------------- *)

let BEFORE = new_definition
 `BEFORE n i = if i = 0 then n - 1 else i - 1`;;

let PV = new_definition
 `PV (G:(A->bool)#(A->A->bool)#(A->A->A)) w v n p =
    if 5 * n <= p then w else
    if p < n then SPOKE G w v p else
    if p < 2 * n then FAN G w v (p - n) 1
    else FAN G w v (BEFORE n (p MOD n)) (p DIV n)`;;

let WHEEL_AT = new_definition
 `WHEEL_AT (G:(A->bool)#(A->A->bool)#(A->A->A)) w v n <=>
    TIGHT G /\ ADJ G w v /\ (!u. u IN VERT G ==> 5 <= DEG G u) /\ 5 <= n /\
    (n < 12 /\ DEG G w = n \/ n = 12 /\ 12 <= DEG G w)`;;

(* the spokes for which the program makes triangles *)

let SPAN = new_definition
 `SPAN n i <=> (if n = 12 then 2 else 0) <= i /\
               i < (if n = 12 then 11 else n)`;;

let SPAN_LT = prove
 (`!n i. 5 <= n /\ SPAN n i
         ==> i < n /\ BEFORE n i < n /\ (n = 12 ==> 2 <= i /\ i < 11)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SPAN; BEFORE] THEN
  ASM_CASES_TAC `n = 12` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* CLASS d: 0 is for an unknown degree *)

let CLASS = new_definition
 `CLASS d = if 12 <= d then 8 else d - 4`;;

let KNOWN = new_definition
 `KNOWN (G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K <=>
    !p. p <= 5 * n /\ ~(K p = 0) ==> K p = CLASS (DEG G (PV G w v n p))`;;

let SPOKE_LT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n a b.
     WHEEL_AT G w v n /\ a < n /\ b < n
     ==> (SPOKE G w v a = SPOKE G w v b <=> a = b)`,
  REWRITE_TAC[WHEEL_AT] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_SIMP_TAC[SPOKE_EQ] THEN
  SUBGOAL_THEN `a < DEG G (w:A) /\ b < DEG G w` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]);;

let SPOKE_NEXT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n a b.
     WHEEL_AT G w v n /\ a < n /\ b < n /\
     SPOKE G w v (a + 1) = SPOKE G w v b ==> a = BEFORE n b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[BEFORE] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `a + 1`; `b:num`] SPOKE_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `b < DEG G (w:A) /\ a + 1 <= DEG G w` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_LT] THEN
  ASM_CASES_TAC `a + 1 = DEG G (w:A)` THENL
   [ASM_REWRITE_TAC[MOD_REFL] THEN
    DISCH_THEN(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `a + 1 < DEG G (w:A)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT] THEN ARITH_TAC]]);;

let SPAN_SPOKE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n i.
     WHEEL_AT G w v n /\ SPAN n i
     ==> SPOKE G w v (BEFORE n i + 1) = SPOKE G w v i`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SPOKE_EQ; BEFORE] THEN
  ASM_CASES_TAC `i = 0` THENL
   [SUBGOAL_THEN `DEG G (w:A) = n /\ n - 1 + 1 = n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[MOD_REFL; MOD_0]];
    ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_ARITH_TAC]);;

(* the same spoke has the same next spoke and the same fan *)

let FAN_SAME = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v a b.
     SPOKE G w v a = SPOKE G w v b
     ==> SPOKE G w v (a + 1) = SPOKE G w v (b + 1) /\
         (!j. FAN G w v a j = FAN G w v b j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[SPOKE_SUC; FAN]);;

let PV_CASES = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n i j.
     i < n
     ==> PV G w v n (5 * n) = w /\
         PV G w v n i = SPOKE G w v i /\
         PV G w v n (n + i) = FAN G w v i 1 /\
         (2 <= j /\ j <= 4
          ==> PV G w v n (j * n + i) = FAN G w v (BEFORE n i) j)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[PV; LE_REFL] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[ARITH_RULE `i < n ==> ~(5 * n <= i)`];
    ASM_SIMP_TAC[ARITH_RULE `i < n ==> ~(5 * n <= n + i) /\ n + i < 2 * n /\
                                       ~(n + i < n) /\ (n + i) - n = i`];
    STRIP_TAC THEN
    SUBGOAL_THEN `(j * n + i) DIV n = j /\ (j * n + i) MOD n = i`
    STRIP_ASSUME_TAC THENL
     [MATCH_MP_TAC DIVMOD_UNIQ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `2 * n <= j * n /\ j * n <= 4 * n` STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
    REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    REWRITE_TAC[]]);;

let PV_HUB = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n. PV G w v n (5 * n) = w`,
  REWRITE_TAC[PV; LE_REFL]);;

let PV_SPOKE,PV_HAT = (CONJ_PAIR o prove)
 (`(!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n i.
      i < n ==> PV G w v n i = SPOKE G w v i) /\
   (!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n i.
      i < n ==> PV G w v n (n + i) = FAN G w v i 1)`,
  MESON_TAC[PV_CASES]);;

let PV_OVER = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n i j.
     i < n /\ 2 <= j /\ j <= 4
     ==> PV G w v n (j * n + i) = FAN G w v (BEFORE n i) j`,
  MESON_TAC[PV_CASES]);;

(* the triangles of the spoke i: x (corner 0), i (corner 1), z (corner 2) *)

let OVER = new_definition
 `OVER n k i j = if j = 1 then n + BEFORE n i else
                 if j = k + 1 then n + i else j * n + i`;;

let OVER_PV = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\ 1 <= j /\
     (j = 1 \/ 1 <= K i /\ K i <= 4 /\ j <= K i + 1)
     ==> PV G w v n (OVER n (K i) i j) = FAN G w v (BEFORE n i) j`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN REWRITE_TAC[OVER] THEN
  ASM_CASES_TAC `j = 1` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC PV_HAT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ALL_TAC; MATCH_MP_TAC PV_OVER THEN ASM_ARITH_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `i:num`] PV_HAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `DEG G (SPOKE G w (v:A) i) = (K:num->num) i + 4`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPEC `i:num` o GEN_REWRITE_RULE I [KNOWN]) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `i:num`] PV_SPOKE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[CLASS] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `i:num`] SPAN_SPOKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `(K:num->num) i + 1`]
    FAN_LAST) THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC; ARITH] THEN
  DISCH_THEN(SUBST1_TAC o last o CONJUNCTS) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i + 1`; `i:num`] FAN_SAME) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* the vertices over the spoke i with a place: the first hat, and all up to  *)
(* the other hat if the degree of the spoke is known and at most 8           *)

let REACH = new_definition
 `REACH k j <=> 1 <= j /\ (j = 1 \/ 1 <= k /\ k <= 4 /\ j <= k + 1)`;;

let SPAN_FACTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i
     ==> TIGHT G /\ ADJ G w v /\ i < n /\ BEFORE n i < n /\
         SPOKE G w v (BEFORE n i + 1) = SPOKE G w v i /\
         SPOKE G w v (BEFORE n i + 2) = SPOKE G w v (i + 1) /\
         (!j. FAN G w v (BEFORE n i + 1) j = FAN G w v i j) /\
         5 <= DEG G (SPOKE G w v i) /\
         (~(K i = 0) ==> K i = CLASS (DEG G (SPOKE G w v i)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`n:num`; `i:num`] SPAN_LT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `i:num`] SPAN_SPOKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i + 1`; `i:num`] FAN_SAME) THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC; ARITH] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `SPOKE G w (v:A) i IN VERT G` MP_TAC THENL
     [ASM_MESON_TAC[SPOKE_ADJ; TIGHT_ROTATION; ROTATION_ADJ];
      ASM_SIMP_TAC[]];
    FIRST_ASSUM(MP_TAC o SPEC `i:num` o GEN_REWRITE_RULE I [KNOWN]) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `i:num`] PV_SPOKE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC(TAUT `p ==> (p /\ q ==> r) ==> (q ==> r)`) THEN
    ASM_ARITH_TAC]);;

let REACH_DEG = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\ REACH (K i) j
     ==> 1 <= j /\ j + 3 <= DEG G (SPOKE G w v i) /\
         (~(j = 1) \/ 1 <= K i /\ K i <= 4
          ==> DEG G (SPOKE G w v i) = K i + 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th ->
    can (find_term ((=) `DEG:(A->bool)#(A->A->bool)#(A->A->A)->A->num`))
        (concl th)))) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [REACH]) THEN
  REWRITE_TAC[CLASS] THEN POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`DEG G (SPOKE G w (v:A) i)`,`d:num`) THEN GEN_TAC THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let REACH_FAR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\ REACH (K i) j
     ==> ~(FAN G w v (BEFORE n i) j = w) /\
         ~ADJ G w (FAN G w v (BEFORE n i) j) /\
         ADJ G (SPOKE G w v i) (FAN G w v (BEFORE n i) j) /\
         PV G w v n (OVER n (K i) i j) = FAN G w v (BEFORE n i) j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
    REACH_DEG) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `j:num`] FAN_FAR) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `j:num`] FAN_SPOKE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC OVER_PV THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REACH]);;

let REACH_INJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j k.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\
     j < DEG G (SPOKE G w v i) /\ k < DEG G (SPOKE G w v i) /\
     FAN G w v (BEFORE n i) j = FAN G w v (BEFORE n i) k ==> j = k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`] FAN_INJ) THEN
  ASM_REWRITE_TAC[]);;

(* the other hat *)

let LAST_HAT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i
     ==> FAN G w v (BEFORE n i) (DEG G (SPOKE G w v i) - 3) = FAN G w v i 1 /\
         (!j. REACH (K i) j /\ j + 3 = DEG G (SPOKE G w v i)
              ==> OVER n (K i) i j = n + i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`;
      `DEG G (SPOKE G w (v:A) i) - 3`] FAN_LAST) THEN
    ASM_SIMP_TAC[ARITH_RULE `5 <= d ==> d - 3 + 3 = d`];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
      REACH_DEG) THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `j = 1` THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[OVER] THEN
    COND_CASES_TAC THEN ASM_ARITH_TAC]);;

let NEXT_SPOKES = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j.
     TIGHT G /\ ADJ G w v /\ SPOKE G w v (i + 1) = SPOKE G w v (j + 1)
     ==> SPOKE G w v i = SPOKE G w v j`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(ISPECL [wG; `w:A`] NEXT_INJ) THEN
  ASM_SIMP_TAC[TIGHT_ROTATION; SPOKE_ADJ; GSYM SPOKE_SUC]);;

(* the hat between c and c + 1 has only the place n + c *)

let REACH_THE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j k x.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\
     j + 3 <= DEG G (SPOKE G w v i) /\ k + 3 <= DEG G (SPOKE G w v i) /\
     FAN G w v (BEFORE n i) j = x /\ FAN G w v (BEFORE n i) k = x ==> j = k`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    REACH_INJ) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC(ARITH_RULE
   `j + 3 <= d ==> j < d`) THEN ASM_REWRITE_TAC[]);;

(* the three cases of HAT_PLACE: c is before i, c is i, or neither *)

let HAT_BEFORE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j x.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\ REACH (K i) j /\
     FAN G w v (BEFORE n i) j = x /\ FAN G w v (BEFORE n i) 1 = x
     ==> OVER n (K i) i j = n + BEFORE n i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `j = 1` (fun th -> REWRITE_TAC[th; OVER]) THEN
  MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    REACH_THE) THEN
  EXISTS_TAC `x:A` THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_MESON_TAC[REACH_DEG];
    MATCH_MP_TAC(ARITH_RULE `5 <= d ==> 1 + 3 <= d`) THEN
    ASM_MESON_TAC[SPAN_FACTS]]);;

let HAT_AFTER = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j x.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\ REACH (K i) j /\
     FAN G w v (BEFORE n i) j = x /\ FAN G w v i 1 = x
     ==> OVER n (K i) i j = n + i`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    LAST_HAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MATCH_MP_TAC) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `5 <= DEG G (SPOKE G w (v:A) i)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SPAN_FACTS]; ALL_TAC] THEN
  SUBGOAL_THEN `j = DEG G (SPOKE G w (v:A) i) - 3` MP_TAC THENL
   [MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
      REACH_THE) THEN
    EXISTS_TAC `x:A` THEN REPEAT CONJ_TAC THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[REACH_DEG];
      POP_ASSUM MP_TAC THEN ARITH_TAC;
      ASM_MESON_TAC[]];
    POP_ASSUM MP_TAC THEN ARITH_TAC]);;

(* the hat is not beside the spoke c + 1 a second time *)

let HAT_ONCE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v c.
     TIGHT G /\ ADJ G w v /\ 5 <= DEG G (SPOKE G w v (c + 1))
     ==> ~(FAN G w v c 1 = FAN G w v (c + 1) 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `c:num`;
    `DEG G (SPOKE G w (v:A) (c + 1)) - 3`] FAN_LAST) THEN
  ASM_SIMP_TAC[ARITH_RULE `5 <= d ==> d - 3 + 3 = d`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `c:num`;
    `DEG G (SPOKE G w (v:A) (c + 1)) - 3`; `1`] FAN_INJ) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `5 <= DEG G (SPOKE G w (v:A) (c + 1))` THEN ARITH_TAC);;

let HAT_PLACE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j c x.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\ REACH (K i) j /\
     c < n /\ 5 <= DEG G (SPOKE G w v (c + 1)) /\
     FAN G w v (BEFORE n i) j = x /\ FAN G w v c 1 = x
     ==> OVER n (K i) i j = n + c`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `c = BEFORE n i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC HAT_BEFORE THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`; `x:A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `c:num = i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN MATCH_MP_TAC HAT_AFTER THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`; `x:A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
    REACH_FAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `j:num`; `c:num`; `1`]
    FAR_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(c = BEFORE n i)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`] SPOKE_NEXT) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_MESON_TAC[];
      ASM_MESON_TAC[]]; ALL_TAC] THEN
  STRIP_TAC THENL
   [SUBGOAL_THEN `c:num = i` (fun th -> ASM_MESON_TAC[th]) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `c:num`; `i:num`] SPOKE_LT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC NEXT_SPOKES THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `c:num`] HAT_ONCE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]]]);;

(* the places that occur in the table, and the pairs that have an entry (in  *)
(* one of the two directions): the vertices are, or could be, adjacent       *)

let PLACED = new_definition
 `PLACED n K p <=>
    p = 5 * n \/
    (?i. SPAN n i /\ (p = i \/ p = BEFORE n i)) \/
    (?i j. SPAN n i /\ REACH (K i) j /\ p = OVER n (K i) i j)`;;

let EDGED = new_definition
 `EDGED n K p q <=>
    ?i. SPAN n i /\
        (p = 5 * n /\ (q = i \/ q = BEFORE n i) \/
         p = BEFORE n i /\ (q = i \/ q = n + BEFORE n i) \/
         (?j. REACH (K i) j /\ p = i /\ q = OVER n (K i) i j) \/
         (?j. REACH (K i) j /\ REACH (K i) (j + 1) /\
              p = OVER n (K i) i j /\ q = OVER n (K i) i (j + 1)) \/
         K i = 0 /\ p = n + BEFORE n i /\ q = n + i)`;;

(* a spoke that occurs *)

let RIMMED = new_definition
 `RIMMED n a <=> ?i. SPAN n i /\ (a = i \/ a = BEFORE n i)`;;

let RIMMED_12 = prove
 (`!a. RIMMED 12 a ==> 1 <= a /\ a <= 10`,
  REWRITE_TAC[RIMMED; SPAN; BEFORE; ARITH] THEN REPEAT STRIP_TAC THEN
  ASM_ARITH_TAC);;

let RIMMED_LT = prove
 (`!n a. 5 <= n /\ RIMMED n a ==> a < n`,
  REWRITE_TAC[RIMMED] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[SPAN_LT]);;

(* two spokes that occur, the second next to the first: then it is in SPAN *)

let RIMMED_SPAN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n a b.
     WHEEL_AT G w v n /\ RIMMED n a /\ RIMMED n b /\
     SPOKE G w v b = SPOKE G w v (a + 1)
     ==> SPAN n b /\ a = BEFORE n b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN DISCH_TAC THEN
  SUBGOAL_THEN `a < n /\ b < n` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[RIMMED_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `n = 12` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(SPEC `a:num` RIMMED_12) THEN MP_TAC(SPEC `b:num` RIMMED_12) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `12`; `b:num`; `a + 1`] SPOKE_LT) THEN
    ASM_REWRITE_TAC[] THEN
    (ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[SPAN; BEFORE; ARITH] THEN ASM_ARITH_TAC;
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[SPAN; LE_0];
      MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`] SPOKE_NEXT) THEN
      ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Two places without an entry are different vertices that are not adjacent. *)
(* ------------------------------------------------------------------------- *)

let PLACED_KINDS = prove
 (`!n K p. PLACED n K p <=>
     p = 5 * n \/ RIMMED n p \/
     (?i j. SPAN n i /\ REACH (K i) j /\ p = OVER n (K i) i j)`,
  REWRITE_TAC[PLACED; RIMMED]);;

(* hub and spoke *)

let EDGED_HUB = prove
 (`!n K a. RIMMED n a ==> EDGED n K (5 * n) a`,
  REWRITE_TAC[RIMMED; EDGED] THEN MESON_TAC[]);;

(* two spokes *)

let EDGED_RIM = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K a b.
     WHEEL_AT G w v n /\ RIMMED n a /\ RIMMED n b /\
     (SPOKE G w v a = SPOKE G w v b \/
      ADJ G (SPOKE G w v a) (SPOKE G w v b))
     ==> a = b \/ EDGED n K a b \/ EDGED n K b a`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `a:num`; `b:num`] SPOKE_LT) THEN
    ASM_MESON_TAC[RIMMED_LT; WHEEL_AT];
    DISJ2_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `a:num`; `b:num`] SPOKE_ADJ_SPOKE) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[WHEEL_AT]; STRIP_TAC] THENL
     [DISJ1_TAC THEN
      MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `a:num`; `b:num`]
        RIMMED_SPAN);
      DISJ2_TAC THEN
      MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `b:num`; `a:num`]
        RIMMED_SPAN)] THEN
    ASM_REWRITE_TAC[EDGED] THEN MESON_TAC[]]);;

(* a spoke and a vertex over a spoke *)

let EDGED_OUT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K a i j.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ RIMMED n a /\
     SPAN n i /\ REACH (K i) j /\
     ADJ G (SPOKE G w v a) (FAN G w v (BEFORE n i) j)
     ==> EDGED n K a (OVER n (K i) i j)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
    REACH_FAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ASM_CASES_TAC `a:num = i` THENL
   [REWRITE_TAC[EDGED] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `a < n` ASSUME_TAC THENL
   [ASM_MESON_TAC[RIMMED_LT; WHEEL_AT]; ALL_TAC] THEN
  SUBGOAL_THEN `RIMMED n i /\ RIMMED n (BEFORE n i)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RIMMED] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) a`; `SPOKE G w (v:A) i`;
    `FAN G w (v:A) (BEFORE n i) j`] FAR_TWO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[SPOKE_ADJ]; ASM_MESON_TAC[SPOKE_ADJ];
      ASM_MESON_TAC[SPOKE_LT]]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SPOKE_SUC] THEN STRIP_TAC THENL
   [(* a is before i: the first hat *)
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `a:num`; `i:num`]
      RIMMED_SPAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `OVER n (K i) i j = n + BEFORE n i` SUBST1_TAC THENL
     [MATCH_MP_TAC HAT_BEFORE THEN
      MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`;
        `FAN G w (v:A) (BEFORE n i) j`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY REFL_TAC THEN REWRITE_TAC[HAT] THEN ASM_MESON_TAC[];
      REWRITE_TAC[EDGED] THEN ASM_MESON_TAC[]];
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `i:num`; `a:num`]
      RIMMED_SPAN) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `OVER n (K i) i j = n + i` SUBST1_TAC THENL
     [MATCH_MP_TAC HAT_AFTER THEN
      MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`;
        `FAN G w (v:A) (BEFORE n i) j`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      TRY REFL_TAC THEN REWRITE_TAC[HAT] THEN ASM_MESON_TAC[];
      REWRITE_TAC[EDGED] THEN EXISTS_TAC `a:num` THEN
      ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN DISJ1_TAC THEN
      EXISTS_TAC `1` THEN REWRITE_TAC[REACH; LE_REFL; OVER] THEN
      ASM_MESON_TAC[]]]);;

(* the two hats at a spoke of degree 5 *)

let HAT_PAIR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K m.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n m /\
     DEG G (SPOKE G w v m) <= 5
     ==> EDGED n K (n + BEFORE n m) (n + m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `m:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  REWRITE_TAC[EDGED] THEN EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(K:num->num) m = 0` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(K:num->num) m = 1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `DEG G (SPOKE G w (v:A) m) = 5` SUBST1_TAC THENL
     [ASM_REWRITE_TAC[GSYM LE_ANTISYM]; REWRITE_TAC[CLASS; ARITH]];
    ALL_TAC] THEN
  DISJ2_TAC THEN DISJ2_TAC THEN DISJ2_TAC THEN EXISTS_TAC `1` THEN
  ASM_REWRITE_TAC[REACH; OVER; ARITH]);;

let REACH_PAIR = prove
 (`!e j d q l p.
     5 <= d /\ REACH e j /\ ~REACH e l /\ 1 <= l /\ l + 3 <= d /\
     (~(j = 1) \/ 1 <= e /\ e <= 4 ==> d = e + 4) /\
     (p /\ l = 1 \/ q /\ l + 3 = d) /\ (l = j + 1 \/ j = l + 1)
     ==> q /\ j = 1 /\ d <= 5`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REACH] THEN
  ASM_CASES_TAC `l = 1` THEN ASM_REWRITE_TAC[LE_REFL] THEN
  ASM_CASES_TAC `1 <= e /\ e <= 4` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(CONJUNCTS_THEN MP_TAC) THEN ASM_ARITH_TAC;
    FIRST_ASSUM(MP_TAC o check (is_neg o concl)) THEN
    SUBGOAL_THEN `!m. ~(1 <= e /\ e <= 4)
                      ==> ~(1 <= e /\ e <= 4 /\ m)` MP_TAC THENL
     [CONV_TAC TAUT; ALL_TAC] THEN
    DISCH_THEN(fun th -> DISCH_THEN(fun h -> ASSUME_TAC h) THEN
      ASM_SIMP_TAC[TAUT `~(a /\ b) ==> (a /\ b /\ c <=> F)`]) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* a vertex over the spoke i that is adjacent to one of the hats there *)

let EDGED_HAT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j c.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\ REACH (K i) j /\
     (c = BEFORE n i \/ c = i) /\
     ADJ G (FAN G w v (BEFORE n i) j) (FAN G w v c 1)
     ==> EDGED n K (OVER n (K i) i j) (n + c) \/
         EDGED n K (n + c) (OVER n (K i) i j)`,
  REPEAT GEN_TAC THEN
  REPEAT(DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
    REACH_DEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    LAST_HAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `d = DEG G (SPOKE G w (v:A) i)` THEN
  SUBGOAL_THEN
   `?l. FAN G w (v:A) (BEFORE n i) l = FAN G w v c 1 /\ l + 3 <= d /\
        1 <= l /\ (c = BEFORE n i /\ l = 1 \/ c = i /\ l + 3 = d)`
  (X_CHOOSE_THEN `l:num` (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (fun th ->
      concl th = `c = BEFORE n i \/ c = i`)) THENL
     [EXISTS_TAC `1`; EXISTS_TAC `d - 3`] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `5 <= d` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `l = j + 1 \/ j = l + 1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `j:num`; `l:num`]
      FAN_ADJ) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      UNDISCH_TAC `ADJ G (FAN G w (v:A) (BEFORE n i) j) (FAN G w v c 1)` THEN
      FIRST_ASSUM(SUBST1_TAC o check (fun th ->
        concl th = `FAN G w (v:A) (BEFORE n i) l = FAN G w v c 1`)) THEN
      REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT
     `(p ==> r) /\ (q ==> s) ==> p \/ q ==> r \/ s`) THEN
    CONJ_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
      REACH_INJ) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `j + 3 <= d` THEN UNDISCH_TAC `l + 3 <= d` THEN
    ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `REACH (K(i:num)) l` THENL
   [SUBGOAL_THEN `OVER n (K(i:num)) i l = n + c` (SUBST1_TAC o SYM) THENL
     [FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (fun th ->
        can (find_term ((=) `l + 3 = d`)) (concl th))) THENL
       [ASM_REWRITE_TAC[OVER]; ASM_SIMP_TAC[]];
      REWRITE_TAC[EDGED] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* the degree is not known: j = 1, l = 2, d = 5 *)
  SUBGOAL_THEN `c:num = i /\ j = 1 /\ d <= 5` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `(K:num->num) i` REACH_PAIR) THEN
    MAP_EVERY EXISTS_TAC [`l:num`; `c = BEFORE n i`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ1_TAC THEN ASM_REWRITE_TAC[OVER] THEN MATCH_MP_TAC HAT_PAIR THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`] THEN ASM_REWRITE_TAC[]]);;

(* the same place *)

let FAR_SAME = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j k l x.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\
     SPAN n i /\ REACH (K i) j /\ SPAN n k /\ REACH (K k) l /\
     FAN G w v (BEFORE n i) j = x /\ FAN G w v (BEFORE n k) l = x
     ==> OVER n (K i) i j = OVER n (K k) k l`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k:num = i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
      REACH_THE) THEN
    EXISTS_TAC `x:A` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[REACH_DEG];
    ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `k:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
    REACH_FAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `j:num`; `BEFORE n k`;
    `l:num`] FAR_EQ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[SPOKE_LT]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  STRIP_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `n + i:num`;
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `n + k:num`] THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV; ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC HAT_PLACE THEN
  MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`; `x:A`] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_MESON_TAC[]);;

(* two vertices over spokes *)

let HAT_EDGED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j k l.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\
     SPAN n i /\ REACH (K i) j /\ SPAN n k /\ REACH (K k) l /\
     ~(k = i) /\
     ADJ G (SPOKE G w v i) (FAN G w v (BEFORE n k) l) /\
     ADJ G (FAN G w v (BEFORE n i) j) (FAN G w v (BEFORE n k) l)
     ==> EDGED n K (OVER n (K i) i j) (OVER n (K k) k l) \/
         EDGED n K (OVER n (K k) k l) (OVER n (K i) i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `k:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `k:num`; `l:num`]
    REACH_FAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) i`; `SPOKE G w (v:A) k`;
    `FAN G w (v:A) (BEFORE n k) l`] FAR_TWO) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_MESON_TAC[SPOKE_ADJ]; ASM_MESON_TAC[SPOKE_ADJ];
      ASM_MESON_TAC[SPOKE_LT]]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SPOKE_SUC] THEN
  SUBGOAL_THEN
   `!c. (c = BEFORE n i \/ c = i) /\ c < n /\
        5 <= DEG G (SPOKE G w (v:A) (c + 1)) /\
        FAN G w v (BEFORE n k) l = FAN G w v c 1
        ==> EDGED n K (OVER n (K i) i j) (OVER n (K k) k l) \/
            EDGED n K (OVER n (K k) k l) (OVER n (K i) i j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `OVER n (K(k:num)) k l = n + c` SUBST1_TAC THENL
     [MATCH_MP_TAC HAT_PLACE THEN
      MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`; `FAN G w (v:A) c 1`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN REFL_TAC;
      MATCH_MP_TAC EDGED_HAT THEN
      MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th ->
        concl th = `FAN G w (v:A) (BEFORE n k) l = FAN G w v c 1`)) THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  STRIP_TAC THENL
   [(* k is after i *)
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `i:num`) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[]; ASM_MESON_TAC[]; REWRITE_TAC[HAT] THEN ASM_MESON_TAC[]];
    SUBGOAL_THEN `k = BEFORE n i` ASSUME_TAC THENL
     [MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`] SPOKE_NEXT) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o SPEC `BEFORE n i`) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REWRITE_TAC[]; ASM_MESON_TAC[];
      REWRITE_TAC[HAT] THEN ASM_MESON_TAC[]]]);;

(* with a spoke of degree 5 between the two *)

let MIDDLE_EDGED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j k l.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\
     SPAN n i /\ REACH (K i) j /\ SPAN n k /\ REACH (K k) l /\
     SPOKE G w v (BEFORE n i + 1) = SPOKE G w v (BEFORE n k + 3) /\
     DEG G (SPOKE G w v (BEFORE n k + 2)) <= 5 /\
     FAN G w v (BEFORE n k) l = FAN G w v (BEFORE n k + 1) 1 /\
     FAN G w v (BEFORE n i) j = FAN G w v (BEFORE n k + 1) 2
     ==> EDGED n K (OVER n (K k) k l) (OVER n (K i) i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `k:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `RIMMED n (BEFORE n i) /\ RIMMED n k` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[RIMMED] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `SPOKE G w (v:A) (BEFORE n i) = SPOKE G w v (k + 1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NEXT_SPOKES THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    UNDISCH_TAC
     `SPOKE G w (v:A) (BEFORE n i + 1) = SPOKE G w v (BEFORE n k + 3)` THEN
    REWRITE_TAC[ARITH_RULE `b + 3 = (b + 2) + 1`] THEN
    DISCH_THEN SUBST1_TAC THEN ONCE_REWRITE_TAC[SPOKE_SUC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `k:num`; `BEFORE n i`]
    RIMMED_SPAN) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `m = BEFORE n i` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `m:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `DEG G (SPOKE G w (v:A) m) = 5` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LE_ANTISYM] THEN
    CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
    UNDISCH_TAC `DEG G (SPOKE G w (v:A) (BEFORE n k + 2)) <= 5` THEN
    UNDISCH_TAC `SPOKE G w (v:A) m = SPOKE G w v (k + 1)` THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FAN G w (v:A) m 1 = FAN G w v k 2` MP_TAC THENL
   [MP_TAC(ISPECL [wG; `w:A`; `v:A`; `k:num`; `2`] FAN_LAST) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      UNDISCH_TAC `SPOKE G w (v:A) m = SPOKE G w v (k + 1)` THEN
      DISCH_THEN(SUBST1_TAC o SYM) THEN
      CONV_TAC(RAND_CONV NUM_ADD_CONV) THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(MP_TAC o last o CONJUNCTS)] THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `m:num`; `k + 1`] FAN_SAME) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2 th]) THEN
    DISCH_THEN(ACCEPT_TAC o SYM);
    DISCH_TAC] THEN
  SUBGOAL_THEN `OVER n (K(k:num)) k l = n + BEFORE n m` SUBST1_TAC THENL
   [MATCH_MP_TAC HAT_PLACE THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`; `FAN G w (v:A) k 1`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [UNDISCH_TAC `SPOKE G w (v:A) (BEFORE n m + 1) = SPOKE G w v m` THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `FAN G w (v:A) (BEFORE n k) l =
                   FAN G w v (BEFORE n k + 1) 1` THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC;
      FIRST_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        concl th = `k = BEFORE n m`)) THEN REFL_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `OVER n (K(i:num)) i j = n + m` SUBST1_TAC THENL
   [MATCH_MP_TAC HAT_PLACE THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`; `FAN G w (v:A) k 2`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [UNDISCH_TAC `SPOKE G w (v:A) (m + 1) = SPOKE G w v i` THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      UNDISCH_TAC `BEFORE n i = m` THEN DISCH_THEN SUBST1_TAC THEN
      UNDISCH_TAC `FAN G w (v:A) m j = FAN G w v (BEFORE n k + 1) 2` THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC];
    MATCH_MP_TAC HAT_PAIR THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC EQ_IMP_LE THEN FIRST_ASSUM ACCEPT_TAC]);;

let EDGED_FAR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j k l.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\
     SPAN n i /\ REACH (K i) j /\ SPAN n k /\ REACH (K k) l /\
     (FAN G w v (BEFORE n i) j = FAN G w v (BEFORE n k) l \/
      ADJ G (FAN G w v (BEFORE n i) j) (FAN G w v (BEFORE n k) l))
     ==> OVER n (K i) i j = OVER n (K k) k l \/
         EDGED n K (OVER n (K i) i j) (OVER n (K k) k l) \/
         EDGED n K (OVER n (K k) k l) (OVER n (K i) i j)`,
  REPEAT GEN_TAC THEN STRIP_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC FAR_SAME THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`;
      `FAN G w (v:A) (BEFORE n k) l`] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISJ2_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `k:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ADJ G (FAN G w v (BEFORE n k) l)
                      (FAN G w (v:A) (BEFORE n i) j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[TIGHT_ROTATION; ROTATION_ADJ]; ALL_TAC] THEN
  ASM_CASES_TAC `k:num = i` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
      REACH_DEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `l:num`]
      REACH_DEG) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `l = j + 1 \/ j = l + 1` STRIP_ASSUME_TAC THENL
     [MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `j:num`; `l:num`]
        FAN_ADJ) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC(TAUT
       `(p ==> r) /\ (q ==> s) ==> p \/ q ==> r \/ s`) THEN
      CONJ_TAC THEN DISCH_TAC THEN
      MATCH_MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
        REACH_INJ) THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      UNDISCH_TAC `j + 3 <= DEG G (SPOKE G w (v:A) i)` THEN
      UNDISCH_TAC `l + 3 <= DEG G (SPOKE G w (v:A) i)` THEN ARITH_TAC;
      REWRITE_TAC[EDGED] THEN ASM_MESON_TAC[];
      REWRITE_TAC[EDGED] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  ASM_CASES_TAC `ADJ G (SPOKE G w v i) (FAN G w (v:A) (BEFORE n k) l)` THENL
   [MATCH_MP_TAC HAT_EDGED THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `ADJ G (SPOKE G w v k) (FAN G w (v:A) (BEFORE n i) j)` THENL
   [ONCE_REWRITE_TAC[DISJ_SYM] THEN MATCH_MP_TAC HAT_EDGED THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`] THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
    REACH_FAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `k:num`; `l:num`]
    REACH_FAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `j:num`; `BEFORE n k`;
    `l:num`] FAR_ADJ) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SPOKE_LT];
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [DISJ2_TAC; DISJ1_TAC] THEN
    MATCH_MP_TAC MIDDLE_EDGED THEN
    MAP_EVERY EXISTS_TAC [wG; `w:A`; `v:A`] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

(* all pairs of places *)

let PV_RIM = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n a.
     WHEEL_AT G w v n /\ RIMMED n a
     ==> PV G w v n a = SPOKE G w v a /\ ADJ G w (PV G w v n a) /\
         ~(PV G w v n a = w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `a < n` ASSUME_TAC THENL
   [ASM_MESON_TAC[RIMMED_LT; WHEEL_AT]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `a:num`] PV_SPOKE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  ASM_MESON_TAC[SPOKE_ADJ; WHEEL_AT; TIGHT_ROTATION; ROTATION_ADJ]);;

let PV_FAR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i j.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i /\ REACH (K i) j
     ==> PV G w v n (OVER n (K i) i j) = FAN G w v (BEFORE n i) j /\
         ~ADJ G w (PV G w v n (OVER n (K i) i j)) /\
         ~(PV G w v n (OVER n (K i) i j) = w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP REACH_FAR) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NEAR_PAIR = new_definition
 `NEAR_PAIR (G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K p q <=>
    p = q \/ EDGED n K p q \/ EDGED n K q p \/
    ~(PV G w v n p = PV G w v n q) /\
    ~ADJ G (PV G w v n p) (PV G w v n q) /\
    ~ADJ G (PV G w v n q) (PV G w v n p)`;;

let NEAR_PAIR_SYM = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K p q.
     NEAR_PAIR G w v n K p q <=> NEAR_PAIR G w v n K q p`,
  REWRITE_TAC[NEAR_PAIR] THEN MESON_TAC[]);;

let PAIR_KINDS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K.
     WHEEL_AT G w v n /\ KNOWN G w v n K
     ==> (!a. RIMMED n a ==> NEAR_PAIR G w v n K (5 * n) a) /\
         (!i j. SPAN n i /\ REACH (K i) j
                ==> NEAR_PAIR G w v n K (5 * n) (OVER n (K i) i j)) /\
         (!a b. RIMMED n a /\ RIMMED n b ==> NEAR_PAIR G w v n K a b) /\
         (!a i j. RIMMED n a /\ SPAN n i /\ REACH (K i) j
                  ==> NEAR_PAIR G w v n K a (OVER n (K i) i j)) /\
         (!i j k l. SPAN n i /\ REACH (K i) j /\ SPAN n k /\ REACH (K k) l
                    ==> NEAR_PAIR G w v n K (OVER n (K i) i j)
                                            (OVER n (K k) k l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x y:A. ADJ G x y <=> ADJ G y x` ASSUME_TAC THENL
   [ASM_MESON_TAC[WHEEL_AT; TIGHT_ROTATION; ROTATION_ADJ]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NEAR_PAIR] THENL
   [ASM_MESON_TAC[EDGED_HUB];
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
      PV_FAR) THEN ASM_REWRITE_TAC[PV_HUB] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `a:num`; `b:num`]
      EDGED_RIM) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[PV_RIM];
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `a:num`; `i:num`;
      `j:num`] EDGED_OUT) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
      PV_FAR) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `a:num`] PV_RIM) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`;
      `k:num`; `l:num`] EDGED_FAR) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
      PV_FAR) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `k:num`; `l:num`]
      PV_FAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) THEN
    ASM_MESON_TAC[]]);;

let PLACED_PAIR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K p q.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ PLACED n K p /\ PLACED n K q
     ==> NEAR_PAIR G w v n K p q`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PLACED_KINDS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    MP_TAC)) THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`] PAIR_KINDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST
   [REWRITE_TAC[NEAR_PAIR] THEN NO_TAC;
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC);
    ONCE_REWRITE_TAC[NEAR_PAIR_SYM] THEN
    FIRST_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
      NO_TAC)]);;

(* the triangles of the table *)

let PV_TRIS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n K i.
     WHEEL_AT G w v n /\ KNOWN G w v n K /\ SPAN n i
     ==> TRI G (PV G w v n (5 * n)) (PV G w v n i)
               (PV G w v n (BEFORE n i)) /\
         TRI G (PV G w v n (BEFORE n i)) (PV G w v n i)
               (PV G w v n (n + BEFORE n i)) /\
         (!j. REACH (K i) j /\ REACH (K i) (j + 1)
              ==> TRI G (PV G w v n (OVER n (K i) i j)) (PV G w v n i)
                        (PV G w v n (OVER n (K i) i (j + 1))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`]
    SPAN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!x y z:A. TRI G x y z ==> TRI G z x y` ASSUME_TAC THENL
   [REWRITE_TAC[TRI] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PV_HUB; PV_SPOKE; PV_HAT] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SPOKE_TRI];
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `0`] FAN_TRI) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`] FAN_ENDS) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`; `j:num`]
      PV_FAR) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `K:num->num`; `i:num`;
      `j + 1`] PV_FAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) THEN
    DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (K ALL_TAC)) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `BEFORE n i`; `j:num`] FAN_TRI) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

type_invention_error := false;;
