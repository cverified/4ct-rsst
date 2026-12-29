(* ========================================================================= *)
(* The program for (4.4): turning and reflecting a wheel, the charge as a    *)
(* sum over the spokes, and charges.                                         *)
(* ========================================================================= *)

needs "rsst_bound.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Turning and reflecting a wheel.                                           *)
(* ------------------------------------------------------------------------- *)

let SETTLED = new_definition
 `SETTLED (G:(A->bool)#(A->A->bool)#(A->A->A)) w <=>
    NEARBY G w \/ CHARGE G w <= &0`;;

let NEARBY_MIRROR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w.
     TIGHT G /\ NEARBY (MIRROR G) w ==> NEARBY G w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NEARBY] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`C:num#(num#num)list#(num list)list`; `f:num->A`] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[MIRROR_PARTS]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [APPEARS]) THEN
  SUBGOAL_THEN `!u v w:A. TRI (MIRROR G) u v w <=> TRI G w v u`
   (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[TIGHT; TRIANGULAR_MIRROR]; ALL_TAC] THEN
  REWRITE_TAC[MIRROR_PARTS; DEG] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[APPEARS; DEG]);;

let SETTLED_MIRROR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w.
     TIGHT G /\ SETTLED (MIRROR G) w ==> SETTLED G w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SETTLED] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[NEARBY_MIRROR];
    FIRST_X_ASSUM(MP_TAC o check (is_binary "int_le" o concl)) THEN
    ASM_SIMP_TAC[MIRROR_CHARGE]]);;

let SPOKE_SPOKE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v x i.
     SPOKE G w (SPOKE G w v x) i = SPOKE G w v (x + i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SPOKE] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN REWRITE_TAC[FPOW_ADD]);;

let FAN_TURN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v x i j.
     FAN G w (SPOKE G w v x) i j = FAN G w v (x + i) j`,
  REWRITE_TAC[FAN; SPOKE_SPOKE; ADD_ASSOC]);;

let FAN_MOD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i i' j.
     TIGHT G /\ ADJ G w v /\ i MOD DEG G w = i' MOD DEG G w
     ==> FAN G w v i j = FAN G w v i' j`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAN] THEN
  SUBGOAL_THEN `SPOKE G w (v:A) i = SPOKE G w v i' /\
                SPOKE G w v (i + 1) = SPOKE G w v (i' + 1)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[SPOKE_SUC] THEN
  SUBGOAL_THEN `SPOKE G w (v:A) i = SPOKE G w v i'`
   (fun th -> REWRITE_TAC[th]) THEN
  ASM_SIMP_TAC[SPOKE_EQ]);;

let SPOKE_FLIP = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v y p.
     TIGHT G /\ ADJ G w v /\ p <= y
     ==> SPOKE (MIRROR G) w (SPOKE G w v y) p = SPOKE G w v (y - p)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[SPOKE; FPOW; SUB_0]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `SUC p <= y` THEN ARITH_TAC;
    DISCH_TAC] THEN
  ASM_REWRITE_TAC[ADD1; SPOKE_SUC; MIRROR_PARTS] THEN
  MATCH_MP_TAC PREV_EQ THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[TIGHT_ROTATION]; ASM_SIMP_TAC[SPOKE_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SPOKE_SUC] THEN AP_TERM_TAC THEN ASM_ARITH_TAC);;

let FAN_FLIP = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v y p.
     TIGHT G /\ ADJ G w v /\ p + 1 <= y
     ==> FAN (MIRROR G) w (SPOKE G w v y) p 1 = FAN G w v (y - (p + 1)) 1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FAN; num_CONV `1`; FPOW] THEN
  REWRITE_TAC[GSYM ONE; GSYM(num_CONV `1`)] THEN
  ASM_SIMP_TAC[SPOKE_FLIP; ARITH_RULE `p + 1 <= y ==> p <= y`] THEN
  SUBGOAL_THEN `y - p = (y - (p + 1)) + 1` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ABBREV_TAC `k = y - (p + 1)`] THEN
  REWRITE_TAC[MIRROR_PARTS] THEN MATCH_MP_TAC PREV_EQ THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `k:num`] SPOKE_EDGE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (k + 1)`; `SPOKE G w (v:A) k`]
    NEXT_TRI) THEN
  ASM_REWRITE_TAC[TRI] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[TIGHT_ROTATION; ROTATION_ADJ]);;

(* the place that i goes to: x steps, and reflected if y is not 0            *)

let MOVED = new_definition
 `MOVED n x y i =
    (i DIV n) * n +
    (if y = 0 then (x + i MOD n) MOD n
     else (x + 2 * n - i MOD n - i DIV n) MOD n)`;;

let MOVED_LT = prove
 (`!n x y i. 5 <= n /\ i < 2 * n ==> MOVED n x y i < 2 * n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MOVED] THEN
  SUBGOAL_THEN `i DIV n <= 1` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `a <= 1 <=> a < 2`] THEN
    ASM_SIMP_TAC[RDIV_LT_EQ; ARITH_RULE `5 <= n ==> ~(n = 0)`] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z MOD n < n` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i DIV n * n <= 1 * n` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `x + i MOD n`);
    FIRST_X_ASSUM(MP_TAC o SPEC `x + 2 * n - i MOD n - i DIV n`)] THEN
  ARITH_TAC);;

let WHEEL_TURN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n x.
     WHEEL_AT G w v n ==> WHEEL_AT G w (SPOKE G w v x) n`,
  REWRITE_TAC[WHEEL_AT] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SPOKE_ADJ]);;

let WHEEL_MIRROR = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n.
     WHEEL_AT G w v n ==> WHEEL_AT (MIRROR G) w v n`,
  REWRITE_TAC[WHEEL_AT; DEG; MIRROR_PARTS] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[TIGHT_MIRROR]);;

(* a place below 2 n is a spoke or a hat *)

let MOVED_PV = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n x y.
     WHEEL_AT G w v n /\ n < 12
     ==> ?H v'. WHEEL_AT H w v' n /\ (SETTLED H w ==> SETTLED G w) /\
                !i. i < 2 * n ==> DEG H (PV H w v' n i) =
                                  DEG G (PV G w v n (MOVED n x y i))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `TIGHT G /\ ADJ G (w:A) v /\ 5 <= n /\ DEG G w = n`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN
    ASM_SIMP_TAC[ARITH_RULE `n < 12 ==> ~(n = 12)`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < 2 * n ==> i < n /\ i DIV n = 0 /\ i MOD n = i \/
        ?j. j < n /\ i = n + j /\ i DIV n = 1 /\ i MOD n = j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `i < n:num` THENL
     [ASM_SIMP_TAC[DIV_LT; MOD_LT]; ALL_TAC] THEN
    DISJ2_TAC THEN EXISTS_TAC `i - n:num` THEN
    SUBGOAL_THEN `i = 1 * n + (i - n) /\ i - n < n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ; MATCH_MP_TAC MOD_UNIQ] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z MOD n < n` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `y = 0` THENL
   [MAP_EVERY EXISTS_TAC [wG; `SPOKE G (w:A) v x`] THEN
    ASM_SIMP_TAC[WHEEL_TURN] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[MOVED] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < 2 * n`)) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      ASM_SIMP_TAC[PV_SPOKE; SPOKE_SPOKE] THEN AP_TERM_TAC THEN
      ASM_SIMP_TAC[SPOKE_EQ; MOD_MOD_REFL];
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      ASM_SIMP_TAC[PV_HAT; FAN_TURN] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC FAN_MOD THEN ASM_REWRITE_TAC[MOD_MOD_REFL]];
    MAP_EVERY EXISTS_TAC
     [`MIRROR (G:(A->bool)#(A->A->bool)#(A->A->A))`;
      `SPOKE G (w:A) v (x + 2 * n)`] THEN
    ASM_SIMP_TAC[WHEEL_TURN; WHEEL_MIRROR] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[SETTLED_MIRROR]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[MOVED] THEN
    SUBGOAL_THEN `!u:A. DEG (MIRROR G) u = DEG G u`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[DEG; MIRROR_PARTS]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `i < 2 * n`)) THEN
    DISCH_THEN(DISJ_CASES_THEN STRIP_ASSUME_TAC) THENL
     [ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      ASM_SIMP_TAC[PV_SPOKE; SPOKE_FLIP;
                   ARITH_RULE `i < n ==> i <= x + 2 * n`] THEN
      AP_TERM_TAC THEN ASM_SIMP_TAC[SPOKE_EQ; MOD_MOD_REFL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN
      ASM_SIMP_TAC[PV_HAT; FAN_FLIP;
                   ARITH_RULE `j < n ==> j + 1 <= x + 2 * n`] THEN
      AP_TERM_TAC THEN MATCH_MP_TAC FAN_MOD THEN
      ASM_REWRITE_TAC[MOD_MOD_REFL] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* The charge as a sum over the spokes.                                      *)
(* ------------------------------------------------------------------------- *)

let RSUM = define
 `(RSUM (f:num->num) 0 = 0) /\ (RSUM f (SUC k) = RSUM f k + f k)`;;

let RSUM_ISUM = prove
 (`!(f:num->num) g n.
     isum {i | i < n} (\i. int_of_num(f i) - int_of_num(g i)) =
     int_of_num(RSUM f n) - int_of_num(RSUM g n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[CONJUNCT1 LT; EMPTY_GSPEC; ISUM_CLAUSES; RSUM; INT_SUB_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `{i | i < SUC n} = n INSERT {i | i < n}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INSERT; LT]; ALL_TAC] THEN
  SIMP_TAC[ISUM_CLAUSES; FINITE_NUMSEG_LT; IN_ELIM_THM; LT_REFL] THEN
  ASM_REWRITE_TAC[RSUM; GSYM INT_OF_NUM_ADD] THEN INT_ARITH_TAC);;

let CHARGE_SPOKES = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
     TIGHT G /\ ADJ G w v
     ==> CHARGE G w = &10 * (&6 - &(DEG G w)) +
           (&(RSUM (\i. FLOW G (SPOKE G w v i) w) (DEG G w)) -
            &(RSUM (\i. FLOW G w (SPOKE G w v i)) (DEG G w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CHARGE] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM RSUM_ISUM] THEN
  SUBGOAL_THEN `{u:A | ADJ G w u} =
                IMAGE (SPOKE G w v) {i | i < DEG G w}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[SPOKES_ALL; SPOKE_ADJ]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) ISUM_IMAGE o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT GEN_TAC THEN
    ASM_SIMP_TAC[SPOKE_EQ; IMP_CONJ; MOD_LT];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]]);;

(* a bound c for the difference at each of d >= 12 spokes *)

let RSUM_LE = prove
 (`!f g c n. (!i. f i <= g i + c) ==> RSUM f n <= RSUM g n + c * n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[RSUM; LE_0; MULT_CLAUSES] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ARITH_TAC);;

let CHARGE_12 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
     TIGHT G /\ ADJ G w v /\ 12 <= DEG G w /\
     (!v'. ADJ G w v' ==> CAPPED G w v' 12 32 1005)
     ==> CHARGE G w <= &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] CHARGE_SPOKES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`\i. FLOW G (SPOKE G (w:A) v i) w`;
    `\i. FLOW G w (SPOKE G (w:A) v i)`; `5`; `DEG G (w:A)`] RSUM_LE) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SPOKE G (w:A) v (i + DEG G w - 5)`) THEN
    ASM_SIMP_TAC[SPOKE_ADJ; CAPPED] THEN
    SUBGOAL_THEN `!f. PART 32 f 12 = f 5` (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      REWRITE_TAC(PART :: map num_CONV
       [`12`; `11`; `10`; `9`; `8`; `7`; `6`; `5`; `4`; `3`; `2`; `1`]) THEN
      REWRITE_TAC[WAND; WSHR] THEN CONV_TAC(ONCE_DEPTH_CONV ARM_EVAL_CONV) THEN
      REWRITE_TAC[ADD_CLAUSES]; ALL_TAC] THEN
    REWRITE_TAC[SPOKE_SPOKE] THEN
    SUBGOAL_THEN `SPOKE G (w:A) v ((i + DEG G w - 5) + 5) = SPOKE G w v i`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[SPOKE_EQ] THEN
      SUBGOAL_THEN `(i + DEG G (w:A) - 5) + 5 = 1 * DEG G w + i`
      SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]];
      ARITH_TAC];
    REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
                GSYM INT_OF_NUM_MUL] THEN
    UNDISCH_TAC `12 <= DEG G (w:A)` THEN REWRITE_TAC[GSYM INT_OF_NUM_LE] THEN
    INT_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* charges: bounds for sets of spokes with weights, that together count      *)
(* every spoke twice.                                                        *)
(* ------------------------------------------------------------------------- *)

let WSUM = define
 `(WSUM c f 0 = 0) /\ (WSUM c f (SUC k) = WSUM c f k + c k * f k)`;;

let WSUM_0 = prove
 (`!c f n. (!i. i < n ==> c i = 0) ==> WSUM c f n = 0`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[WSUM] THEN
  DISCH_TAC THEN ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`; LT;
    MULT_CLAUSES; ADD_CLAUSES]);;

let WSUM_2 = prove
 (`!c f n. (!i. i < n ==> c i = 2) ==> WSUM c f n = 2 * RSUM f n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[WSUM; RSUM] THENL
   [ARITH_TAC; DISCH_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`; LT] THEN ARITH_TAC);;

let WSUM_ADD = prove
 (`!c c' f p x n.
     (!i. i < n ==> c' i = c i + (if WAND (WSHR x i) 1 = 0 then 0 else p))
     ==> WSUM c' f n = WSUM c f n + p * PART x f n`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  INDUCT_TAC THEN REWRITE_TAC[WSUM; PART; MULT_CLAUSES; ADD_CLAUSES] THEN
  DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < n ==> i < SUC n`; LT] THEN
  COND_CASES_TAC THEN REWRITE_TAC[ADD_CLAUSES; LEFT_ADD_DISTRIB;
    RIGHT_ADD_DISTRIB] THEN ARITH_TAC);;

let WEIGHTS_CAPPED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n c c' tot k x u p.
     1000 * k + WSUM c (\i. FLOW G (SPOKE G w v i) w) n <=
       tot + WSUM c (\i. FLOW G w (SPOKE G w v i)) n /\
     CAPPED G w v n x u /\
     (!i. i < n ==> c' i = c i + (if WAND (WSHR x i) 1 = 0 then 0 else p))
     ==> 1000 * (k + p) + WSUM c' (\i. FLOW G (SPOKE G w v i) w) n <=
         (tot + p * u) + WSUM c' (\i. FLOW G w (SPOKE G w v i)) n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CAPPED] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP WSUM_ADD th]) THEN
  ABBREV_TAC `P = PART x (\i. FLOW G (SPOKE G (w:A) v i) w) n` THEN
  ABBREV_TAC `Q = PART x (\i. FLOW G w (SPOKE G (w:A) v i)) n` THEN
  SUBGOAL_THEN `p * (1000 + P) <= p * (u + Q)` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_LCANCEL]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB] THEN
  UNDISCH_TAC `1000 * k + WSUM c (\i. FLOW G (SPOKE G (w:A) v i) w) n <=
               tot + WSUM c (\i. FLOW G w (SPOKE G w v i)) n` THEN
  ARITH_TAC);;

let WEIGHTS_CHARGE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n c tot k.
     WHEEL_AT G w v n /\ n < 12 /\ (!i. i < n ==> c i = 2) /\
     1000 * k + WSUM c (\i. FLOW G (SPOKE G w v i) w) n <=
       tot + WSUM c (\i. FLOW G w (SPOKE G w v i)) n /\
     tot + 120 <= 20 * n + 1 + 1000 * k
     ==> CHARGE G w <= &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `TIGHT G /\ ADJ G (w:A) v /\ DEG G w = n`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN
    ASM_SIMP_TAC[ARITH_RULE `n < 12 ==> ~(n = 12)`]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] CHARGE_SPOKES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `1000 * k + WSUM c (\i. FLOW G (SPOKE G (w:A) v i) w) n <=
               tot + WSUM c (\i. FLOW G w (SPOKE G w v i)) n` THEN
  ASM_SIMP_TAC[WSUM_2] THEN
  UNDISCH_TAC `tot + 120 <= 20 * n + 1 + 1000 * k` THEN
  REWRITE_TAC[GSYM INT_OF_NUM_LE; GSYM INT_OF_NUM_ADD;
              GSYM INT_OF_NUM_MUL] THEN INT_ARITH_TAC);;

(* the loops over the counts at 204400 *)

let CHARGES_39 = prove
 (`!A n. n <= 12
         ==> WP (\B. (!i. ~(204400 <= i /\ i < 204400 + n) ==> B i = A i) /\
                     !i. i < n ==> B (204400 + i) = 0)
                (cw_charges_39 n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef charges_defs "cw_charges_39"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,p). p <= n /\
        (!i. ~(204400 <= i /\ i < 204400 + n) ==> B i = A i) /\
        !i. i < p ==> B (204400 + i) = 0`;
    `\(B:num->num,p). n - p:num`;
    `\B. (!i. ~(204400 <= i /\ i < 204400 + n) ==> B i = A i) /\
         !i. i < n ==> (B:num->num) (204400 + i) = 0`;
    `cw_charges_39_body n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             REWRITE_TAC[LE_0; CONJUNCT1 LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `p:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef charges_defs "cw_charges_39_body"] THEN
  ASM_CASES_TAC `p < n:num` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP] THEN
    ASM_MESON_TAC[ARITH_RULE `p <= n /\ ~(p < n) ==> p = n:num`]] THEN
  SUBGOAL_THEN
   `WADD p 204400 = 204400 + p /\ 204400 + p < 345536 /\ WADD p 1 = p + 1`
   (fun th -> ASM_REWRITE_TAC[th; WP; SUMP]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `p < n:num` THEN ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    UNDISCH_TAC `p < n:num` THEN ARITH_TAC]);;

let CHARGES_67 = prove
 (`!A p n x. n <= 12 /\ p <= 3 /\ (!i. i < n ==> A (204400 + i) <= 1000)
     ==> WP (\B. (!i. ~(204400 <= i /\ i < 204400 + n) ==> B i = A i) /\
                 !i. i < n ==> B (204400 + i) = A (204400 + i) +
                       (if WAND (WSHR x i) 1 = 0 then 0 else p))
            (cw_charges_67 p n x (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef charges_defs "cw_charges_67"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,k). k <= n /\
        (!i. ~(204400 <= i /\ i < 204400 + k) ==> B i = A i) /\
        !i. i < k ==> B (204400 + i) = A (204400 + i) +
                       (if WAND (WSHR x i) 1 = 0 then 0 else p)`;
    `\(B:num->num,k). n - k:num`;
    `\B. (!i. ~(204400 <= i /\ i < 204400 + n) ==> B i = A i) /\
         !i. i < n ==> (B:num->num) (204400 + i) = A (204400 + i) +
                       (if WAND (WSHR x i) 1 = 0 then 0 else p)`;
    `cw_charges_67_body p n x`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             REWRITE_TAC[LE_0; CONJUNCT1 LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `k:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef charges_defs "cw_charges_67_body"] THEN
  ASM_CASES_TAC `k < n:num` THENL
   [ALL_TAC;
    SUBGOAL_THEN `k = n:num` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[WP; SUMP]]] THEN
  SUBGOAL_THEN `(B:num->num) (204400 + k) = A (204400 + k)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `WADD k 204400 = 204400 + k /\ 204400 + k < 345536 /\ WADD k 1 = k + 1 /\
    WADD (A (204400 + k)) p = A (204400 + k) + p`
   (fun th -> ASM_REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `(A:num->num) (204400 + k) <= 1000` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `WAND (WSHR x k) 1 = 0` THEN
  ASM_REWRITE_TAC[WP; SUMP] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `k < n:num` THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `i:num = k` THENL
     [ASM_REWRITE_TAC[ADD_CLAUSES];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    UNDISCH_TAC `k < n:num` THEN ARITH_TAC;
    UNDISCH_TAC `k < n:num` THEN ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    ASM_CASES_TAC `i:num = k` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    UNDISCH_TAC `k < n:num` THEN ARITH_TAC]);;

let CHARGES_106 = prove
 (`!A n. n <= 12
         ==> WP (SUMP (\u:1. T) (\u:1. !i. i < n ==> A (204400 + i) = 2))
                (cw_charges_106 A n 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef charges_defs "cw_charges_106"] THEN
  MP_TAC(ISPECL
   [`\p. p <= n /\ !i. i < p ==> (A:num->num) (204400 + i) = 2`;
    `\p. n - p:num`;
    `SUMP (\u:1. T) (\u:1. !i. i < n ==> (A:num->num) (204400 + i) = 2)`;
    `cw_charges_106_body A n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             REWRITE_TAC[LE_0; CONJUNCT1 LT]] THEN
  X_GEN_TAC `p:num` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef charges_defs "cw_charges_106_body"] THEN
  ASM_CASES_TAC `p < n:num` THENL
   [ALL_TAC;
    SUBGOAL_THEN `p = n:num` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[WP; SUMP; LT_REFL]]] THEN
  SUBGOAL_THEN
   `WADD p 204400 = 204400 + p /\ 204400 + p < 345536 /\ WADD p 1 = p + 1`
   (fun th -> ASM_REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP] THEN REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `p < n:num` THEN ARITH_TAC;
    REPEAT STRIP_TAC THEN ASM_CASES_TAC `i:num = p` THENL
     [ASM_REWRITE_TAC[]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    UNDISCH_TAC `p < n:num` THEN ARITH_TAC]);;

let WAND_LOW = prove
 (`(!x. WAND x 3 = x MOD 4) /\ (!x. WAND x 65535 = x MOD 65536) /\
   (!x. WAND x 31 = x MOD 32) /\ (!x. WAND x 1 = x MOD 2) /\
   (!x. WAND x 7 = x MOD 8) /\ (!x. WAND x 268435455 = x MOD 268435456)`,
  REWRITE_TAC[WAND] THEN
  MAP_EVERY (fun k -> MP_TAC(SPECL [k; `64`] BITS_MASK))
    [`2`; `16`; `5`; `1`; `3`; `28`] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN SIMP_TAC[]);;

let WAND_MASKS = prove
 (`(!x. WAND x 3 < 4) /\ (!x. WAND x 65535 < 65536) /\
   (!x. WAND x 15 < 16) /\ (!x. WAND x 31 < 32) /\ (!x. WAND x 1 < 2) /\
   (!x. WAND x 7 < 8) /\ (!x. WAND x 268435455 < 268435456)`,
  REWRITE_TAC[WAND_LOW; WAND_15; MOD_LT_EQ; ARITH_EQ]);;

(* what bound gives, for an abstract property Q of a set and its bound       *)

let BOUNDING = new_definition
 `BOUNDING (A:num->num) n rs1 rs2 e c Q <=>
    !D x u y. STANDING D n rs1 rs2 /\ (!p. p < 64 ==> D (e + p) = A (e + p))
      ==> WP (\(B,r). (!i. i < 200000 \/ 204313 <= i /\ i < e + 64 \/
                          345480 < i ==> B i = D i) /\
                     STANDING B n rs1 rs2 /\ (~(r = 0) ==> Q x u))
             (cw_bound D e x u y c)`;;

let COUNTS_STANDING = prove
 (`!A B n rs1 rs2.
     STANDING A n rs1 rs2 /\
     (!i. i < 204400 \/ 204432 <= i /\ i < 330000 ==> B i = A i)
     ==> STANDING B n rs1 rs2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC STANDING_SAME THEN
  EXISTS_TAC `A:num->num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [STANDING]) THEN
  REWRITE_TAC[SLOTS_64] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `s < 32 ==> 204100 + s < 204400`;
               ARITH_RULE `s < 64 ==> 204200 + s < 204400`] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let CHARGES_95 = prove
 (`!A n rs1 rs2 e b c Q P c0 t0.
     STANDING A n rs1 rs2 /\ BOUNDING A n rs1 rs2 e c Q /\
     (!i. i < n ==> A (204400 + i) = 0) /\
     210000 <= e /\ e < 270001 /\ c0 + t0 <= 160000 /\ t0 < 32 /\
     (!cnt. (!i. i < n ==> cnt i = 0) ==> P cnt 0 0) /\
     (!cnt cnt' tot k x u p.
        P cnt tot k /\ Q x u /\
        (!i. i < n ==>
           cnt' i = cnt i + (if WAND (WSHR x i) 1 = 0 then 0 else p))
        ==> P cnt' (tot + p * u) (k + p))
     ==> WP (SUMP (\B. (!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/
                            i = 345481 \/ 345501 < i ==> B i = A i) /\
                       STANDING B n rs1 rs2)
                  (\(B,n',tot,k).
                       (!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/
                            i = 345481 \/ 345501 < i ==> B i = A i) /\
                       STANDING B n rs1 rs2 /\
                       n' = n /\ tot <= 6400000 /\ k <= 96 /\
                       P (\i. B (204400 + i)) tot k))
            (cw_charges_95 b c (A,n,c0,0,0,t0,e))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef charges_defs "cw_charges_95"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,n':num,c1:num,tot,k,t,e':num).
       n' = n /\ e' = e /\ c1 + t <= 160000 /\ t < 32 /\
       (!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/
            i = 345481 \/ 345501 < i ==> B i = A i) /\
       STANDING B n rs1 rs2 /\
       (!i. i < n ==> B (204400 + i) + 3 * t <= 96) /\
       tot + 200000 * t <= 6400000 /\ k + 3 * t <= 96 /\
       P (\i. B (204400 + i)) tot k`;
    `\(B:num->num,n':num,c1:num,tot:num,k:num,t,e':num). t:num`;
    `SUMP (\B. (!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/
                            i = 345481 \/ 345501 < i ==> B i = A i) /\
                       STANDING B n rs1 rs2)
                  (\(B,n',tot,k).
                       (!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/
                            i = 345481 \/ 345501 < i ==> B i = A i) /\
                       STANDING B n rs1 rs2 /\
                       n' = n /\ tot <= 6400000 /\ k <= 96 /\
                       P (\i. B (204400 + i)) tot k)`;
    `cw_charges_95_body b c`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN ASM_ARITH_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `n':num`; `c1:num`; `tot:num`;
    `k:num`; `t:num`; `e':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    STRIP_ASSUME_TAC)) THEN
  REWRITE_TAC[sdef charges_defs "cw_charges_95_body"] THEN
  ASM_CASES_TAC `t = 0` THENL
   [ASM_REWRITE_TAC[WP; SUMP] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c1 < 345536` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `x = WAND (B (c1:num)) 65535` THEN
  ABBREV_TAC `p = WAND (B (c1:num) DIV 65536) 3` THEN
  ABBREV_TAC `u = WAND (B (c1:num) DIV 262144) 65535` THEN
  SUBGOAL_THEN `p <= 3 /\ u < 65536` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["p"; "u"] THEN
    REWRITE_TAC[ARITH_RULE `p <= 3 <=> p < 4`] THEN
    REWRITE_TAC[WAND_MASKS]; ALL_TAC] THEN
  SUBGOAL_THEN `n <= 12` ASSUME_TAC THENL
   [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `p:num`; `n:num`; `x:num`] CHARGES_67) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `96`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN X_GEN_TAC `D:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `p * u <= 3 * 65535` ASSUME_TAC THENL
   [MATCH_MP_TAC LE_MULT2 THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `WADD tot (WMUL p u) = tot + p * u /\ WADD k p = k + p /\
    WADD c1 1 = c1 + 1 /\ WSUB t 1 = t - 1`
   (fun th -> REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `WMUL p u = p * u` SUBST1_TAC THENL
     [MATCH_MP_TAC WMUL_SMALL THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC WADD_SMALL ORELSE MATCH_MP_TAC WSUB_SMALL) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `t1 = t - 1` THEN
  W(fun (_,g) ->
    let a = find_term (fun t -> can (term_match [] `UPD A 345501 x`) t) g in
    ABBREV_TAC(mk_eq(`D1:num->num`,a))) THEN
  SUBGOAL_THEN
   `D1 345495 = WADD b 1605632 /\ D1 345496 = n /\ D1 345497 = c1 + 1 /\
    D1 345498 = tot + p * u /\ D1 345499 = k + p /\ D1 345500 = t1 /\
    (D1:num->num) 345501 = e`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D1" THEN REWRITE_TAC[UPD; ARITH_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < 345495 \/ 345501 < i ==> (D1:num->num) i = D i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "D1" THEN
    REWRITE_TAC[UPD] THEN
    SUBGOAL_THEN
     `~(i = 345495) /\ ~(i = 345496) /\ ~(i = 345497) /\ ~(i = 345498) /\
      ~(i = 345499) /\ ~(i = 345500) /\ ~(i = 345501)`
     (fun th -> REWRITE_TAC[th]) THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `D1:num->num`)) THEN
  SUBGOAL_THEN
   `!i. i < 204400 \/ 204432 <= i /\ i < 345495 \/ 345501 < i
        ==> (D1:num->num) i = B i` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(D:num->num) i` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `STANDING D1 n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC COUNTS_STANDING THEN EXISTS_TAC `B:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`D1:num->num`; `x:num`; `u:num`;
    `c + 4 * 797`] o GEN_REWRITE_RULE I [BOUNDING]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(B:num->num) (e + p')` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`E:num->num`; `r:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. 345480 < i ==> (E:num->num) i = D1 i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `!i. 345480 < i ==> (E:num->num) i = D1 i`)) THEN
  SUBGOAL_THEN
   `!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/ i = 345481 \/ 345501 < i
        ==> (E:num->num) i = A i` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(D1:num->num) i` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) i` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `r = 0` THEN ASM_REWRITE_TAC[WP; SUMP] THEN
  SUBGOAL_THEN
   `!i. i < n ==> (E:num->num) (204400 + i) = B (204400 + i) +
                  (if WAND (WSHR x i) 1 = 0 then 0 else p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(D1:num->num) (204400 + i)` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(D:num->num) (204400 + i)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `t = t1 + 1` SUBST_ALL_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `96`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `p <= 3` THEN
    COND_CASES_TAC THEN ARITH_TAC;
    ASM_ARITH_TAC; ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`\i. (B:num->num) (204400 + i)`; `x:num`] THEN
    ASM_SIMP_TAC[]; ASM_ARITH_TAC]);;

let PART_NONE = prove
 (`!f n. PART 0 f n = 0`,
  GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[PART; ZERO_SET; ADD_CLAUSES]);;

let CHARGES_WP = prove
 (`!A n rs1 rs2 e t c0 x30 b c.
     STANDING A n rs1 rs2 /\
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS /\
     210000 <= e /\ e < 270001 /\ c0 + t <= 160000 /\ t < 32
     ==> WP (\(B,r). (!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/
                          345501 < i ==> B i = A i) /\
                     STANDING B n rs1 rs2 /\
                     (~(r = 0)
                      ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                             WHEEL_AT G w v n /\
                             FITTED G w v n (\p. A (e + p))
                             ==> SETTLED G w \/
                                 n = 12 /\ CAPPED G w v 12 32 1005))
            (cw_charges A c0 e t x30 b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef charges_defs "cw_charges"] THEN
  ABBREV_TAC `A1 = UPD A 345481 x30` THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `!i. ~(i = 345481) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 345481 = x30` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `A1:num->num`)) THEN
  SUBGOAL_THEN `STANDING A1 n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC COUNTS_STANDING THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 204500 = n /\ n <= 12 /\ 5 <= n`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. p < 64 ==> (A1:num->num) (e + p) = A (e + p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. (n = 12 ==> s = 32 \/ s = 0)
        ==> !D u y. STANDING D n rs1 rs2 /\
                    (!p. p < 64 ==> D (e + p) = A1 (e + p))
      ==> WP (\(B,r). (!i. i < 200000 \/ 204313 <= i /\ i < e + 64 \/
                          345480 < i ==> B i = D i) /\
                     STANDING B n rs1 rs2 /\
                     (~(r = 0)
                      ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                             WHEEL_AT G w v n /\
                             FITTED G w v n (\p. A (e + p))
                             ==> NEARBY G w \/ CAPPED G w v n s u))
             (cw_bound D e s u y c)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`D:num->num`; `n:num`; `rs1:(num list)list`;
      `rs2:(num list)list`; `e:num`; `s:num`; `u:num`; `y:num`; `c:num`]
      BOUND_WP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    (fun (asl,w) ->
       (DISCH_THEN(fun th -> MATCH_MP_TAC WP_MONO THEN
          EXISTS_TAC (rand(rator(concl th))) THEN
          CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC])) (asl,w)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`B:num->num`; `r:num`] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ASSUME `~(r = 0)`] o
      check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FITTED_SAME THEN
    EXISTS_TAC `\p. (A:num->num) (e + p)` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `p < 64` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`n <= 12`; `p <= 5 * n`] THEN ARITH_TAC;
      ASM_SIMP_TAC[]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `n = 12` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[WP_OBIND] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `32` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `cw_bound`)) (concl th)))
    THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`A1:num->num`; `1005`; `c + 4 * 734`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN WP_USE_TAC THEN
    MAP_EVERY X_GEN_TAC [`B:num->num`; `r:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(B:num->num) 345481 = x30` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    ASM_REWRITE_TAC[WP] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(A1:num->num) i` THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ASSUME `~(r = 0)`] o
        check (is_imp o concl)) THEN
      REWRITE_TAC[FORALL_PAIR_THM] THEN
      REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
      REWRITE_TAC[SETTLED] THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  ASM_CASES_TAC `t = 0` THENL
   [ASM_REWRITE_TAC[WP_OBIND] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `cw_bound`)) (concl th)))
    THEN REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`A1:num->num`; `0`; `c + 4 * 744`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN WP_USE_TAC THEN
    MAP_EVERY X_GEN_TAC [`B:num->num`; `r:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(B:num->num) 345481 = x30` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    ASM_REWRITE_TAC[WP] THEN CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(A1:num->num) i` THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ASSUME `~(r = 0)`] o
      check (is_imp o concl)) THEN
    REWRITE_TAC[FORALL_PAIR_THM] THEN
    REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
    REWRITE_TAC[SETTLED; CAPPED; PART_NONE;
                ARITH_RULE `~(1000 + 0 <= 0 + 0)`] THEN CONV_TAC TAUT;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A1:num->num`; `n:num`] CHARGES_39) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `D:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `STANDING D n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC COUNTS_STANDING THEN EXISTS_TAC `A1:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < 204400 \/ 204432 <= i ==> (D:num->num) i = A1 i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`D:num->num`; `n:num`; `rs1:(num list)list`;
    `rs2:(num list)list`; `e:num`; `b:num`; `c:num`;
    `\x u. !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
         WHEEL_AT G w v n /\ FITTED G w v n (\p. A (e + p))
         ==> NEARBY G w \/ CAPPED G w v n x u`;
    `\cnt tot k. !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
         WHEEL_AT G w v n /\ FITTED G w v n (\p. A (e + p))
         ==> NEARBY G w \/
             1000 * k + WSUM cnt (\i. FLOW G (SPOKE G w v i) w) n <=
             tot + WSUM cnt (\i. FLOW G w (SPOKE G w v i)) n`;
    `c0:num`; `t:num`] CHARGES_95) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[BOUNDING] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:num` o check (fun th ->
        is_forall(concl th) && can (find_term ((=) `cw_bound`)) (concl th)))
      THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC) THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `p:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(D:num->num) (e + p)` THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `210000 <= e` THEN ARITH_TAC;
      REPEAT STRIP_TAC THEN DISJ2_TAC THEN
      ASM_SIMP_TAC[WSUM_0; MULT_CLAUSES; ADD_CLAUSES; LE_REFL];
      REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [wG; `w:A`; `v:A`] THEN STRIP_TAC THEN
      ASM_CASES_TAC `NEARBY G (w:A)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC WEIGHTS_CAPPED THEN
      MAP_EVERY EXISTS_TAC [`cnt:num->num`; `x:num`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC THEN
  REWRITE_TAC[SUMP; SUMCASE; FORALL_PAIR_THM] THENL
   [X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(B:num->num) 345481 = x30` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    ASM_REWRITE_TAC[WP] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(D:num->num) i` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) i` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `n':num`; `tot:num`; `k:num`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `(B:num->num) 345481 = x30` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/ 345501 < i
        ==> (B:num->num) i = A i` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(D:num->num) i` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) i` THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `n:num`] CHARGES_106) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC THEN
  REWRITE_TAC[SUMP; SUMCASE] THENL
   [ASM_REWRITE_TAC[WP]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `WADD (WADD (WADD (WMUL n 4) (WMUL n 16)) 1) (WMUL k 1000) =
    20 * n + 1 + 1000 * k /\ WADD tot 120 = tot + 120`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN UNDISCH_TAC `n <= 12` THEN
    UNDISCH_TAC `k <= 96` THEN UNDISCH_TAC `tot <= 6400000` THEN ARITH_TAC;
    ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; ARITH_EQ] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th ->
    is_forall(concl th) && can (find_term is_disj) (concl th) &&
    can (find_term (fun t -> try fst(dest_const t) = "WSUM"
      with _ -> false)) (concl th))) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  REPEAT(MATCH_MP_TAC MONO_FORALL THEN GEN_TAC) THEN
  DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN
  ASM_REWRITE_TAC[SETTLED] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  DISJ2_TAC THEN MATCH_MP_TAC WEIGHTS_CHARGE THEN
  MAP_EVERY EXISTS_TAC [`v:A`; `n:num`;
    `\i. (B:num->num) (204400 + i)`; `tot:num`; `k:num`] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(20 * n + 1 + 1000 * k < tot + 120)` THEN
  MP_TAC(ASSUME `n <= 12`) THEN MP_TAC(ASSUME `~(n = 12)`) THEN ARITH_TAC);;

type_invention_error := false;;
