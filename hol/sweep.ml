(* ========================================================================= *)
(* The reduction in the reducibility program: count, sweep and reduce.       *)
(*                                                                           *)
(* The table has for each signed position z (SLOT z) a word W63 h l: h tells *)
(* how many codes of the records on the list with on = 0 are z or - z (for   *)
(* z >= 0, and one more for z = 0), and l how many codes of the records with *)
(* on = 1 are z.  A record is on the list as long as all its codes are live  *)
(* (nonzero in the table).                                                   *)
(*                                                                           *)
(* P is a set of positions (closed under negation) that the records support  *)
(* (SUPP): each has all the marks that it needs from records with only codes *)
(* in P.  Then these records stay on the list, so the positions in P stay    *)
(* live and their words are right (STATE).  Nothing is said about the other  *)
(* positions.                                                                *)
(* ========================================================================= *)

needs "check.ml";;

prioritize_num();;

(* ------------------------------------------------------------------------- *)
(* The words of the table.                                                   *)
(* ------------------------------------------------------------------------- *)

let W63 = new_definition
 `W63 h l = 9223372036854775808 + 4294967296 * h + l`;;

let WAND_HIGH = prove
 (`!n m j x. ARM_BITS (/\) (n + m) x (2 EXP n * j) =
             2 EXP n * ARM_BITS (/\) m (x DIV 2 EXP n) j`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [REWRITE_TAC[EXP; ADD_CLAUSES; MULT_CLAUSES; DIV_1]; ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES; arm_def "ARM_BITS"; EXP; GSYM MULT_ASSOC] THEN
  REWRITE_TAC[ODD_MULT; ARITH; ADD_CLAUSES; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `(2 * 2 EXP n * j) DIV 2 = 2 EXP n * j` SUBST1_TAC THENL
   [ARITH_TAC; ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let W63_FACTS = prove
 (`!h l. h < 2147483648 /\ l < 2147483648
         ==> W63 h l < 18446744073709551616 /\ ~(W63 h l = 0) /\
             (WAND (W63 h l) 2147483647 = 0 <=> l = 0) /\
             (WAND (W63 h l) 9223372032559808512 = 0 <=> h = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[W63; WAND] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; ARITH_TAC;
    MP_TAC(SPECL [`31`; `64`; `9223372036854775808 + 4294967296 * h + l`]
      BITS_MASK) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `9223372036854775808 + 4294967296 * h + l =
                  2147483648 * (4294967296 + 2 * h) + l` SUBST1_TAC THENL
     [ARITH_TAC; ASM_SIMP_TAC[MOD_MULT_ADD; MOD_LT]];
    MP_TAC(SPECL [`32`; `32`; `2147483647`;
      `9223372036854775808 + 4294967296 * h + l`] WAND_HIGH) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `(9223372036854775808 + 4294967296 * h + l) DIV 4294967296 =
                  2147483648 + h` SUBST1_TAC THENL
     [MATCH_MP_TAC DIV_UNIQ THEN EXISTS_TAC `l:num` THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`31`; `32`; `2147483648 + h`] BITS_MASK) THEN
    CONV_TAC NUM_REDUCE_CONV THEN DISCH_THEN SUBST1_TAC THEN
    SUBGOAL_THEN `2147483648 + h = 2147483648 * 1 + h` SUBST1_TAC THENL
     [ARITH_TAC; ASM_SIMP_TAC[MOD_MULT_ADD; MOD_LT]] THEN
    REWRITE_TAC[MULT_EQ_0; ARITH_EQ]]);;

(* the position that a code marks, and the unit in which it is counted       *)

let POS = new_definition
 `POS on (c:int) = if on = 0 then abs c else c`;;

let UNIT = new_definition
 `UNIT on = if on = 0 then 4294967296 else 1`;;

let POS_OK = prove
 (`!on c. CODE_OK c ==> CODE_OK (POS on c)`,
  REWRITE_TAC[POS; CODE_OK] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN
  INT_ARITH_TAC);;

let CODE_OK_NEG = prove
 (`!c. CODE_OK (--c) <=> CODE_OK c`,
  REWRITE_TAC[CODE_OK] THEN INT_ARITH_TAC);;

let WSUB_SLOT = prove
 (`!e. CODE_OK e ==> WSUB 1048576 (IW e) = SLOT (--e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `1048576 = IW (&1048576)` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IW_NUM THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `CODE_OK (--e)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CODE_OK_NEG]; ALL_TAC] THEN
  REWRITE_TAC[IW_WSUB; INT_ARITH `&1048576 - e:int = &1048576 + --e`] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP SLOT_INT) THEN
  MATCH_MP_TAC IW_NUM THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN ARITH_TAC);;

let SLOT_EQ = prove
 (`!x y. CODE_OK x /\ CODE_OK y ==> (SLOT x = SLOT y <=> x = y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN
  ASM_SIMP_TAC[SLOT_INT] THEN INT_ARITH_TAC);;

(* sums and counts                                                           *)

let CNT = new_recursive_definition num_RECURSION
 `(CNT (P:num->bool) 0 = 0) /\
  (CNT P (SUC n) = CNT P n + (if P n then 1 else 0))`;;

let CNT_LE = prove
 (`!P n. CNT P n <= n`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[CNT; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let CNT_ZERO = prove
 (`!P n. CNT P n = 0 ==> !i. i < n ==> ~P i`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[CNT; LT] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[ADD_EQ_0; ARITH_EQ] THEN
  ASM_MESON_TAC[]);;

let CNT_MONO = prove
 (`!P m n. m <= n ==> CNT P m <= CNT P n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LE] THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LE_REFL; CNT] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TOT = new_recursive_definition num_RECURSION
 `(TOT (f:num->num) 0 = 0) /\
  (TOT f (SUC n) = TOT f n + f n)`;;

let TOT_MONO = prove
 (`!f m n. m <= n ==> TOT f m <= TOT f n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[LE] THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LE_REFL; TOT] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let TOT_LATER = prove
 (`!f i j n. i <= j /\ j < n ==> TOT f i + f j <= TOT f n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`f:num->num`; `i:num`; `j:num`] TOT_MONO) THEN
  MP_TAC(SPECL [`f:num->num`; `SUC j`; `n:num`] TOT_MONO) THEN
  ASM_REWRITE_TAC[LE_SUC_LT; TOT] THEN ARITH_TAC);;

let TOT_EXT = prove
 (`!f g n. (!i. i < n ==> f i = g i) ==> TOT f n = TOT g n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[TOT; LT] THEN
  ASM_SIMP_TAC[]);;

let TOT_BOUND = prove
 (`!f n. (!i. i < n ==> f i <= 64) ==> TOT f n <= 64 * n`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[TOT; LT; LE_REFL; MULT_CLAUSES]
  THEN DISCH_TAC THEN MATCH_MP_TAC(ARITH_RULE
    `x <= y /\ z <= 64 ==> x + z <= 64 + y`) THEN ASM_SIMP_TAC[]);;

(* the first j codes of L that count for z, high (q) or low                  *)

let MK = new_definition
 `MK q on L z j = CNT (\i. (on = 0 <=> q) /\ POS on (EL i L) = z) j`;;

let MKS = new_definition
 `MKS q (on:num->num) (L:num->int list) z e =
  MK q (on e) (L e) z (LENGTH (L e))`;;

let MK_STEP = prove
 (`!on L z j h l.
     (MK T on L z 0 = 0 /\ MK F on L z 0 = 0) /\
     (POS on (EL j L) = z
      ==> W63 (h + MK T on L z (j + 1)) (l + MK F on L z (j + 1)) =
          W63 (h + MK T on L z j) (l + MK F on L z j) + UNIT on) /\
     (~(POS on (EL j L) = z)
      ==> MK T on L z (j + 1) = MK T on L z j /\
          MK F on L z (j + 1) = MK F on L z j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MK; GSYM ADD1; CNT] THEN
  REWRITE_TAC[W63; UNIT] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_CASES_TAC `on = 0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* what the functions change: scratch, table, w places of the work list, and *)
(* their frames below k                                                      *)

let QUIET = new_definition
 `QUIET w k (A:num->num) B <=>
    !p. ~(102500 <= p /\ p < 102628) /\ ~(251415 <= p /\ p < 1845738) /\
        ~(5000000 <= p /\ p < 5000000 + w) /\
        ~(35065475 <= p /\ p < k) ==> B p = A p`;;

let QUIET_TRANS = prove
 (`!w k v j A B C. QUIET v j A B /\ QUIET w k B C /\ v <= w /\ j <= k
                   ==> QUIET w k A C`,
  REWRITE_TAC[QUIET] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) p` THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let QUIET_REFL = prove
 (`!w k A. QUIET w k A A`,
  REWRITE_TAC[QUIET]);;

let SCRATCH_QUIET = prove
 (`!w k A B. SCRATCH A B ==> QUIET w k A B`,
  REWRITE_TAC[SCRATCH; QUIET] THEN MESON_TAC[]);;

let QUIET_UPD = prove
 (`!w k A B p x. QUIET w k A B /\
     (251415 <= p /\ p < 1845738 \/ 5000000 <= p /\ p < 5000000 + w \/
      35065475 <= p /\ p < k)
     ==> QUIET w k A (UPD B p x)`,
  REWRITE_TAC[QUIET; UPD] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]);;

let REC_EXT = prove
 (`!A B e L on. REC A e L on /\ (!i. 10000000 <= i /\ i < 35000000
                                          ==> B i = A i)
                ==> REC B e L on`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`col:int`; `ch:num->int`; `k:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. i <= 7 ==> (B:num->num) (e + i) = A (e + i)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `0`) THEN FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES] THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `h <= 7` ASSUME_TAC THENL [NARITH_TAC; ASM_SIMP_TAC[]]);;

let REC_QUIET = prove
 (`!w k A B e L on. REC A e L on /\ QUIET w k A B /\ w <= 2999999
                    ==> REC B e L on`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REC_EXT THEN
  EXISTS_TAC `A:num->num` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[QUIET]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_ARITH_TAC);;

let REC_FACTS = prove
 (`!A e L on. REC A e L on
     ==> ALL CODE_OK L /\ 0 < LENGTH L /\ LENGTH L <= 64 /\ on <= 1 /\
         10000000 <= e /\ e <= 34999900 /\ A e DIV 16 = on`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REC] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[HEADER; LENGTH_CODES; EXP_LT_0; ARITH_EQ] THEN
  SUBGOAL_THEN `2 EXP (k - 1) <= 2 EXP 6` MP_TAC THENL
   [REWRITE_TAC[LE_EXP; ARITH] THEN NARITH_TAC; ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* add and kill: the codes of one record are counted, or no longer.  For the *)
(* positions in P the words are known.                                       *)
(* ------------------------------------------------------------------------- *)

let KOKP = new_definition
 `KOKP (P:int->bool) <=> !z. P z ==> CODE_OK z /\ P (--z)`;;

let SCRATCHED_CODE = prove
 (`!B L j. (!k. k < LENGTH L ==> (B:num->num) (102500 + k) = IW (EL k L)) /\
           ALL CODE_OK L /\ j < LENGTH L
           ==> B (j + 102500) = IW (EL j L) /\ CODE_OK (EL j L)`,
  REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `j + 102500 = 102500 + j`] THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[ALL_EL]]);;

let SCRATCH_SLOT = prove
 (`!B L n p x. n <= 64 /\ LENGTH L = n /\ 251415 <= p /\
     (!k. k < n ==> (B:num->num) (102500 + k) = IW (EL k L))
     ==> !k. k < n ==> UPD B p x (102500 + k) = IW (EL k L)`,
  REWRITE_TAC[UPD] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]);;

(* the position of a code, as the program computes it                        *)

let POS_WORD = prove
 (`!(f:num->V) on c. CODE_OK c
     ==> (if on = 0
          then if IW c < 2147483648 then f (WADD (IW c) 1048576)
               else f (WSUB 1048576 (IW c))
          else f (WADD (IW c) 1048576)) = f (SLOT (POS on c))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[WADD_SLOT; WSUB_SLOT; IW_LT31; POS] THEN
  ASM_CASES_TAC `on = 0` THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN ASM_INT_ARITH_TAC);;

let ADD_BODY = prove
 (`!B c on n j.
     j < n /\ n <= 64 /\ CODE_OK c /\ (B:num->num) (j + 102500) = IW c
     ==> add_44_body n on (B,j) =
         SOME (INL (UPD B (SLOT (POS on c))
                      (WADD (B (SLOT (POS on c))) (UNIT on)),j + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef add_defs "add_44_body"] THEN
  CONV_ASM W_CONV THEN CONV_ASM (fun ths -> ONCE_DEPTH_CONV(decide ths)) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`on:num`; `c:int`] POS_OK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN
  ASM_SIMP_TAC[WADD_SLOT; WSUB_SLOT; IW_LT31; POS; UNIT] THEN
  ASM_CASES_TAC `on = 0` THEN ASM_REWRITE_TAC[] THENL
   [ASM_CASES_TAC `&0:int <= c` THEN ASM_REWRITE_TAC[] THENL
     [SUBGOAL_THEN `abs c:int = c` SUBST1_TAC;
      SUBGOAL_THEN `abs c:int = --c` SUBST1_TAC] THEN
    TRY ASM_INT_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN CONV_ASM W_CONV THEN
  CONV_ASM (fun ths -> ONCE_DEPTH_CONV(decide ths)) THEN REWRITE_TAC[]);;

let W63_LT = prove
 (`!h l. h + 1 < 2147483648 /\ l < 2147483648
         ==> W63 h l + 4294967296 < 18446744073709551616 /\
             W63 h l < 18446744073709551616`,
  REWRITE_TAC[W63] THEN ARITH_TAC);;

let ADD_WP = prove
 (`!A e L on P h l x30.
     REC A e L on /\ KOKP P /\
     (!z. P z ==> A (SLOT z) = W63 (h z) (l z) /\
                  h z + 64 < 2147483648 /\ l z + 64 < 2147483648)
     ==> WP (\(B,v). QUIET 0 35065490 A B /\
              !z. P z ==> B (SLOT z) = W63 (h z + MK T on L z (LENGTH L))
                                           (l z + MK F on L z (LENGTH L)))
            (add A e x30)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REC_FACTS) THEN
  REWRITE_TAC[sdef add_defs "add"] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `A1 = UPD A 35065489 x30` THEN
  SUBGOAL_THEN `(A1:num->num) 35065489 = x30 /\ A1 e = A e /\
                QUIET 0 35065490 A A1 /\ !z. CODE_OK z ==>
                A1 (SLOT z) = A (SLOT z)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD] THEN REPEAT CONJ_TAC THENL
     [COND_CASES_TAC THENL [NARITH_TAC; REWRITE_TAC[]];
      REWRITE_TAC[GSYM UPD] THEN MATCH_MP_TAC QUIET_UPD THEN
      REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC;
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN
      COND_CASES_TAC THENL [NARITH_TAC; REWRITE_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `REC A1 e L on` ASSUME_TAC THENL
   [MATCH_MP_TAC REC_QUIET THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065490`; `A:num->num`] THEN
    ASM_REWRITE_TAC[LE_0]; ALL_TAC] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[WP_OBIND] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CODES_WP) THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `n:num`] THEN
  REWRITE_TAC[CODES_AT] THEN STRIP_TAC THEN
  REWRITE_TAC[WP_OBIND; sdef add_defs "add_44"] THEN
  MP_TAC(ISPECL
   [`\(C,j). j <= n /\ QUIET 0 35065475 A1 C /\
       (!k. k < n ==> (C:num->num) (102500 + k) = IW (EL k L)) /\
       !z. P z ==> C (SLOT z) = W63 (h z + MK T on L z j)
                                    (l z + MK F on L z j)`;
    `\(C:num->num,j). n - j:num`;
    `\C. QUIET 0 35065475 A1 C /\
       !z. P z ==> C (SLOT z) = W63 (h z + MK T on L z n)
                                    (l z + MK F on L z n)`;
    `add_44_body n on`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `B:num->num,0`) THEN BETAS_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[LE_0]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[SCRATCH_QUIET]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:int` THEN DISCH_TAC THEN
      REWRITE_TAC[MK; CNT; ADD_CLAUSES] THEN
      SUBGOAL_THEN `CODE_OK z` ASSUME_TAC THENL
       [ASM_MESON_TAC[KOKP]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) (SLOT z)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SCRATCH]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN ARITH_TAC;
      DISCH_THEN WP_USE_TAC THEN X_GEN_TAC `C:num->num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(C:num->num) 35065489 = x30` SUBST1_TAC THENL
       [ASM_MESON_TAC[QUIET; ARITH_RULE `~(102500 <= 35065489 /\
          35065489 < 102628) /\ ~(251415 <= 35065489 /\ 35065489 < 1845738) /\
          ~(5000000 <= 35065489 /\ 35065489 < 5000000 + 0) /\
          ~(35065475 <= 35065489 /\ 35065489 < 35065475)`]; ALL_TAC] THEN
      REWRITE_TAC[WP] THEN BETAS_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC QUIET_TRANS THEN
        MAP_EVERY EXISTS_TAC [`0`; `35065490`; `A1:num->num`] THEN
        ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
        MAP_EVERY EXISTS_TAC [`0`; `35065475`; `C:num->num`] THEN
        ASM_REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC;
        ASM_MESON_TAC[]]]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `j:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[sdef add_defs "add_44_body"; LT_REFL; WP; SUMP] THEN
    BETAS_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `j < n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`C:num->num`; `L:int list`; `j:num`] SCRATCHED_CODE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c:int = EL j L` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num->num`; `c:int`; `on:num`; `n:num`; `j:num`]
    ADD_BODY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN
  MP_TAC(SPECL [`on:num`; `c:int`] POS_OK) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC QUIET_UPD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SCRATCH_SLOT THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `CODE_OK z` ASSUME_TAC THENL
   [ASM_MESON_TAC[KOKP]; ALL_TAC] THEN
  REWRITE_TAC[UPD] THEN ASM_SIMP_TAC[SLOT_EQ] THEN
  MP_TAC(SPECL [`on:num`; `L:int list`; `z:int`; `j:num`;
    `(h:int->num) z`; `(l:int->num) z`] MK_STEP) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `z:int = POS on c` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN ASM_SIMP_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC WADD_SMALL THEN
    MP_TAC(SPECL [`(h:int->num) z + MK T on L z j`;
                  `(l:int->num) z + MK F on L z j`] W63_LT) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z:int` o check (fun th ->
        can (find_term ((=) `h:int->num`)) (concl th) &&
        can (find_term ((=) `64`)) (concl th))) THEN
      ASM_REWRITE_TAC[MK] THEN
      MP_TAC(SPECL [`\i. (on = 0 <=> T) /\ POS on (EL i L) = z`; `j:num`]
        CNT_LE) THEN
      MP_TAC(SPECL [`\i. (on = 0 <=> F) /\ POS on (EL i L) = z`; `j:num`]
        CNT_LE) THEN ASM_ARITH_TAC;
      REWRITE_TAC[UNIT] THEN COND_CASES_TAC THEN ARITH_TAC];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC) THEN
    ASM_SIMP_TAC[]]);;

(* kill: the same with subtraction; a position of which a field becomes 0    *)
(* dies, but for the positions in P something stays                          *)

let KILL_39 = prove
 (`!B c j u. CODE_OK c /\ (u = 1 \/ u = 4294967296) /\ j < 64
     ==> kill_39 B (IW c) j u =
         SOME (INL ((if B (SLOT c) = 0 then B
                     else let w = WSUB (B (SLOT c)) u in
                          if WAND w (u * 2147483647) = 0
                          then UPD (UPD B (SLOT (--c)) 0) (SLOT c) 0
                          else UPD B (SLOT c) w),j + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[sdef kill_defs "kill_39"] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS) THEN
  MP_TAC(SPEC `--c:int` SLOT_BOUNDS) THEN ASM_REWRITE_TAC[CODE_OK_NEG] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[WADD_SLOT; WSUB_SLOT] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN CONV_ASM W_CONV THEN
  CONV_ASM (fun ths -> ONCE_DEPTH_CONV(decide ths)) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[WMUL] THEN CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  (SUBGOAL_THEN `WADD j 1 = j + 1` SUBST1_TAC THENL
    [MATCH_MP_TAC WADD_SMALL THEN ASM_ARITH_TAC; ALL_TAC]) THEN
  REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]));;

let KILL_BODY = prove
 (`!B c on n j.
     j < n /\ n <= 64 /\ CODE_OK c /\ (B:num->num) (j + 102500) = IW c
     ==> kill_56_body (UNIT on) on n (B,j) =
         let p = SLOT (POS on c) in
         SOME (INL ((if B p = 0 then B
                     else let w = WSUB (B p) (UNIT on) in
                          if WAND w (UNIT on * 2147483647) = 0
                          then UPD (UPD B (SLOT (--(POS on c))) 0) p 0
                          else UPD B p w),j + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef kill_defs "kill_56_body"] THEN
  CONV_ASM W_CONV THEN CONV_ASM (fun ths -> ONCE_DEPTH_CONV(decide ths)) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `UNIT on = 1 \/ UNIT on = 4294967296` ASSUME_TAC THENL
   [REWRITE_TAC[UNIT] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `j < 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`B:num->num`; `POS on c`; `j:num`; `UNIT on`] KILL_39) THEN
  MP_TAC(SPECL [`on:num`; `c:int`] POS_OK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(RAND_CONV(RAND_CONV let_CONV)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[IW_LT31; POS] THEN
  ASM_CASES_TAC `on = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&0:int <= c` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `abs c:int = c` SUBST1_TAC THENL
     [ASM_INT_ARITH_TAC; REWRITE_TAC[]];
    SUBGOAL_THEN `WSUB (IW (&0)) (IW c) = IW (abs c)`
      (fun th -> REWRITE_TAC[REWRITE_RULE[IW_0] th]) THEN
    REWRITE_TAC[IW_WSUB] THEN AP_TERM_TAC THEN ASM_INT_ARITH_TAC]);;

let W63_SUB = prove
 (`!h l h' l' on.
     W63 h l = W63 h' l' + UNIT on /\ h + 1 < 2147483648 /\ l < 2147483648 /\
     h' < 2147483648 /\ l' < 2147483648 /\ 0 < l' /\ (on = 0 ==> 0 < h')
     ==> ~(W63 h l = 0) /\ WSUB (W63 h l) (UNIT on) = W63 h' l' /\
         ~(WAND (W63 h' l') (UNIT on * 2147483647) = 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:num`; `l:num`] W63_LT) THEN
  MP_TAC(SPECL [`h':num`; `l':num`] W63_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MP_TAC(SPECL [`W63 h' l' + UNIT on`; `UNIT on`] WSUB_SMALL) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN ARITH_TAC;
    REWRITE_TAC[UNIT] THEN COND_CASES_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[ARITH_RULE `0 < x ==> ~(x = 0)`]]);;

let KILL_WP = prove
 (`!A e L on P h l x30.
     REC A e L on /\ KOKP P /\
     (!z. P z ==> A (SLOT z) = W63 (h z + MK T on L z (LENGTH L))
                                   (l z + MK F on L z (LENGTH L)) /\
                  0 < l z /\ (&0 <= z ==> 0 < h z) /\
                  h z + 64 < 2147483647 /\ l z + 64 < 2147483647)
     ==> WP (\(B,v). QUIET 0 35065476 A B /\
                     !z. P z ==> B (SLOT z) = W63 (h z) (l z))
            (kill A e x30)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP REC_FACTS) THEN
  REWRITE_TAC[sdef kill_defs "kill"] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `A1 = UPD A 35065475 x30` THEN
  SUBGOAL_THEN `(A1:num->num) 35065475 = x30 /\ A1 e = A e /\
                QUIET 0 35065476 A A1 /\ !z. CODE_OK z ==>
                A1 (SLOT z) = A (SLOT z)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD] THEN REPEAT CONJ_TAC THENL
     [COND_CASES_TAC THENL [NARITH_TAC; REWRITE_TAC[]];
      REWRITE_TAC[GSYM UPD] THEN MATCH_MP_TAC QUIET_UPD THEN
      REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC;
      REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN
      COND_CASES_TAC THENL [NARITH_TAC; REWRITE_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `REC A1 e L on` ASSUME_TAC THENL
   [MATCH_MP_TAC REC_QUIET THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065476`; `A:num->num`] THEN
    ASM_REWRITE_TAC[LE_0]; ALL_TAC] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN REWRITE_TAC[WP_OBIND] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CODES_WP) THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `n:num`] THEN
  REWRITE_TAC[CODES_AT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o SYM) MP_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(if on = 0 then kill_22 B 4294967296 on n x30
                 else kill_22 B 1 on n x30) = kill_22 B (UNIT on) on n x30`
  SUBST1_TAC THENL
   [REWRITE_TAC[UNIT] THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND; sdef kill_defs "kill_22"; sdef kill_defs "kill_56"]
  THEN
  MP_TAC(ISPECL
   [`\(C,j). j <= n /\ QUIET 0 35065475 A1 C /\
       (!k. k < n ==> (C:num->num) (102500 + k) = IW (EL k L)) /\
       !z. P z ==> ?h' l'. C (SLOT z) = W63 h' l' /\
                     h' + MK T on L z j = h z + MK T on L z n /\
                     l' + MK F on L z j = l z + MK F on L z n`;
    `\(C:num->num,j). n - j:num`;
    `\C. QUIET 0 35065475 A1 C /\
       !z. P z ==> C (SLOT z) = W63 (h z) (l z)`;
    `kill_56_body (UNIT on) on n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `B:num->num,0`) THEN BETAS_TAC THEN ANTS_TAC THENL
     [CONJ_TAC THENL [REWRITE_TAC[LE_0]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[SCRATCH_QUIET]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `z:int` THEN DISCH_TAC THEN
      MAP_EVERY EXISTS_TAC [`h z + MK T on L z n`; `l z + MK F on L z n`] THEN
      CONJ_TAC THENL
       [ALL_TAC; REWRITE_TAC[MK; CNT; ADD_CLAUSES]] THEN
      SUBGOAL_THEN `CODE_OK z` ASSUME_TAC THENL
       [ASM_MESON_TAC[KOKP]; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) (SLOT z)` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[SCRATCH]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN ARITH_TAC;
      DISCH_THEN WP_USE_TAC THEN X_GEN_TAC `C:num->num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(C:num->num) 35065475 = x30` SUBST1_TAC THENL
       [UNDISCH_TAC `QUIET 0 35065475 A1 C` THEN REWRITE_TAC[QUIET] THEN
        DISCH_THEN(MP_TAC o SPEC `35065475`) THEN
        CONV_TAC NUM_REDUCE_CONV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[WP] THEN BETAS_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC QUIET_TRANS THEN
        MAP_EVERY EXISTS_TAC [`0`; `35065476`; `A1:num->num`] THEN
        ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
        MAP_EVERY EXISTS_TAC [`0`; `35065475`; `C:num->num`] THEN
        ASM_REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC;
        FIRST_ASSUM ACCEPT_TAC]]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `j:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[sdef kill_defs "kill_56_body"; LT_REFL; WP; SUMP] THEN
    BETAS_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[EQ_ADD_RCANCEL]) THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:int` o check (fun th ->
      can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `j < n:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`C:num->num`; `L:int list`; `j:num`] SCRATCHED_CODE) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `c:int = EL j L` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num->num`; `c:int`; `on:num`; `n:num`; `j:num`]
    KILL_BODY) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `p = POS on c` THEN
  SUBGOAL_THEN `CODE_OK p` ASSUME_TAC THENL
   [ASM_MESON_TAC[POS_OK]; ALL_TAC] THEN
  SUBGOAL_THEN `CODE_OK (--p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[CODE_OK_NEG]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS o
    check (fun th -> concl th = `CODE_OK p`)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP SLOT_BOUNDS o
    check (fun th -> concl th = `CODE_OK (--p)`)) THEN
  ABBREV_TAC `D = if (C:num->num) (SLOT p) = 0 then C
     else let w = WSUB (C (SLOT p)) (UNIT on) in
          if WAND w (UNIT on * 2147483647) = 0
          then UPD (UPD C (SLOT (--p)) 0) (SLOT p) 0
          else UPD C (SLOT p) w` THEN
  SUBGOAL_THEN `QUIET 0 35065475 A1 D /\
                (!k. k < n ==> (D:num->num) (102500 + k) = IW (EL k L)) /\
                (!z. CODE_OK z /\ ~(z = p) /\ ~(z = --p)
                     ==> D (SLOT z) = C (SLOT z))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    REPEAT CONJ_TAC THENL
     [REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC QUIET_UPD THEN ASM_REWRITE_TAC[]);
      REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[UPD] THEN
      REPEAT STRIP_TAC THEN
      REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      REPEAT COND_CASES_TAC THEN REWRITE_TAC[UPD] THEN
      ASM_SIMP_TAC[SLOT_EQ]]; ALL_TAC] THEN
  REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT(CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
  X_GEN_TAC `z:int` THEN DISCH_TAC THEN
  SUBGOAL_THEN `CODE_OK z /\ P (--z)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[KOKP]; ALL_TAC] THEN
  MP_TAC(SPECL [`on:num`; `L:int list`; `z:int`; `j:num`] MK_STEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_CASES_TAC `(P:int->bool) p` THENL
   [ALL_TAC;
    SUBGOAL_THEN `~(z = p) /\ ~(z:int = --p)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; DISCH_THEN SUBST_ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[INT_NEG_NEG]) THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~(p:int = z)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:int` o check (fun th ->
      can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `D = UPD C (SLOT p) (WSUB (C (SLOT p)) (UNIT on)) /\
     ?h' l'. WSUB (C (SLOT p)) (UNIT on) = W63 h' l' /\
             h' + MK T on L p (j + 1) = h p + MK T on L p n /\
             l' + MK F on L p (j + 1) = l p + MK F on L p n`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC;
    UNDISCH_THEN `D = UPD C (SLOT p) (WSUB (C (SLOT p)) (UNIT on))`
      SUBST1_TAC THEN REWRITE_TAC[UPD] THEN ASM_SIMP_TAC[SLOT_EQ] THEN
    ASM_CASES_TAC `z:int = p` THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(p:int = z)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ASM_SIMP_TAC[]] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:int` o check (fun th ->
      can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[]] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:int` o check (fun th ->
    can (find_term is_exists) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h1:num` (X_CHOOSE_THEN `l1:num`
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:int` o check (fun th ->
    can (find_term ((=) `h:int->num`)) (concl th) &&
    can (find_term ((=) `2147483647`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\i. (on = 0 <=> T) /\ POS on (EL i L) = p`; `j + 1`; `n:num`]
    CNT_MONO) THEN
  MP_TAC(ISPECL [`\i. (on = 0 <=> F) /\ POS on (EL i L) = p`; `j + 1`; `n:num`]
    CNT_MONO) THEN
  MP_TAC(ISPECL [`\i. (on = 0 <=> T) /\ POS on (EL i L) = p`; `n:num`]
    CNT_LE) THEN
  MP_TAC(ISPECL [`\i. (on = 0 <=> F) /\ POS on (EL i L) = p`; `n:num`]
    CNT_LE) THEN
  REWRITE_TAC[GSYM MK] THEN
  SUBGOAL_THEN
   `(MK T on L p (j + 1) = MK T on L p j + (if on = 0 then 1 else 0)) /\
    (MK F on L p (j + 1) = MK F on L p j + (if on = 0 then 0 else 1))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MK; GSYM ADD1; CNT] THEN
    ASM_CASES_TAC `on = 0` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`h1:num`; `l1:num`; `h1 - (if on = 0 then 1 else 0)`;
    `l1 - (if on = 0 then 0 else 1)`; `on:num`] W63_SUB) THEN
  SUBGOAL_THEN `on = 0 ==> &0:int <= p` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN SIMP_TAC[POS; INT_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `j + 1 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp (concl th) &&
    (concl th = `j + 1 <= n ==> MK T on L p (j + 1) <= MK T on L p n` ||
     concl th = `j + 1 <= n ==> MK F on L p (j + 1) <= MK F on L p n`)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_imp (concl th) &&
    can (find_term ((=) `WSUB`)) (concl th))) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `on = 0 ==> 0 < h (p:int)` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[W63; UNIT] THEN
    MAP_EVERY UNDISCH_TAC
     [`h1 + MK T on L p j = h p + MK T on L p n`;
      `l1 + MK F on L p j = l p + MK F on L p n`;
      `MK T on L p j + (if on = 0 then 1 else 0) <= MK T on L p n`;
      `MK F on L p j + (if on = 0 then 0 else 1) <= MK F on L p n`;
      `MK T on L p n <= n`; `MK F on L p n <= n`; `n <= 64`;
      `h (p:int) + 64 < 2147483647`; `l (p:int) + 64 < 2147483647`;
      `0 < l (p:int)`] THEN
    REPEAT(POP_ASSUM(K ALL_TAC)) THEN
    ASM_CASES_TAC `on = 0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [EXPAND_TAC "D" THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`h1 - (if on = 0 then 1 else 0)`;
    `l1 - (if on = 0 then 0 else 1)`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC
   [`h1 + MK T on L p j = h p + MK T on L p n`;
    `l1 + MK F on L p j = l p + MK F on L p n`;
    `MK T on L p j + (if on = 0 then 1 else 0) <= MK T on L p n`;
    `MK F on L p j + (if on = 0 then 0 else 1) <= MK F on L p n`] THEN
  REPEAT(POP_ASSUM(K ALL_TAC)) THEN
  ASM_CASES_TAC `on = 0` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The state: n records, and the table that counts their codes.              *)
(* ------------------------------------------------------------------------- *)

let NZ = new_definition
 `NZ (z:int) = if z = &0 then 1 else 0`;;

let HIGH = new_definition
 `HIGH (E:num->num) L on z n = TOT (\j. MKS T on L z (E j)) n`;;

let LOW = new_definition
 `LOW (E:num->num) L on z n = TOT (\j. MKS F on L z (E j)) n`;;

let TABS = new_definition
 `TABS (P:int->bool) (T0:num->num) E L on n <=>
    !z. P z ==> T0 (SLOT z) = W63 (NZ z + HIGH E L on z n) (LOW E L on z n)`;;

let SUPP = new_definition
 `SUPP (P:int->bool) (E:num->num) L on n <=>
    !z. P z
        ==> (?j. j < n /\ ALL P (L (E j)) /\ ~(on (E j) = 0) /\
                 MEM z (L (E j))) /\
            (&0 < z
             ==> ?j c. j < n /\ ALL P (L (E j)) /\ on (E j) = 0 /\
                       MEM c (L (E j)) /\ abs c = z)`;;

let MKS_LE = prove
 (`!q on L z e. MKS q on L z e <= LENGTH (L e)`,
  REWRITE_TAC[MKS; MK; CNT_LE]);;

let CNT_POS = prove
 (`!P i n. i < n /\ P i ==> 0 < CNT P n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`P:num->bool`; `n:num`] CNT_ZERO) THEN
  ASM_CASES_TAC `CNT P n = 0` THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ASM_ARITH_TAC]);;

let MKS_POS = prove
 (`!on L z e.
     (~(on e = 0) /\ MEM z (L e) ==> 0 < MKS F on L z e) /\
     (!c. on e = 0 /\ MEM c (L e) /\ abs c = z ==> 0 < MKS T on L z e)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MKS; MK] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
    REWRITE_RULE[MEM_EXISTS_EL]) THEN
  MATCH_MP_TAC CNT_POS THEN EXISTS_TAC `i:num` THEN
  ASM_REWRITE_TAC[POS] THEN ASM_MESON_TAC[]);;

(* all sums are small                                                        *)

let SUMS_BOUND = prove
 (`!E L on z n.
     (!j. j < n ==> LENGTH (L ((E:num->num) j)) <= 64) /\ n <= 2999999
     ==> HIGH E L on z n <= 191999936 /\ LOW E L on z n <= 191999936`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HIGH; LOW] THEN
  MATCH_MP_TAC(ARITH_RULE
    `x <= 64 * n /\ n <= 2999999 ==> x <= 191999936`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TOT_BOUND THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `LENGTH ((L:num->int list) (E(i:num)))` THEN
  ASM_SIMP_TAC[MKS_LE]);;

let NZ_LE = prove
 (`!z. NZ z <= 1`,
  GEN_TAC THEN REWRITE_TAC[NZ] THEN COND_CASES_TAC THEN ARITH_TAC);;

(* what holds for a position in P: its fields are not zero                   *)

let SUPP_POS = prove
 (`!P E L on n z.
     SUPP P E L on n /\ P z
     ==> 0 < LOW E L on z n /\ (&0 <= z ==> 0 < NZ z + HIGH E L on z n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUPP] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:int`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`\j. MKS F on L z ((E:num->num) j)`; `0`; `j:num`; `n:num`]
      TOT_LATER) THEN
    ASM_REWRITE_TAC[LE_0; TOT; GSYM LOW] THEN
    MP_TAC(CONJUNCT1(SPECL [`on:num->num`; `L:num->int list`; `z:int`;
      `(E:num->num) j`] MKS_POS)) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z:int = &0` THENL
   [ASM_REWRITE_TAC[NZ] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < z` (ANTE_RES_THEN MP_TAC) THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `c:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`\j. MKS T on L z ((E:num->num) j)`; `0`; `k:num`; `n:num`]
    TOT_LATER) THEN
  ASM_REWRITE_TAC[LE_0; TOT; GSYM HIGH] THEN
  MP_TAC(SPEC `c:int` (CONJUNCT2(SPECL [`on:num->num`; `L:num->int list`;
    `z:int`; `(E:num->num) k`] MKS_POS))) THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* count.                                                                    *)
(* ------------------------------------------------------------------------- *)

let LISTED = new_definition
 `LISTED (A:num->num) L on n <=>
    n <= 2999999 /\
    !j. j < n ==> REC A (A (5000000 + j)) (L (A (5000000 + j)))
                                          (on (A (5000000 + j)))`;;

let WORK = new_definition
 `WORK (A:num->num) j = A (5000000 + j)`;;

let COUNT_24 = prove
 (`!A n. n <= 797162
     ==> WP (\B. QUIET 0 35065475 A B /\
                 !i. i < n ==> B (1048576 + i) = 9223372036854775808 /\
                               B (1048576 - i) = 9223372036854775808)
            (count_24 n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef count_defs "count_24"] THEN
  MP_TAC(ISPECL
   [`\(B,k). k <= n /\ QUIET 0 35065475 A B /\
             !i. i < k ==> B (1048576 + i) = 9223372036854775808 /\
                           B (1048576 - i) = 9223372036854775808`;
    `\(B:num->num,k). n - k:num`;
    `\B. QUIET 0 35065475 A B /\
         !i. i < n ==> B (1048576 + i) = 9223372036854775808 /\
                       B (1048576 - i) = 9223372036854775808`;
    `count_24_body n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN
    REWRITE_TAC[LE_0; LT; QUIET_REFL]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `k:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `k:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[sdef count_defs "count_24_body"; LT_REFL; WP; SUMP] THEN
    BETAS_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k < n:num` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[sdef count_defs "count_24_body"] THEN RUN_TAC THEN
  REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN REPEAT CONJ_TAC THENL
   [NARITH_TAC;
    REPEAT(MATCH_MP_TAC QUIET_UPD THEN CONJ_TAC THENL
      [ALL_TAC; ASM_ARITH_TAC]) THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    ASM_CASES_TAC `i:num = k` THENL
     [ASM_REWRITE_TAC[ARITH_RULE `1048576 + k = k + 1048576`] THEN
      REPEAT COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `i < k:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT(COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
    ASM_SIMP_TAC[];
    NARITH_TAC]);;

let SLOT_NUM = prove
 (`!i. i < 797162 ==> SLOT (&i) = 1048576 + i /\ SLOT (-- &i) = 1048576 - i /\
                      CODE_OK (&i) /\ CODE_OK (-- &i)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `CODE_OK (&i) /\ CODE_OK (-- &i)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CODE_OK_NEG; CODE_OK] THEN
    REWRITE_TAC[INT_OF_NUM_LE; INT_ABS_NUM] THEN ASM_ARITH_TAC;
    ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN ASM_SIMP_TAC[SLOT_INT] THEN
  SUBGOAL_THEN `i <= 1048576` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INT_OF_NUM_SUB; GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

let ABS_CASES_NUM = prove
 (`!z. ?i. i = num_of_int (abs z) /\ (z = &i \/ z = -- &i)`,
  GEN_TAC THEN EXISTS_TAC `num_of_int (abs z)` THEN REWRITE_TAC[] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN INT_ARITH_TAC);;

let HIGH_STEP = prove
 (`!E L on z j.
     (HIGH E L on z 0 = 0 /\ LOW E L on z 0 = 0) /\
     HIGH E L on z (j + 1) =
       HIGH E L on z j + MK T (on (E j)) (L (E j)) z (LENGTH (L (E j))) /\
     LOW E L on z (j + 1) =
       LOW E L on z j + MK F (on (E j)) (L (E j)) z (LENGTH (L (E j)))`,
  REWRITE_TAC[HIGH; LOW; GSYM ADD1; TOT; MKS]);;

let LISTED_AT = prove
 (`!A L on n k B j.
     LISTED A L on n /\ QUIET 0 k A B /\ k <= 35065536 /\ j < n
     ==> B (j + 5000000) = WORK A j /\
         REC B (WORK A j) (L (WORK A j)) (on (WORK A j)) /\
         j < 2999999`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LISTED; WORK] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `j + 5000000 = 5000000 + j`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[QUIET]) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    MATCH_MP_TAC REC_QUIET THEN
    MAP_EVERY EXISTS_TAC [`0`; `k:num`; `A:num->num`] THEN
    ASM_SIMP_TAC[] THEN ARITH_TAC;
    ASM_ARITH_TAC]);;

let COUNT_41 = prove
 (`!A L on n P c.
     LISTED A L on n /\ KOKP P /\
     (!z. P z ==> A (SLOT z) = W63 (NZ z) 0)
     ==> WP (\B. QUIET 0 35065490 A B /\ TABS P B (WORK A) L on n)
            (count_41 c n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef count_defs "count_41"] THEN
  MP_TAC(ISPECL
   [`\(B,j). j <= n /\ QUIET 0 35065490 A B /\ TABS P B (WORK A) L on j`;
    `\(B:num->num,j). n - j:num`;
    `\B. QUIET 0 35065490 A B /\ TABS P B (WORK A) L on n`;
    `count_41_body c n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN
    ASM_REWRITE_TAC[LE_0; QUIET_REFL; TABS; HIGH_STEP; ADD_CLAUSES]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `j:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `j:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[sdef count_defs "count_41_body"; LT_REFL; WP; SUMP] THEN
    BETAS_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `j < n:num` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`A:num->num`; `L:num->int list`; `on:num->num`; `n:num`;
    `35065490`; `B:num->num`; `j:num`] LISTED_AT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `e = WORK A j` THEN STRIP_TAC THEN
  REWRITE_TAC[sdef count_defs "count_41_body"] THEN RUN_TAC THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `e:num`; `(L:num->int list) e`;
    `(on:num->num) e`; `P:int->bool`; `\z. NZ z + HIGH (WORK A) L on z j`;
    `\z. LOW (WORK A) L on z j`; `c + 1228`] ADD_WP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN BETAS_TAC THEN X_GEN_TAC `z:int` THEN
    DISCH_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[TABS]; ALL_TAC] THEN
    MP_TAC(SPECL [`WORK A`; `L:num->int list`; `on:num->num`; `z:int`;
      `j:num`] SUMS_BOUND) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `i < n:num` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[LISTED; GSYM WORK]) THEN
      ASM_MESON_TAC[REC_FACTS]; ALL_TAC] THEN
    MP_TAC(SPEC `z:int` NZ_LE) THEN ARITH_TAC;
    DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `C:num->num` THEN STRIP_TAC THEN
  RUN_TAC THEN REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN
  REPEAT CONJ_TAC THENL
   [NARITH_TAC;
    MATCH_MP_TAC QUIET_TRANS THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065490`; `B:num->num`] THEN
    ASM_REWRITE_TAC[LE_REFL];
    ASM_REWRITE_TAC[TABS; HIGH_STEP; ADD_ASSOC];
    NARITH_TAC]);;

let W63_LIVE = prove
 (`!h l. h <= 191999937 /\ l <= 191999936
         ==> (0 < l ==> ~(WAND (W63 h l) 2147483647 = 0)) /\
             (0 < h ==> ~(WAND (W63 h l) 9223372032559808512 = 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:num`; `l:num`] W63_FACTS) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN ARITH_TAC);;

let LISTED_LENGTH = prove
 (`!A L on n. LISTED A L on n
     ==> n <= 2999999 /\ !j. j < n ==> LENGTH (L (WORK A j)) <= 64`,
  REWRITE_TAC[LISTED; GSYM WORK] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `j < n:num`)) THEN
  DISCH_THEN(MP_TAC o MATCH_MP REC_FACTS) THEN SIMP_TAC[]);;

let COUNT_63 = prove
 (`!A n nc E L on P.
     TABS P A E L on n /\ SUPP P E L on n /\ KOKP P /\ nc <= 797162 /\
     n <= 2999999 /\ (!j. j < n ==> LENGTH (L (E j)) <= 64)
     ==> WP (\B. QUIET 0 35065475 A B /\ TABS P B E L on n)
            (count_63 nc (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef count_defs "count_63"] THEN
  MP_TAC(ISPECL
   [`\(B,k). k <= nc /\ QUIET 0 35065475 A B /\ TABS P B E L on n`;
    `\(B:num->num,k). nc - k:num`;
    `\B. QUIET 0 35065475 A B /\ TABS P B E L on n`;
    `count_63_body nc`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN
    ASM_REWRITE_TAC[LE_0; QUIET_REFL]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `k:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `k:num = nc` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[sdef count_defs "count_63_body"; LT_REFL; WP; SUMP] THEN
    BETAS_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k < nc:num /\ k < 797162` STRIP_ASSUME_TAC THENL
   [NARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `k:num` SLOT_NUM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?C. count_63_body nc (B,k) = SOME (INL (C,k + 1)) /\
                    (C = UPD (UPD B (k + 1048576) 0) (1048576 - k) 0 /\
                     ~P (&k:int) \/ C = B)`
  (X_CHOOSE_THEN `C:num->num` (CONJUNCTS_THEN ASSUME_TAC)) THENL
   [REWRITE_TAC[sdef count_defs "count_63_body"] THEN
    SUBGOAL_THEN `WADD k 1048576 = k + 1048576 /\ WADD k 1 = k + 1 /\
      WSUB 1048576 k = 1048576 - k /\ k + 1048576 < 35065536 /\
      1048576 - k < 35065536` (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN
      TRY(MATCH_MP_TAC WADD_SMALL ORELSE MATCH_MP_TAC WSUB_SMALL) THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `(P:int->bool) (&k)` THENL
     [EXISTS_TAC `B:num->num` THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(P:int->bool) (-- &k)` ASSUME_TAC THENL
       [ASM_MESON_TAC[KOKP]; ALL_TAC] THEN
      SUBGOAL_THEN
       `~(WAND (B (k + 1048576)) 2147483647 = 0) /\
        ~(WAND (B (k + 1048576)) 9223372032559808512 = 0) /\
        ~(WAND (B (1048576 - k)) 2147483647 = 0)`
       (fun th -> REWRITE_TAC[th]) THEN
      FIRST_ASSUM(MP_TAC o SPEC `&k:int` o GEN_REWRITE_RULE I [TABS]) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `-- &k:int` o
        GEN_REWRITE_RULE I [TABS] o check (fun th ->
          can (find_term ((=) `B:num->num`)) (concl th) &&
          can (find_term ((=) `TABS`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ARITH_RULE `1048576 + k = k + 1048576`] THEN
      DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
      MP_TAC(SPECL [`P:int->bool`; `E:num->num`; `L:num->int list`;
        `on:num->num`; `n:num`; `&k:int`] SUPP_POS) THEN
      MP_TAC(SPECL [`P:int->bool`; `E:num->num`; `L:num->int list`;
        `on:num->num`; `n:num`; `-- &k:int`] SUPP_POS) THEN
      ASM_REWRITE_TAC[INT_POS] THEN STRIP_TAC THEN STRIP_TAC THEN
      MP_TAC(SPECL [`E:num->num`; `L:num->int list`; `on:num->num`;
        `&k:int`; `n:num`] SUMS_BOUND) THEN
      MP_TAC(SPECL [`E:num->num`; `L:num->int list`; `on:num->num`;
        `-- &k:int`; `n:num`] SUMS_BOUND) THEN
      MP_TAC(SPEC `&k:int` NZ_LE) THEN MP_TAC(SPEC `-- &k:int` NZ_LE) THEN
      ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
      MP_TAC(SPECL [`NZ (&k) + HIGH E L on (&k) n`; `LOW E L on (&k) n`]
        W63_LIVE) THEN
      MP_TAC(SPECL [`NZ (-- &k) + HIGH E L on (-- &k) n`;
        `LOW E L on (-- &k) n`] W63_LIVE) THEN
      ASM_REWRITE_TAC[] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[];
      REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
      REWRITE_TAC[injectivity "option"; injectivity "sum"; PAIR_EQ] THEN
      MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN
  CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
  CONJ_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN2 STRIP_ASSUME_TAC SUBST1_TAC) THENL
   [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC QUIET_UPD THEN CONJ_TAC THENL
      [ALL_TAC; ASM_ARITH_TAC]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `TABS P B E L on n` THEN REWRITE_TAC[TABS] THEN
  MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:int` THEN
  ASM_CASES_TAC `(P:int->bool) z` THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[UPD] THEN
  SUBGOAL_THEN `~(z:int = &k) /\ ~(z = -- &k) /\ CODE_OK z`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      DISCH_THEN SUBST_ALL_TAC THEN ASM_MESON_TAC[KOKP; INT_NEG_NEG];
      ASM_MESON_TAC[KOKP]]; ALL_TAC] THEN
  SUBGOAL_THEN `~(SLOT z = k + 1048576) /\ ~(SLOT z = 1048576 - k)`
   (fun th -> REWRITE_TAC[th]) THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
    is_eq (concl th) &&
    mem (lhand (concl th)) [`SLOT (&k)`; `SLOT (-- &k)`]))) THEN
  ASM_SIMP_TAC[SLOT_EQ]);;

let QUIET_AT = prove
 (`!w k A B p. QUIET w k A B /\ k <= p /\ w <= 2999999 /\ 35065475 <= p
               ==> B p = A p`,
  REWRITE_TAC[QUIET] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let WORK_QUIET = prove
 (`!k A B. QUIET 0 k A B ==> !j. j < 2999999 ==> WORK B j = WORK A j`,
  REWRITE_TAC[QUIET; WORK] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let LISTED_QUIET = prove
 (`!k A B L on n. LISTED A L on n /\ QUIET 0 k A B ==> LISTED B L on n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LISTED; GSYM WORK] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `j:num` o MATCH_MP WORK_QUIET) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC REC_QUIET THEN
  MAP_EVERY EXISTS_TAC [`0`; `k:num`; `A:num->num`] THEN
  ASM_SIMP_TAC[LE_0]);;

let SUMS_EXT = prove
 (`!E E' L on n. (!j. j < n ==> E j = E' j)
     ==> !z. HIGH E L on z n = HIGH E' L on z n /\
             LOW E L on z n = LOW E' L on z n`,
  REWRITE_TAC[HIGH; LOW] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC TOT_EXT THEN BETA_TAC THEN ASM_SIMP_TAC[]);;

let COUNT = prove
 (`!A L on n nc P x30 c.
     LISTED A L on n /\ KOKP P /\ nc <= 797162 /\
     SUPP P (WORK A) L on n /\ (!z. P z ==> num_of_int (abs z) < nc)
     ==> WP (\(B,v). QUIET 0 35065504 A B /\ TABS P B (WORK A) L on n)
            (count A n nc x30 c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef count_defs "count"; WP_OBIND] THEN
  ABBREV_TAC `A1 = UPD A 35065503 x30` THEN
  SUBGOAL_THEN `(A1:num->num) 35065503 = x30 /\ QUIET 0 35065504 A A1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN CONJ_TAC THENL [REWRITE_TAC[UPD]; ALL_TAC] THEN
    MATCH_MP_TAC QUIET_UPD THEN REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`A1:num->num`; `nc:num`] COUNT_24) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  ABBREV_TAC `C = UPD B 1048576 9223372041149743104` THEN
  SUBGOAL_THEN `QUIET 0 35065475 A1 C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN MATCH_MP_TAC QUIET_UPD THEN ASM_REWRITE_TAC[] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `QUIET 0 35065504 A C` ASSUME_TAC THENL
   [MATCH_MP_TAC QUIET_TRANS THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065504`; `A1:num->num`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065475`; `C:num->num`] THEN
    ASM_REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!z. P z ==> (C:num->num) (SLOT z) = W63 (NZ z) 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:int` THEN DISCH_TAC THEN
    X_CHOOSE_THEN `i:num` MP_TAC (SPEC `z:int` ABS_CASES_NUM) THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `(P:int->bool) z`) o
      check (fun th -> can (find_term ((=) `num_of_int`)) (concl th))) THEN
    DISCH_THEN(fun th -> DISCH_THEN(CONJUNCTS_THEN2
      (fun e -> ASSUME_TAC(REWRITE_RULE[SYM e] th)) ASSUME_TAC)) THEN
    MP_TAC(SPEC `i:num` SLOT_NUM) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    EXPAND_TAC "C" THEN REWRITE_TAC[UPD; W63; NZ] THEN
    ASM_CASES_TAC `i = 0` THENL
     [SUBGOAL_THEN `z:int = &0` SUBST1_TAC THENL
       [UNDISCH_TAC `z:int = &i \/ z = -- &i` THEN
        ASM_REWRITE_TAC[] THEN INT_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPEC `0` SLOT_NUM) THEN CONV_TAC NUM_REDUCE_CONV THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV;
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN
    ASM_SIMP_TAC[INT_OF_NUM_EQ; INT_NEG_EQ_0] THEN
    (COND_CASES_TAC THENL [ASM_ARITH_TAC; ARITH_TAC]); ALL_TAC] THEN
  SUBGOAL_THEN `LISTED C L on n` ASSUME_TAC THENL
   [ASM_MESON_TAC[LISTED_QUIET]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n ==> WORK C j = WORK A j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] WORK_QUIET) THEN
    EXISTS_TAC `35065504` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LISTED]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`C:num->num`; `L:num->int list`; `on:num->num`; `n:num`;
    `P:int->bool`; `c:num`] COUNT_41) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `D:num->num` THEN STRIP_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  SUBGOAL_THEN `TABS P D (WORK A) L on n` ASSUME_TAC THENL
   [UNDISCH_TAC `TABS P D (WORK C) L on n` THEN REWRITE_TAC[TABS] THEN
    MP_TAC(SPECL [`WORK C`; `WORK A`; `L:num->int list`; `on:num->num`;
      `n:num`] SUMS_EXT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
  MP_TAC(SPECL [`D:num->num`; `n:num`; `nc:num`; `WORK A`;
    `L:num->int list`; `on:num->num`; `P:int->bool`] COUNT_63) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(SPECL [`A:num->num`;
      `L:num->int list`; `on:num->num`; `n:num`] LISTED_LENGTH) THEN
    ASM_REWRITE_TAC[]; DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `F1:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(F1:num->num) 35065503 = x30` SUBST1_TAC THENL
   [MP_TAC(SPECL [`0`; `35065475`; `D:num->num`; `F1:num->num`; `35065503`]
      QUIET_AT) THEN
    MP_TAC(SPECL [`0`; `35065490`; `C:num->num`; `D:num->num`; `35065503`]
      QUIET_AT) THEN
    MP_TAC(SPECL [`0`; `35065475`; `A1:num->num`; `C:num->num`; `35065503`]
      QUIET_AT) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
    REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WP] THEN BETAS_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`0`; `35065504`; `C:num->num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`0`; `35065490`; `D:num->num`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN
  MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`0`; `35065475`; `F1:num->num`] THEN
  ASM_REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* sweep: the first i records of the n have been checked and m of them kept. *)
(* ------------------------------------------------------------------------- *)

let STATE = new_definition
 `STATE (P:int->bool) A L on n <=>
    LISTED A L on n /\ TABS P A (WORK A) L on n /\ SUPP P (WORK A) L on n`;;

let SWEPT = new_definition
 `SWEPT (P:int->bool) A B L on n i m <=>
    m <= i /\ i <= n /\ QUIET n 35065489 A B /\
    (!j. i <= j /\ j < n ==> WORK B j = WORK A j) /\
    (!j. j < m ==> ?j'. j' < n /\ WORK B j = WORK A j') /\
    (!j. j < i /\ ALL P (L (WORK A j))
         ==> ?j'. j' < m /\ WORK B j' = WORK A j) /\
    (!z. P z ==>
         ?h l. B (SLOT z) = W63 h l /\
               h + HIGH (WORK A) L on z i =
                 NZ z + HIGH (WORK B) L on z m + HIGH (WORK A) L on z n /\
               l + LOW (WORK A) L on z i =
                 LOW (WORK B) L on z m + LOW (WORK A) L on z n)`;;

let HIGH_MONO = prove
 (`!E L on z i n. i <= n ==> HIGH E L on z i <= HIGH E L on z n /\
                             LOW E L on z i <= LOW E L on z n`,
  SIMP_TAC[HIGH; LOW; TOT_MONO]);;

(* a killed record had a dead code, so not all its codes are in P; what      *)
(* supports P is among the other ones                                        *)

let SWEPT_POS = prove
 (`!P A B L on n i m z.
     SWEPT P A B L on n i m /\ SUPP P (WORK A) L on n /\ i < n /\
     ~ALL P (L (WORK A i)) /\ P z
     ==> LOW (WORK A) L on z (i + 1) <
           LOW (WORK B) L on z m + LOW (WORK A) L on z n /\
         (&0 <= z ==> HIGH (WORK A) L on z (i + 1) <
           NZ z + HIGH (WORK B) L on z m + HIGH (WORK A) L on z n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. j < n /\ ALL (P:int->bool) (L (WORK A j))
        ==> i + 1 <= j \/ ?j'. j' < m /\ WORK B j' = WORK A j`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_CASES_TAC `i + 1 <= j` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SWEPT]) THEN
    SUBGOAL_THEN `~(j:num = i)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `j < i:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`WORK A`; `L:num->int list`; `on:num->num`; `z:int`;
    `i + 1`; `n:num`] HIGH_MONO) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:int` o GEN_REWRITE_RULE I [SUPP]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)
    ASSUME_TAC) THEN
  CONJ_TAC THENL
   [MP_TAC(CONJUNCT1(SPECL [`on:num->num`; `L:num->int list`; `z:int`;
      `WORK A j`] MKS_POS)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THENL
     [MP_TAC(SPECL [`\j. MKS F on L z (WORK A j)`; `i + 1`; `j:num`; `n:num`]
        TOT_LATER) THEN ASM_REWRITE_TAC[GSYM LOW; ETA_AX] THEN ASM_ARITH_TAC;
      MP_TAC(SPECL [`\j. MKS F on L z (WORK B j)`; `0`; `j':num`; `m:num`]
        TOT_LATER) THEN
      ASM_REWRITE_TAC[GSYM LOW; ETA_AX; LE_0; TOT] THEN
      ASM_ARITH_TAC]; ALL_TAC] THEN
  DISCH_TAC THEN ASM_CASES_TAC `z:int = &0` THENL
   [REWRITE_TAC[NZ] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `HIGH (WORK A) L on z (i + 1) <= HIGH (WORK A) L on z n` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0:int < z` ASSUME_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` (X_CHOOSE_THEN `c:int`
    STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `c:int` (CONJUNCT2(SPECL [`on:num->num`; `L:num->int list`;
    `z:int`; `WORK A k`] MKS_POS))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [MP_TAC(SPECL [`\j. MKS T on L z (WORK A j)`; `i + 1`; `k:num`; `n:num`]
      TOT_LATER) THEN ASM_REWRITE_TAC[GSYM HIGH; ETA_AX] THEN ASM_ARITH_TAC;
    MP_TAC(SPECL [`\j. MKS T on L z (WORK B j)`; `0`; `j':num`; `m:num`]
      TOT_LATER) THEN
    ASM_REWRITE_TAC[GSYM HIGH; ETA_AX; LE_0; TOT] THEN ASM_ARITH_TAC]);;

(* the words that are read in one step                                       *)

let SWEPT_AT = prove
 (`!P A B L on n i m.
     SWEPT P A B L on n i m /\ LISTED A L on n /\ i < n
     ==> B (i + 5000000) = WORK A i /\ i < 2999999 /\ n <= 2999999 /\
         m < 2999999 /\
         REC B (WORK A i) (L (WORK A i)) (on (WORK A i))`,
  REWRITE_TAC[SWEPT; LISTED; GSYM WORK] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ARITH_RULE `i + 5000000 = 5000000 + i`; GSYM WORK] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL];
    ASM_ARITH_TAC; ASM_REWRITE_TAC[]; ASM_ARITH_TAC;
    MATCH_MP_TAC REC_QUIET THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `35065489`; `A:num->num`] THEN
    ASM_SIMP_TAC[]]);;

let SUMS_NEXT = prove
 (`!E E' L on m. (!j. j < m ==> E' j = E j)
     ==> !z. HIGH E' L on z (m + 1) =
               HIGH E L on z m + MKS T on L z (E' m) /\
             LOW E' L on z (m + 1) =
               LOW E L on z m + MKS F on L z (E' m)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP SUMS_EXT) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[HIGH_STEP; MKS]);;

let SWEPT_KEEP = prove
 (`!P A B C L on n i m.
     SWEPT P A B L on n i m /\ i < n /\ n <= 2999999 /\ QUIET 0 35065475 B C /\
     (!z. P z ==> C (SLOT z) = B (SLOT z)) /\ KOKP P
     ==> SWEPT P A (UPD C (m + 5000000) (WORK A i)) L on n (i + 1) (m + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SWEPT] THEN STRIP_TAC THEN
  ABBREV_TAC `D = UPD C (m + 5000000) (WORK A i)` THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WORK_QUIET) THEN
  SUBGOAL_THEN `WORK D m = WORK A i /\
                (!j. j < 2999999 /\ ~(j = m) ==> WORK D j = WORK B j) /\
                (!z. P z ==> D (SLOT z) = B (SLOT z))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[WORK; UPD] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ARITH_RULE `5000000 + m = m + 5000000`];
      REPEAT STRIP_TAC THEN COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[WORK]) THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `CODE_OK z` MP_TAC THENL
       [ASM_MESON_TAC[KOKP]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN STRIP_TAC THEN
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < m ==> WORK D j = WORK B j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_ARITH_TAC;
    EXPAND_TAC "D" THEN MATCH_MP_TAC QUIET_UPD THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MATCH_MP_TAC QUIET_TRANS THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `35065489`; `B:num->num`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065475`; `C:num->num`] THEN
    ASM_REWRITE_TAC[QUIET_REFL; LE_0] THEN ARITH_TAC;
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `WORK B j` THEN
    CONJ_TAC THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = m` THENL
     [ASM_REWRITE_TAC[] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `j < m:num` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]]];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_CASES_TAC `j:num = i` THENL
     [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[ARITH_RULE `m < m + 1`];
      SUBGOAL_THEN `j < i:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
        can (find_term ((=) `ALL (P:int->bool)`)) (concl th) &&
        is_forall (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[ARITH_RULE `k < m ==> k < m + 1`]];
    X_GEN_TAC `z:int` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`WORK B`; `WORK D`; `L:num->int list`; `on:num->num`;
      `m:num`] SUMS_NEXT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:int` o check (fun th ->
      can (find_term is_exists) (concl th) &&
      can (find_term ((=) `HIGH`)) (concl th))) THEN
    ASM_SIMP_TAC[HIGH_STEP; MKS] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let SWEPT_KILL = prove
 (`!P A B C L on n i m.
     SWEPT P A B L on n i m /\ i < n /\ n <= 2999999 /\ QUIET 0 35065476 B C /\
     ~ALL P (L (WORK A i)) /\
     (!z. P z ==> C (SLOT z) =
            W63 ((NZ z + HIGH (WORK B) L on z m + HIGH (WORK A) L on z n) -
                 HIGH (WORK A) L on z (i + 1))
                ((LOW (WORK B) L on z m + LOW (WORK A) L on z n) -
                 LOW (WORK A) L on z (i + 1)))
     ==> SWEPT P A C L on n (i + 1) m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SWEPT] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP WORK_QUIET) THEN
  SUBGOAL_THEN `!j. j < m ==> WORK C j = WORK B j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC; ASM_ARITH_TAC;
    MATCH_MP_TAC QUIET_TRANS THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `35065489`; `B:num->num`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065476`; `C:num->num`] THEN
    ASM_REWRITE_TAC[QUIET_REFL; LE_0] THEN ARITH_TAC;
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `WORK B j` THEN
    CONJ_TAC THEN
    FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC);
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(j:num = i)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `j < i:num` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      can (find_term ((=) `ALL (P:int->bool)`)) (concl th) &&
      is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:num` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `z:int` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`WORK C`; `WORK B`; `L:num->int list`; `on:num->num`;
      `m:num`] SUMS_EXT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(P:int->bool) z`)) THEN
      if can (find_term ((=) `C:num->num`)) (concl th) then ALL_TAC
      else NO_TAC) THEN
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`WORK A`; `L:num->int list`; `on:num->num`; `z:int`;
      `i + 1`; `n:num`] HIGH_MONO) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`(NZ z + HIGH (WORK B) L on z m + HIGH (WORK A) L on z n) -
       HIGH (WORK A) L on z (i + 1)`;
      `(LOW (WORK B) L on z m + LOW (WORK A) L on z n) -
       LOW (WORK A) L on z (i + 1)`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SUB_ADD THEN
    ASM_ARITH_TAC]);;

let W63_POS = prove
 (`!h l. ~(W63 h l = 0)`,
  REWRITE_TAC[W63] THEN ARITH_TAC);;

let NOT_LIVES = prove
 (`!P B L. (!z. P z ==> ~((B:num->num) (SLOT z) = 0)) /\ ~LIVES B L
           ==> ~ALL P L`,
  REWRITE_TAC[LIVES] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[TAUT `p /\ ~q ==> ~r <=> p ==> r ==> q`] THEN DISCH_TAC THEN
  MATCH_MP_TAC MONO_ALL THEN BETA_TAC THEN ASM_REWRITE_TAC[]);;

let SWEPT_LENGTHS = prove
 (`!P A B L on n i m. LISTED A L on n /\ SWEPT P A B L on n i m
     ==> (!j. j < m ==> LENGTH (L (WORK B j)) <= 64)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2
    (ASSUME_TAC o CONJUNCT2 o MATCH_MP LISTED_LENGTH) MP_TAC) THEN
  REWRITE_TAC[SWEPT] THEN ASM_MESON_TAC[]);;

(* kill needs the words as they are before it                                *)

let SWEEP_ARITH_1 = ARITH_RULE
 `h + hi = z + hm + hn /\ hi + a <= hn
  ==> h = ((z + hm + hn) - (hi + a)) + a`;;

let SWEEP_ARITH_2 = ARITH_RULE
 `l + hi = hm + hn /\ hi + a <= hn ==> l = ((hm + hn) - (hi + a)) + a`;;

let SWEEP_ARITH_3 = ARITH_RULE
 `z <= 1 /\ hm <= 191999936 /\ hn <= 191999936
  ==> ((z + hm + hn) - x) + 64 < 2147483647`;;

let SWEEP_ARITH_4 = ARITH_RULE
 `hm <= 191999936 /\ hn <= 191999936
  ==> ((hm + hn) - x) + 64 < 2147483647`;;

let SWEPT_WORDS = prove
 (`!P A B L on n i m.
     SWEPT P A B L on n i m /\ LISTED A L on n /\ SUPP P (WORK A) L on n /\
     i < n /\ ~ALL P (L (WORK A i))
     ==> !z. P z ==>
         B (SLOT z) =
           W63 (((NZ z + HIGH (WORK B) L on z m + HIGH (WORK A) L on z n) -
                 HIGH (WORK A) L on z (i + 1)) +
                MK T (on (WORK A i)) (L (WORK A i)) z
                   (LENGTH (L (WORK A i))))
               (((LOW (WORK B) L on z m + LOW (WORK A) L on z n) -
                 LOW (WORK A) L on z (i + 1)) +
                MK F (on (WORK A i)) (L (WORK A i)) z
                   (LENGTH (L (WORK A i)))) /\
         0 < (LOW (WORK B) L on z m + LOW (WORK A) L on z n) -
             LOW (WORK A) L on z (i + 1) /\
         (&0 <= z ==>
          0 < (NZ z + HIGH (WORK B) L on z m + HIGH (WORK A) L on z n) -
              HIGH (WORK A) L on z (i + 1)) /\
         ((NZ z + HIGH (WORK B) L on z m + HIGH (WORK A) L on z n) -
          HIGH (WORK A) L on z (i + 1)) + 64 < 2147483647 /\
         ((LOW (WORK B) L on z m + LOW (WORK A) L on z n) -
          LOW (WORK A) L on z (i + 1)) + 64 < 2147483647`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:int` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`P:int->bool`; `A:num->num`; `B:num->num`;
    `L:num->int list`; `on:num->num`; `n:num`; `i:num`; `m:num`; `z:int`]
    SWEPT_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`WORK A`; `L:num->int list`; `on:num->num`; `z:int`;
    `n:num`] SUMS_BOUND) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[LISTED_LENGTH]; STRIP_TAC] THEN
  MP_TAC(SPECL [`WORK B`; `L:num->int list`; `on:num->num`; `z:int`;
    `m:num`] SUMS_BOUND) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[SWEPT_LENGTHS]; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SWEPT; LISTED]) THEN ASM_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPEC `z:int` NZ_LE) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`WORK A`; `L:num->int list`; `on:num->num`; `z:int`;
    `i + 1`; `n:num`] HIGH_MONO) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  UNDISCH_TAC `SWEPT P A B L on n i m` THEN REWRITE_TAC[SWEPT] THEN
  DISCH_THEN(MP_TAC o SPEC `z:int` o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `h:num` (X_CHOOSE_THEN `l:num`
    STRIP_ASSUME_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[HIGH_STEP]) THEN
  ASM_REWRITE_TAC[HIGH_STEP] THEN REPEAT CONJ_TAC THENL
   [BINOP_TAC THENL
     [MATCH_MP_TAC SWEEP_ARITH_1; MATCH_MP_TAC SWEEP_ARITH_2] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ARITH_RULE `x < y ==> 0 < y - x`) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN MATCH_MP_TAC(ARITH_RULE `x < y ==> 0 < y - x`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SWEEP_ARITH_3 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SWEEP_ARITH_4 THEN ASM_REWRITE_TAC[]]);;

let SWEEP_29 = prove
 (`!P A L on n c.
     STATE P A L on n /\ KOKP P
     ==> WP (\(B,m). SWEPT P A B L on n n m) (sweep_29 c n (A,0,0))`,
  REWRITE_TAC[STATE] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[sdef sweep_defs "sweep_29"] THEN
  MP_TAC(ISPECL
   [`\(B,i,m). SWEPT P A B L on n i m`; `\(B:num->num,i,m:num). n - i:num`;
    `\(B,m). SWEPT P A B L on n n m`; `sweep_29_body c n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN
    UNDISCH_TAC `TABS P A (WORK A) L on n` THEN
    REWRITE_TAC[SWEPT; TABS; QUIET_REFL; LE_0; HIGH_STEP; LT; ADD_CLAUSES] THEN
    DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MP_TAC(SPEC `z:int` th)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN MESON_TAC[]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `i:num`; `m:num`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `i:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[sdef sweep_defs "sweep_29_body"; LT_REFL; WP; SUMP] THEN
    BETAS_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i < n:num` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SWEPT]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`P:int->bool`; `A:num->num`; `B:num->num`;
    `L:num->int list`; `on:num->num`; `n:num`; `i:num`; `m:num`]
    SWEPT_AT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef sweep_defs "sweep_29_body"] THEN
  SUBGOAL_THEN `WADD i 5000000 = i + 5000000 /\ WADD i 1 = i + 1 /\
    WADD m 5000000 = m + 5000000 /\ WADD m 1 = m + 1 /\
    i + 5000000 < 35065536 /\ m + 5000000 < 35065536`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC WADD_SMALL) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `WORK A i`; `(L:num->int list) (WORK A i)`;
    `(on:num->num) (WORK A i)`] CHECK) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `v:num`] THEN STRIP_TAC THEN
  BETAS_TAC THEN
  SUBGOAL_THEN `!z. P z ==> (C:num->num) (SLOT z) = B (SLOT z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `CODE_OK z` MP_TAC THENL
     [ASM_MESON_TAC[KOKP]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN
    UNDISCH_TAC `SCRATCH B C` THEN REWRITE_TAC[SCRATCH] THEN
    DISCH_THEN(MP_TAC o SPEC `SLOT z`) THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o MATCH_MP (SPECL [`0`; `35065475`; `B:num->num`;
    `C:num->num`] SCRATCH_QUIET)) THEN
  ASM_CASES_TAC `v = 0` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN
    CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    MATCH_MP_TAC SWEPT_KEEP THEN EXISTS_TAC `B:num->num` THEN
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `~ALL (P:int->bool) (L (WORK A i))` ASSUME_TAC THENL
   [MATCH_MP_TAC NOT_LIVES THEN EXISTS_TAC `B:num->num` THEN CONJ_TAC THENL
     [X_GEN_TAC `z:int` THEN DISCH_TAC THEN
      UNDISCH_TAC `SWEPT P A B L on n i m` THEN REWRITE_TAC[SWEPT] THEN
      DISCH_THEN(MP_TAC o SPEC `z:int` o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[W63_POS];
      ASM_MESON_TAC[]]; ALL_TAC] THEN
  MP_TAC(SPECL [`P:int->bool`; `A:num->num`; `B:num->num`;
    `L:num->int list`; `on:num->num`; `n:num`; `i:num`; `m:num`]
    SWEPT_WORDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`C:num->num`; `WORK A i`; `(L:num->int list) (WORK A i)`;
    `(on:num->num) (WORK A i)`; `P:int->bool`;
    `\z. (NZ z + HIGH (WORK B) L on z m + HIGH (WORK A) L on z n) -
         HIGH (WORK A) L on z (i + 1)`;
    `\z. (LOW (WORK B) L on z m + LOW (WORK A) L on z n) -
         LOW (WORK A) L on z (i + 1)`;
    `c + 4 * 466`] KILL_WP) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN MATCH_MP_TAC REC_QUIET THEN
    MAP_EVERY EXISTS_TAC [`0`; `35065475`; `B:num->num`] THEN
    ASM_REWRITE_TAC[LE_0];
    DISCH_THEN WP_USE_TAC] THEN
  MAP_EVERY X_GEN_TAC [`D:num->num`; `x:num`] THEN STRIP_TAC THEN
  BETAS_TAC THEN REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  MATCH_MP_TAC SWEPT_KILL THEN EXISTS_TAC `B:num->num` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`0`; `35065475`; `C:num->num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN ARITH_TAC);;

let SWEPT_STATE = prove
 (`!P A B L on n m.
     STATE P A L on n /\ SWEPT P A B L on n n m ==> STATE P B L on m`,
  REWRITE_TAC[STATE; SWEPT] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `n <= 2999999` ASSUME_TAC THENL
   [ASM_MESON_TAC[LISTED]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `LISTED A L on n` THEN REWRITE_TAC[LISTED; GSYM WORK] THEN
    STRIP_TAC THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `?j'. j' < n /\ WORK B j = WORK A j'`
      (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REC_QUIET THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `35065489`; `A:num->num`] THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[TABS] THEN X_GEN_TAC `z:int` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:int` o check (fun th ->
      can (find_term ((=) `HIGH`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    BINOP_TAC THEN ASM_ARITH_TAC;
    UNDISCH_TAC `SUPP P (WORK A) L on n` THEN REWRITE_TAC[SUPP] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:int` THEN
    ASM_CASES_TAC `(P:int->bool) z` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
     [ALL_TAC;
      ASM_CASES_TAC `&0:int < z` THEN ASM_REWRITE_TAC[] THEN
      ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `c:int`] THEN
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th ->
      can (find_term ((=) `ALL (P:int->bool)`)) (concl th) &&
      is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]]);;

(* the return address is outside what the state speaks of                    *)

let STATE_QUIET = prove
 (`!P A B L on n k.
     STATE P A L on n /\ QUIET 0 k A B /\ KOKP P /\
     (!z. P z ==> B (SLOT z) = A (SLOT z))
     ==> STATE P B L on n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[STATE] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j < n ==> WORK B j = WORK A j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP WORK_QUIET) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[LISTED]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[LISTED_QUIET];
    MP_TAC(SPECL [`WORK B`; `WORK A`; `L:num->int list`; `on:num->num`;
      `n:num`] SUMS_EXT) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    UNDISCH_TAC `TABS P A (WORK A) L on n` THEN
    REWRITE_TAC[TABS] THEN DISCH_TAC THEN
    X_GEN_TAC `z:int` THEN DISCH_TAC THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `SUPP P (WORK A) L on n` THEN REWRITE_TAC[SUPP] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `z:int` THEN
    ASM_CASES_TAC `(P:int->bool) z` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_AND THEN CONJ_TAC THENL
     [MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN ASM_REWRITE_TAC[]]]);;

let STATE_SAVE = prove
 (`!P A L on n p x.
     STATE P A L on n /\ KOKP P /\ 35065475 <= p /\ p < 35065536
     ==> STATE P (UPD A p x) L on n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC STATE_QUIET THEN
  MAP_EVERY EXISTS_TAC [`A:num->num`; `35065536`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC QUIET_UPD THEN ASM_REWRITE_TAC[QUIET_REFL]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[UPD] THEN
  SUBGOAL_THEN `CODE_OK z` MP_TAC THENL
   [ASM_MESON_TAC[KOKP]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP SLOT_BOUNDS) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let SWEEP = prove
 (`!P A L on n x30 c.
     STATE P A L on n /\ KOKP P
     ==> WP (\(B,m). STATE P B L on m /\ m <= n /\ QUIET n 35065490 A B)
            (sweep A n x30 c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef sweep_defs "sweep"; WP_OBIND] THEN
  ABBREV_TAC `A1 = UPD A 35065489 x30` THEN
  SUBGOAL_THEN `(A1:num->num) 35065489 = x30 /\ QUIET n 35065490 A A1 /\
                STATE P A1 L on n`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[UPD];
      MATCH_MP_TAC QUIET_UPD THEN REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC;
      MATCH_MP_TAC STATE_SAVE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:int->bool`; `A1:num->num`; `L:num->int list`;
    `on:num->num`; `n:num`; `c:num`] SWEEP_29) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `m:num`] THEN DISCH_TAC THEN
  BETAS_TAC THEN
  SUBGOAL_THEN `STATE P B L on m` ASSUME_TAC THENL
   [MATCH_MP_TAC SWEPT_STATE THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `m <= n /\ QUIET n 35065489 A1 B /\ n <= 2999999`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[SWEPT; STATE; LISTED]) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) 35065489 = x30` SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `35065489`; `A1:num->num`; `B:num->num`;
      `35065489`] QUIET_AT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[WP] THEN BETAS_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `35065490`; `A1:num->num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `35065489`; `B:num->num`] THEN
  ASM_REWRITE_TAC[QUIET_REFL; LE_REFL] THEN ARITH_TAC);;

let REDUCE_18 = prove
 (`!P A L on m n c.
     STATE P A L on m /\ KOKP P /\ m <= n
     ==> WP (\(B,k). STATE P B L on k /\ k <= n /\ QUIET n 35065490 A B)
            (reduce_18 c (A,m,n))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef reduce_defs "reduce_18"] THEN
  MP_TAC(ISPECL
   [`\(B,i,k). i <= k /\ k <= n /\ STATE P B L on i /\ QUIET n 35065490 A B`;
    `\(B:num->num,i:num,k:num). k`;
    `\(B,k). STATE P B L on k /\ k <= n /\ QUIET n 35065490 A B`;
    `reduce_18_body c`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN BETAS_TAC THEN
    ASM_REWRITE_TAC[LE_REFL; QUIET_REFL]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `i:num`; `k:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef reduce_defs "reduce_18_body"] THEN
  ASM_CASES_TAC `i < k:num` THENL
   [ALL_TAC;
    SUBGOAL_THEN `i:num = k` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[LT_REFL; WP; SUMP] THEN BETAS_TAC THEN
    ASM_REWRITE_TAC[]] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`P:int->bool`; `B:num->num`; `L:num->int list`;
    `on:num->num`; `i:num`; `c + 4 * 490`; `c:num`] SWEEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `j:num`] THEN STRIP_TAC THEN
  BETAS_TAC THEN REWRITE_TAC[WP; SUMP] THEN BETAS_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `35065490`; `B:num->num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`i:num`; `35065490`; `C:num->num`] THEN
  ASM_REWRITE_TAC[QUIET_REFL; LE_REFL] THEN ASM_ARITH_TAC);;

let REDUCE = prove
 (`!P A L on n x30 c.
     STATE P A L on n /\ KOKP P
     ==> WP (\(B,k). STATE P B L on k /\ k <= n /\ QUIET n 35065504 A B)
            (reduce A n x30 c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef reduce_defs "reduce"; WP_OBIND] THEN
  ABBREV_TAC `A1 = UPD A 35065503 x30` THEN
  SUBGOAL_THEN `(A1:num->num) 35065503 = x30 /\ QUIET n 35065504 A A1 /\
                STATE P A1 L on n /\ n <= 2999999`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[UPD];
      MATCH_MP_TAC QUIET_UPD THEN REWRITE_TAC[QUIET_REFL] THEN ARITH_TAC;
      MATCH_MP_TAC STATE_SAVE THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_MESON_TAC[STATE; LISTED]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:int->bool`; `A1:num->num`; `L:num->int list`;
    `on:num->num`; `n:num`; `c + 4 * 484`; `c:num`] SWEEP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `m:num`] THEN STRIP_TAC THEN
  BETAS_TAC THEN REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`P:int->bool`; `B:num->num`; `L:num->int list`;
    `on:num->num`; `m:num`; `n:num`; `c:num`] REDUCE_18) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `k:num`] THEN STRIP_TAC THEN
  BETAS_TAC THEN
  SUBGOAL_THEN `QUIET n 35065490 A1 C` ASSUME_TAC THENL
   [MATCH_MP_TAC QUIET_TRANS THEN
    MAP_EVERY EXISTS_TAC [`n:num`; `35065490`; `B:num->num`] THEN
    ASM_REWRITE_TAC[LE_REFL]; ALL_TAC] THEN
  SUBGOAL_THEN `(C:num->num) 35065503 = x30` SUBST1_TAC THENL
   [MP_TAC(SPECL [`n:num`; `35065490`; `A1:num->num`; `C:num->num`;
      `35065503`] QUIET_AT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[WP] THEN BETAS_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `35065504`; `A1:num->num`] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN MATCH_MP_TAC QUIET_TRANS THEN
  MAP_EVERY EXISTS_TAC [`n:num`; `35065490`; `C:num->num`] THEN
  ASM_REWRITE_TAC[QUIET_REFL; LE_REFL] THEN ARITH_TAC);;
