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
