(* ========================================================================= *)
(* The program for (4.4): symmetry, that compares an axle with the axles on  *)
(* the stack.                                                                *)
(* ========================================================================= *)

needs "rsst_charge.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* symmetry: the set M is at 204400.                                         *)
(* ------------------------------------------------------------------------- *)

let SYMMETRY_14 = prove
 (`!A n. n < 12
         ==> WP (\B. (!i. ~(204400 <= i /\ i < 204432) ==> B i = A i) /\
                     !i. i < 2 * n ==> B (204400 + i) < 256)
                (cw_symmetry_14 n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef symmetry_defs "cw_symmetry_14"] THEN
  SUBGOAL_THEN `WMUL n 2 = 2 * n` ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,p). p <= 2 * n /\
        (!i. ~(204400 <= i /\ i < 204432) ==> B i = A i) /\
        !i. i < p ==> B (204400 + i) < 256`;
    `\(B:num->num,p). 2 * n - p`;
    `\B. (!i. ~(204400 <= i /\ i < 204432) ==> B i = A i) /\
         !i. i < 2 * n ==> (B:num->num) (204400 + i) < 256`;
    `cw_symmetry_14_body n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             REWRITE_TAC[LE_0; CONJUNCT1 LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `p:num`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[sdef symmetry_defs "cw_symmetry_14_body"] THEN
  ASM_CASES_TAC `p < 2 * n` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC] THEN
  SUBGOAL_THEN
   `WADD p 204400 = 204400 + p /\ 204400 + p < 345536 /\ WADD p 1 = p + 1`
   (fun th -> ASM_REWRITE_TAC[th; WP; SUMP]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `p < 2 * n` THEN ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    COND_CASES_TAC THEN REWRITE_TAC[ARITH] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    UNDISCH_TAC `p < 2 * n` THEN ARITH_TAC]);;

let SYMMETRY_30 = prove
 (`!A n c0 t0.
     (!i. i < 2 * n ==> A (204400 + i) < 256) /\ c0 + t0 <= 160000
     ==> WP (\B. (!i. ~(204400 <= i /\ i < 204432) ==> B i = A i) /\
                 !i. i < 2 * n ==> B (204400 + i) < 256)
            (cw_symmetry_30 (A,c0,t0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef symmetry_defs "cw_symmetry_30"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,c1,t). c1 + t <= 160000 /\
        (!i. ~(204400 <= i /\ i < 204432) ==> B i = A i) /\
        !i. i < 2 * n ==> B (204400 + i) < 256`;
    `\(B:num->num,c1:num,t:num). t`;
    `\B. (!i. ~(204400 <= i /\ i < 204432) ==> B i = A i) /\
         !i. i < 2 * n ==> (B:num->num) (204400 + i) < 256`;
    `cw_symmetry_30_body`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `c1:num`; `t:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef symmetry_defs "cw_symmetry_30_body"] THEN
  ASM_CASES_TAC `t = 0` THENL [ASM_REWRITE_TAC[WP; SUMP]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `p = WAND (B (c1:num) DIV 256) 31` THEN
  SUBGOAL_THEN `p < 32` ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[WAND_MASKS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `WADD p 204400 = 204400 + p /\ 204400 + p < 345536 /\ c1 < 345536 /\
    WADD c1 1 = c1 + 1 /\ WSUB t 1 = t - 1`
   (fun th -> ASM_REWRITE_TAC[th; WP; SUMP]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`c1 + t <= 160000`; `~(t = 0)`] THEN ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[WAND_255; MOD_LT_EQ; ARITH_EQ];
    UNDISCH_TAC `~(t = 0)` THEN ARITH_TAC]);;

let WMOD_THM = prove
 (`!z n. ~(n = 0) /\ z < 1000 /\ n < 12
         ==> WSUB z (WMUL (if n = 0 then 0 else z DIV n) n) = z MOD n /\
             WMUL (if n = 0 then 0 else z DIV n) n = z DIV n * n /\
             (if n = 0 then 0 else z DIV n) = z DIV n /\
             z DIV n * n <= z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`z:num`; `n:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `m = z MOD n` THEN ABBREV_TAC `q = z DIV n * n` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `q <= z:num /\ z - q = m:num` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `z = q + m:num` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `z = q + m:num`)) THEN
  SUBGOAL_THEN `WMUL (z DIV n) n = q` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC WMUL_SMALL THEN
    ASM_REWRITE_TAC[] THEN
    MAP_EVERY UNDISCH_TAC [`q <= z:num`; `z < 1000`] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SUBST1_TAC(SYM(ASSUME `z - q = m:num`)) THEN
  MATCH_MP_TAC WSUB_SMALL THEN
  MAP_EVERY UNDISCH_TAC [`q <= z:num`; `z < 1000`] THEN ARITH_TAC);;

(* the check that the axle at e is in M *)

let SYMMETRY_71 = prove
 (`!A n e x y.
     5 <= n /\ n < 12 /\ e < 300000 /\ x < 16
     ==> WP (SUMP (\u:1. !i. i < 2 * n
                    ==> WAND (A (e + MOVED n x y i))
                             (WSUB 255 (A (204400 + i))) = 0)
                  (\u:1. T))
            (cw_symmetry_71 A n e x y 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef symmetry_defs "cw_symmetry_71"] THEN
  SUBGOAL_THEN `WMUL n 2 = 2 * n` ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\p. p <= 2 * n /\
         !i. i < p ==> WAND (A (e + MOVED n x y i))
                            (WSUB 255 (A (204400 + i))) = 0`;
    `\p. 2 * n - p`;
    `SUMP (\u:1. !i. i < 2 * n
                    ==> WAND (A (e + MOVED n x y i))
                             (WSUB 255 (A (204400 + i))) = 0)
          (\u:1. T)`;
    `cw_symmetry_71_body A n e x y`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             REWRITE_TAC[LE_0; CONJUNCT1 LT]] THEN
  X_GEN_TAC `p:num` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[sdef symmetry_defs "cw_symmetry_71_body"] THEN
  ASM_CASES_TAC `p < 2 * n` THENL
   [ALL_TAC;
    SUBGOAL_THEN `p = 2 * n` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[WP; SUMP; LT_REFL]]] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `~(n = 0) /\ p < 1000` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`p:num`; `n:num`] WMOD_THM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `p MOD n < n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
  SUBGOAL_THEN `p DIV n <= 1` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `a <= 1 <=> a < 2`] THEN
    ASM_SIMP_TAC[RDIV_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THEN
  SUBGOAL_THEN
   `!z. z = (if y = 0 then x + p MOD n
             else x + 2 * n - p MOD n - p DIV n)
        ==> WP (SUMP (\w. (w <= 2 * n /\
                     !i. i < w ==> WAND (A (e + MOVED n x y i))
                            (WSUB 255 (A (204400 + i))) = 0) /\
                     2 * n - w < 2 * n - p)
              (SUMP (\u:1. !i. i < 2 * n
                    ==> WAND (A (e + MOVED n x y i))
                             (WSUB 255 (A (204400 + i))) = 0)
                 (\u:1. T)))
        (cw_symmetry_56 A n e p
           (WSUB z (WMUL (if n = 0 then 0 else z DIV n) n)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `z < 1000` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `WSUB z (WMUL (if n = 0 then 0 else z DIV n) n) = z MOD n`
    SUBST1_TAC THENL [ASM_MESON_TAC[WMOD_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `p DIV n * n + z MOD n = MOVED n x y p` ASSUME_TAC THENL
     [REWRITE_TAC[MOVED; EQ_ADD_LCANCEL] THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`n:num`; `x:num`; `y:num`; `p:num`] MOVED_LT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    REWRITE_TAC[sdef symmetry_defs "cw_symmetry_56"] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN
     `WADD (WADD e (WMUL (if n = 0 then 0 else p DIV n) n)) (z MOD n) =
      e + MOVED n x y p /\ e + MOVED n x y p < 345536 /\
      WADD p 204400 = 204400 + p /\ 204400 + p < 345536 /\ WADD p 1 = p + 1`
     (fun th -> REWRITE_TAC[th]) THENL
     [SUBGOAL_THEN `WMUL (if n = 0 then 0 else p DIV n) n = p DIV n * n`
      SUBST1_TAC THENL [ASM_MESON_TAC[WMOD_THM]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        rand(concl th) = `MOVED n x y p`)) THEN
      ABBREV_TAC `a = p DIV n * n` THEN ABBREV_TAC `b = z MOD n` THEN
      SUBGOAL_THEN `b < 12` ASSUME_TAC THENL
       [EXPAND_TAC "b" THEN MATCH_MP_TAC LT_TRANS THEN
        EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[MOD_LT_EQ]; ALL_TAC] THEN
      MAP_EVERY UNDISCH_TAC [`b < 12`; `a <= p:num`; `p < 1000`;
        `e < 300000`] THEN POP_ASSUM_LIST(K ALL_TAC) THEN
      REPEAT DISCH_TAC THEN CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `p < 2 * n` THEN ARITH_TAC;
      REPEAT STRIP_TAC THEN ASM_CASES_TAC `i:num = p` THENL
       [ASM_REWRITE_TAC[];
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
      UNDISCH_TAC `p < 2 * n` THEN ARITH_TAC]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC WADD_SMALL THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `a = p DIV n` THEN ABBREV_TAC `b = p MOD n` THEN
    MAP_EVERY UNDISCH_TAC [`b < n:num`; `a <= 1`; `n < 12`; `x < 16`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN
    CONV_ASM W_CONV THEN ASM_ARITH_TAC]);;

(* the check that M is disjoint from all axles on the stack *)

let APART = new_definition
 `APART (A:num->num) n a <=>
    ?i. i < 2 * n /\ WAND (A (a + i)) (A (204400 + i)) = 0`;;

let SYMMETRY_88 = prove
 (`!A n a. n < 12 /\ a < 300000
     ==> WP (\r. ~(r = 0) ==> APART A n a) (cw_symmetry_88 A n a (0,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef symmetry_defs "cw_symmetry_88"] THEN
  SUBGOAL_THEN `WMUL n 2 = 2 * n` ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(p:num,r:num). p <= 2 * n /\ (~(r = 0) ==> APART A n a)`;
    `\(p:num,r:num). 2 * n - p`;
    `\r. ~(r = 0) ==> APART A n a`;
    `cw_symmetry_88_body A n a`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LE_0]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `r:num`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[sdef symmetry_defs "cw_symmetry_88_body"] THEN
  ASM_CASES_TAC `p < 2 * n` THENL
   [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP]] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `WADD p 204400 = 204400 + p /\ 204400 + p < 345536 /\ WADD p 1 = p + 1 /\
    WADD a p = a + p /\ a + p < 345536`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP] THENL
   [REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `p < 2 * n` THEN ARITH_TAC;
      DISCH_TAC THEN REWRITE_TAC[APART] THEN ASM_MESON_TAC[];
      UNDISCH_TAC `p < 2 * n` THEN ARITH_TAC];
    UNDISCH_TAC `p < 2 * n` THEN ARITH_TAC]);;

let SYMMETRY_96 = prove
 (`!A n K. n < 12 /\ K < 1000
     ==> WP (\r. ~(r = 0) ==>
                 !k. 1 <= k /\ k <= K ==> APART A n (209936 + 64 * k))
            (cw_symmetry_96 A n (209936 + 64 * K) 210000)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef symmetry_defs "cw_symmetry_96"] THEN
  MP_TAC(ISPECL
   [`\a. ?j. a = 210000 + 64 * j /\ j <= K /\
             !k. 1 <= k /\ k <= j ==> APART A n (209936 + 64 * k)`;
    `\a. (210000 + 64 * K + 64) - a`;
    `\r. ~(r = 0) ==>
         !k. 1 <= k /\ k <= K ==> APART A n (209936 + 64 * k)`;
    `cw_symmetry_96_body A n (209936 + 64 * K)`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
    REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES; LE_0] THEN ARITH_TAC] THEN
  X_GEN_TAC `a:num` THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[sdef symmetry_defs "cw_symmetry_96_body"] THEN
  SUBGOAL_THEN `(a = WADD (209936 + 64 * K) 64) <=> (j:num = K)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `WADD (209936 + 64 * K) 64 = 210000 + 64 * K` SUBST1_TAC THENL
     [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `j:num = K` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[WP; SUMP] THEN
    DISCH_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ASM_REWRITE_TAC[WP_OBIND]] THEN
  MP_TAC(SPECL [`A:num->num`; `n:num`; `210000 + 64 * j`] SYMMETRY_88) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN WP_USE_TAC] THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[WP; SUMP] THEN
  SUBGOAL_THEN `WADD (210000 + 64 * j) 64 = 210000 + 64 * (j + 1)`
  SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `j + 1` THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN ASM_CASES_TAC `k = j + 1` THENL
     [ASM_REWRITE_TAC[ARITH_RULE
        `209936 + 64 * (j + 1) = 210000 + 64 * j`] THEN ASM_MESON_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ASM_ARITH_TAC]);;

(* why it is right: turned or reflected, a wheel that fits e fits M *)

let SYMMETRY_SETTLED = prove
 (`!A B n K S (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool) x y.
     COVERED A n 209936 K S OK /\ n < 12 /\ 5 <= n /\
     (!i. i < 200000 \/ 204432 <= i ==> B i = A i) /\
     (!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v. WHEEL_AT G w v n
           ==> FITTED G w v n S) /\
     (!G w v. OK G w v ==> SETTLED G w) /\
     (!i. i < 2 * n ==> B (204400 + i) < 256) /\
     (!i. i < 2 * n ==> WAND (B (209936 + 64 * K + MOVED n x y i))
                             (WSUB 255 (B (204400 + i))) = 0) /\
     (!k. 1 <= k /\ k <= K ==> APART B n (209936 + 64 * k))
     ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                 WHEEL_AT G w v n /\
                 FITTED G w v n (\p. A (209936 + 64 * K + p))
                 ==> SETTLED G w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [wG; `w:A`; `v:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `x:num`; `y:num`] MOVED_PV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN
    `H:(A->bool)#(A->A->bool)#(A->A->A)` (X_CHOOSE_THEN `v':A`
      STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `w:A`;
    `v':A`] o GEN_REWRITE_RULE I [COVERED]) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
    is_forall(concl th) && can (find_term ((=) `APART`)) (concl th))) THEN
  ASM_REWRITE_TAC[APART] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `j = CLASS (DEG H (PV H (w:A) v' n i)) - 1` THEN
  SUBGOAL_THEN `j < 8 /\ j < 64` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "j" THEN
    MP_TAC(ISPECL [`H:(A->bool)#(A->A->bool)#(A->A->A)`; `w:A`; `v':A`;
      `n:num`; `i:num`] PV_VERT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `x:num`; `y:num`; `i:num`] MOVED_LT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  SUBGOAL_THEN `i <= 5 * n /\ MOVED n x y i <= 5 * n` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`i < 2 * n`; `MOVED n x y i < 2 * n`] THEN
    ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `BITAT (B (209936 + 64 * k + i)) j` ASSUME_TAC THENL
   [SUBGOAL_THEN `(B:num->num) (209936 + 64 * k + i) = A (209936 + 64 * k + i)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o GEN_REWRITE_RULE I [FITTED] o
      check (fun th -> can (find_term ((=) `k:num`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "FITTED"
          with _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `BITAT (B (209936 + 64 * K + MOVED n x y i)) j`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(B:num->num) (209936 + 64 * K + MOVED n x y i) =
                  A (209936 + 64 * K + MOVED n x y i)`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `MOVED n x y i` o
      GEN_REWRITE_RULE I [FITTED] o
      check (fun th -> can (find_term ((=) `K:num`)) (concl th) &&
        can (find_term (fun t -> try fst(dest_const t) = "FITTED"
          with _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term (fun t ->
        try fst(dest_const t) = "PV" with _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `BITAT (B (204400 + i)) j` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th ->
      is_forall(concl th) && can (find_term ((=) `WSUB`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\s. BITAT s j`) THEN
    ASM_SIMP_TAC[BITAT_WAND; BITAT_255; BITAT_0]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\s. BITAT s j` o check (fun th ->
    is_eq(concl th) && can (find_term ((=) `WAND`)) (concl th))) THEN
  ASM_SIMP_TAC[BITAT_WAND; BITAT_0; GSYM ADD_ASSOC]);;

let SYMMETRY_WP = prove
 (`!A n K S (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool) c0 t.
     A 204500 = n /\ 5 <= n /\ n < 12 /\ 1 <= K /\ K < 1000 /\
     c0 + t DIV 32 <= 160000 /\ COVERED A n 209936 K S OK /\
     (!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v. WHEEL_AT G w v n
           ==> FITTED G w v n S) /\
     (!G w v. OK G w v ==> SETTLED G w)
     ==> WP (\(B,r). (!i. ~(204400 <= i /\ i < 204432) ==> B i = A i) /\
                     (~(r = 0)
                      ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                            WHEEL_AT G w v n /\
                            FITTED G w v n (\p. A (209936 + 64 * K + p))
                            ==> SETTLED G w))
            (cw_symmetry A c0 (209936 + 64 * K) t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef symmetry_defs "cw_symmetry"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `n:num`] SYMMETRY_14) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `B1:num->num` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B1:num->num`; `n:num`; `c0:num`; `t DIV 32`]
    SYMMETRY_30) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ~(204400 <= i /\ i < 204432) ==> (B:num->num) i = A i`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `x = WAND t 15` THEN ABBREV_TAC `y = WAND (t DIV 16) 1` THEN
  MP_TAC(SPECL [`B:num->num`; `n:num`; `209936 + 64 * K`; `x:num`; `y:num`]
    SYMMETRY_71) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "x" THEN ASM_REWRITE_TAC[WAND_MASKS] THEN
    UNDISCH_TAC `K < 1000` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC THEN
  REWRITE_TAC[SUMP; SUMCASE] THENL
   [DISCH_TAC; ASM_REWRITE_TAC[WP]] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `n:num`; `K:num`] SYMMETRY_96) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN ASM_REWRITE_TAC[WP] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`A:num->num`; `B:num->num`; `n:num`; `K:num`; `S:num->num`;
    `OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool`; `x:num`; `y:num`]
    SYMMETRY_SETTLED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      FIRST_X_ASSUM(fun th -> if can (find_term ((=) `WSUB`)) (concl th)
        then ACCEPT_TAC(REWRITE_RULE[GSYM ADD_ASSOC] th) else NO_TAC);
      FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[FORALL_PAIR_THM]]);;

type_invention_error := false;;
