(* ========================================================================= *)
(* The program for (4.4): cases, the case distinction with a stack of axles, *)
(* and main: if it returns 0 then every hub is SETTLED (ALL_SETTLED).        *)
(* ========================================================================= *)

needs "rsst_symmetry.ml";;

type_invention_error := true;;

(* what is shown for every wheel; with 12 spokes the sum over the turned     *)
(* wheels follows at the end                                                 *)

let WHEEL_OK = new_definition
 `WHEEL_OK n (G:(A->bool)#(A->A->bool)#(A->A->A)) w v <=>
    SETTLED G w \/ n = 12 /\ CAPPED G w v 12 32 1005`;;

let SPARED = new_definition
 `SPARED (A:num->num) (B:num->num) <=>
    !i. i < 200000 \/ i = 345502 \/ 345520 < i ==> B i = A i`;;

let SPARED_TRANS = prove
 (`!A B C. SPARED A B /\ SPARED B C ==> SPARED A C`,
  REWRITE_TAC[SPARED] THEN MESON_TAC[]);;

(* the first axle: all degrees, but the hub has n spokes *)

let ALL_FIT = new_definition
 `ALL_FIT n = \p. if p < 5 * n then 255 else WSHL 1 (WSUB n 5)`;;

let ALL_FIT_FITTED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n.
     WHEEL_AT G w v n /\ n <= 12 ==> FITTED G w v n (ALL_FIT n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FITTED; ALL_FIT] THEN
  X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `p:num`] PV_VERT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN COND_CASES_TAC THENL
   [ABBREV_TAC `k = CLASS (DEG G (PV G (w:A) v n p)) - 1` THEN
    SUBGOAL_THEN `k < 8` ASSUME_TAC THENL
     [EXPAND_TAC "k" THEN UNDISCH_TAC
       `CLASS (DEG G (PV G (w:A) v n p)) <= 8` THEN
      UNDISCH_TAC `1 <= CLASS (DEG G (PV G (w:A) v n p))` THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ARITH] THEN
    MP_TAC(SPECL [`0`; `k:num`] BITAT_255) THEN
    ASM_REWRITE_TAC[BITAT_0; ARITH] THEN
    SIMP_TAC[WSUB_SMALL; ARITH; LE_0; SUB_0]; ALL_TAC] THEN
  SUBGOAL_THEN `p = 5 * n` SUBST_ALL_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[PV_HUB]] THEN
  SUBGOAL_THEN `CLASS (DEG G (w:A)) - 1 = n - 5 /\ 5 <= n`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN
    REWRITE_TAC[CLASS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[ARITH_RULE `n < 12 ==> ~(12 <= n)`] THEN
    REWRITE_TAC[ARITH] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `WSUB n 5 = n - 5` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n - 5 < 8` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`n - 5`,`k:num`) THEN
  CONV_TAC EXPAND_CASES_CONV THEN REWRITE_TAC[WSHL; BITAT] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let CASES_20 = prove
 (`!A n. n <= 12
         ==> WP (\B. (!i. ~(210000 <= i /\ i < 210000 + 5 * n)
                          ==> B i = A i) /\
                     !i. i < 5 * n ==> B (210000 + i) = 255)
                (cw_cases_20 n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef cases_defs "cw_cases_20"] THEN
  SUBGOAL_THEN `WADD n (WMUL n 4) = 5 * n` ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,p). p <= 5 * n /\
        (!i. ~(210000 <= i /\ i < 210000 + 5 * n) ==> B i = A i) /\
        !i. i < p ==> B (210000 + i) = 255`;
    `\(B:num->num,p). 5 * n - p`;
    `\B. (!i. ~(210000 <= i /\ i < 210000 + 5 * n) ==> B i = A i) /\
         !i. i < 5 * n ==> (B:num->num) (210000 + i) = 255`;
    `cw_cases_20_body n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
             REWRITE_TAC[LE_0; CONJUNCT1 LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `p:num`] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[sdef cases_defs "cw_cases_20_body"] THEN
  ASM_CASES_TAC `p < 5 * n` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC] THEN
  SUBGOAL_THEN
   `WADD p 210000 = 210000 + p /\ 210000 + p < 345536 /\ WADD p 1 = p + 1`
   (fun th -> ASM_REWRITE_TAC[th; WP; SUMP]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `p < 5 * n` THEN ARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    UNDISCH_TAC `p < 5 * n` THEN ARITH_TAC]);;

(* the stack *)

let PILED = new_definition
 `PILED A rs1 rs2 n
     (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool) (B,e,c1,n') <=>
    n' = n /\ c1 <= 160000 /\ STANDING B n rs1 rs2 /\ SPARED A B /\
    ?K. e = 209936 + 64 * K /\ K <= 480 /\
        COVERED B n 209936 K (ALL_FIT n) OK`;;

let OUTCOME = new_definition
 `OUTCOME A rs1 rs2 n
     (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool) =
    SUMP (\B. SPARED A B) (SUMP (\B. SPARED A B)
     (\(B,c1:num). SPARED A B /\ STANDING B n rs1 rs2 /\ c1 <= 160000 /\
                   !G w v. WHEEL_AT G w v n ==> OK G w v))`;;

let COUNTS_SPARED = prove
 (`!A B n rs1 rs2.
     STANDING A n rs1 rs2 /\
     (!i. i < 204400 \/ 204432 <= i /\ i < 345503 \/ 345520 < i
          ==> B i = A i)
     ==> STANDING B n rs1 rs2 /\ SPARED A B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC COUNTS_STANDING THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SPARED]] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

(* a line that splits an axle *)


let STANDING_HIGH = prove
 (`!A B n rs1 rs2.
     STANDING A n rs1 rs2 /\ (!i. i < 204503 ==> B i = A i)
     ==> STANDING B n rs1 rs2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC STANDING_SAME THEN
  EXISTS_TAC `A:num->num` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [STANDING]) THEN
  REWRITE_TAC[SLOTS_64] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `s < 32 ==> 204100 + s < 204503`;
               ARITH_RULE `s < 64 ==> 204200 + s < 204503`] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let WP_FROM th =
  MATCH_MP_TAC WP_MONO THEN EXISTS_TAC (rand(rator(concl th))) THEN
  CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC];;

(* a line that splits an axle *)

let ROUND_SPLIT = prove
 (`!A rs1 rs2 n (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)
    B e c1 p s.
     PILED A rs1 rs2 n OK (B,e,c1,n) /\ ~(e = 209936) /\ e < 240001 /\
     c1 <= 150000 /\ s < 256
     ==> WP (\(D,r). PILED A rs1 rs2 n OK (D,WSUB (WADD e 128) 64,c1 + 1,n))
            (cw_halve B e p s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PILED] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= K /\ K <= 469` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n <= 12` ASSUME_TAC THENL
   [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:num->num`; `e:num`; `p:num`; `s:num`] HALVE_WP) THEN
  ANTS_TAC THENL [UNDISCH_TAC `e < 240001` THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_FROM THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`D:num->num`; `r:num`] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 210000 \/ 345419 < i ==> (D:num->num) i = B i`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    MATCH_MP_TAC STANDING_HIGH THEN EXISTS_TAC `B:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC SPARED_TRANS THEN EXISTS_TAC `B:num->num` THEN
    ASM_REWRITE_TAC[SPARED] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    EXISTS_TAC `K + 1` THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_ASM W_CONV THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC;
      MATCH_MP_TAC COVERED_SPLIT THEN
      MAP_EVERY EXISTS_TAC [`B:num->num`; `p:num`; `s:num`; `e:num`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      ASM_ARITH_TAC]]);;

(* the top axle is done: it goes from the stack *)

let PILED_POP = prove
 (`!A rs1 rs2 n (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)
    B D e c1 t.
     PILED A rs1 rs2 n OK (B,e,c1,n) /\ ~(e = 209936) /\ e < 240001 /\
     c1 <= 150000 /\ t <= 1000 /\ STANDING D n rs1 rs2 /\ SPARED B D /\
     (!i. 204432 <= i /\ i < e + 64 ==> D i = B i) /\
     (!G w v. WHEEL_AT G w v n /\ FITTED G w v n (\p. B (e + p))
              ==> OK G w v)
     ==> PILED A rs1 rs2 n OK (D,WSUB e 64,WADD (WADD c1 1) t,n) /\
         160000 - WADD (WADD c1 1) t < 160000 - c1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PILED] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= K` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n <= 12` ASSUME_TAC THENL
   [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
  SUBGOAL_THEN `WADD (WADD c1 1) t = c1 + 1 + t` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_MESON_TAC[SPARED_TRANS];
    ALL_TAC; ASM_ARITH_TAC] THEN
  SUBGOAL_THEN `K = (K - 1) + 1` MP_TAC THENL
   [UNDISCH_TAC `1 <= K` THEN ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `L = K - 1` THEN DISCH_THEN SUBST_ALL_TAC THEN
  EXISTS_TAC `L:num` THEN REPEAT CONJ_TAC THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC COVERED_SAME THEN EXISTS_TAC `B:num->num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC COVERED_POP THEN ASM_REWRITE_TAC[ADD_ASSOC] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> try fst(dest_const t) = "FITTED"
        with _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

let TWO_KINDS = prove
 (`~(2 = 1) /\ ~(3 = 1) /\ ~(3 = 2) /\ ~(2 = 3) /\ ~(1 = 0)`,
  CONV_TAC NUM_REDUCE_CONV);;

(* one line *)

let CASES_ROUND = prove
 (`!A rs1 rs2 n b c B e c1.
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS /\
     PILED A rs1 rs2 n
       (WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool) (B,e,c1,n)
     ==> WP (SUMP (\(B',e',c',n').
                     PILED A rs1 rs2 n
             (WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)
                       (B',e',c',n') /\
                     160000 - c' < 160000 - c1)
                  (OUTCOME A rs1 rs2 n
             (WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)))
            (cw_cases_102_body b c (B,e,c1,n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `SPARED A B /\ STANDING B n rs1 rs2 /\ c1 <= 160000`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PILED]) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `n <= 12 /\ 5 <= n /\ (B:num->num) 204500 = n`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
  REWRITE_TAC[sdef cases_defs "cw_cases_102_body"] THEN
  ASM_CASES_TAC `e = 209936` THENL
   [ASM_REWRITE_TAC[WP; SUMP; OUTCOME] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PILED]) THEN
    STRIP_TAC THEN SUBGOAL_THEN `K = 0` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [COVERED]) THEN
    REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 0 /\ p <=> F`] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[ALL_FIT_FITTED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `150001 <= c1` THENL
   [ASM_REWRITE_TAC[WP; SUMP; OUTCOME]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `e < 240001` THENL
   [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP; OUTCOME]] THEN
  SUBGOAL_THEN `c1 < 345536 /\ c1 <= 150000 /\ WADD c1 1 = c1 + 1`
  STRIP_ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `k = WAND (B (c1:num) DIV 268435456) 7` THEN
  ABBREV_TAC `t = WAND (B (c1:num)) 268435455` THEN
  ASM_CASES_TAC `k = 1` THENL
   [ASM_REWRITE_TAC[WP_OBIND] THEN
    MP_TAC(ISPECL [`A:num->num`; `rs1:(num list)list`;
      `rs2:(num list)list`; `n:num`;
      `WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool`;
      `B:num->num`; `e:num`; `c1:num`; `t DIV 256`; `WAND t 255`]
      ROUND_SPLIT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[WAND_255; MOD_LT_EQ; ARITH_EQ]; ALL_TAC] THEN
    DISCH_THEN WP_FROM THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`D:num->num`; `r:num`] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN DISCH_TAC THEN
    REWRITE_TAC[sdef cases_defs "cw_cases_61"; TWO_KINDS;
                sdef cases_defs "cw_cases_82"; ARITH_EQ; WP; SUMP] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `c1 <= 150000` THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[sdef cases_defs "cw_cases_61"] THEN
  ASM_CASES_TAC `k = 2` THENL
   [ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `32 <= t` THENL
     [ASM_REWRITE_TAC[sdef cases_defs "cw_cases_82"; TWO_KINDS] THEN
      ASM_REWRITE_TAC[WP; SUMP; OUTCOME]; ALL_TAC] THEN
    ASM_REWRITE_TAC[WP_OBIND] THEN
    W(fun (_,g) ->
      let a = find_term (fun t -> can (term_match [] `UPD A 345520 x`) t) g in
      ABBREV_TAC(mk_eq(`D1:num->num`,a))) THEN
    SUBGOAL_THEN
     `D1 345516 = 2 /\ D1 345517 = e /\ D1 345518 = c1 + 1 /\
      D1 345519 = t /\ (D1:num->num) 345520 = n`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "D1" THEN REWRITE_TAC[UPD; ARITH_EQ]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. i < 345516 \/ 345520 < i ==> (D1:num->num) i = B i`
    ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "D1" THEN
      REWRITE_TAC[UPD] THEN
      SUBGOAL_THEN
       `~(i = 345516) /\ ~(i = 345517) /\ ~(i = 345518) /\
        ~(i = 345519) /\ ~(i = 345520)`
       (fun th -> REWRITE_TAC[th]) THEN POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
      rand(concl th) = `D1:num->num`)) THEN
    MP_TAC(SPECL [`D1:num->num`; `n:num`; `rs1:(num list)list`;
      `rs2:(num list)list`; `e:num`; `t:num`; `c1 + 1`; `c + 4 * 1016`;
      `b:num`; `c:num`] CHARGES_WP) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
       [MATCH_MP_TAC STANDING_HIGH THEN EXISTS_TAC `B:num->num` THEN
        ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PILED]) THEN
        STRIP_TAC THEN
        SUBGOAL_THEN `1 <= K` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
        UNDISCH_TAC `e = 209936 + 64 * K` THEN ARITH_TAC;
        ASM_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC]; ALL_TAC] THEN
    DISCH_THEN WP_FROM THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`D:num->num`; `r:num`] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(D:num->num) 345516 = D1 345516 /\ D 345517 = D1 345517 /\
      D 345518 = D1 345518 /\ D 345519 = D1 345519 /\
      D 345520 = D1 345520`
     (fun th -> ASM_REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `!i. i < 200000 \/ 204432 <= i /\ i < e + 64 \/
                      i = 345502 \/ 345520 < i
                      ==> (D:num->num) i = B i` ASSUME_TAC THENL
     [X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(D1:num->num) i` THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `SPARED B D` ASSUME_TAC THENL
     [REWRITE_TAC[SPARED] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[sdef cases_defs "cw_cases_82"; TWO_KINDS] THEN
    ASM_CASES_TAC `r = 0` THENL
     [ASM_REWRITE_TAC[WP; SUMP; OUTCOME] THEN
      ASM_MESON_TAC[SPARED_TRANS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[WP; SUMP] THEN
    SUBST1_TAC(SYM(ASSUME `WADD c1 1 = c1 + 1`)) THEN
    MATCH_MP_TAC PILED_POP THEN EXISTS_TAC `B:num->num` THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[WHEEL_OK] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ASSUME `~(r = 0)`] o
      check (is_imp o concl)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FITTED_SAME THEN
    EXISTS_TAC `\p. (B:num->num) (e + p)` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[sdef cases_defs "cw_cases_82"] THEN
  ASM_CASES_TAC `k = 3` THENL
   [ALL_TAC; ASM_REWRITE_TAC[WP; SUMP; OUTCOME]] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `4096 <= t` THENL
   [ASM_REWRITE_TAC[WP; SUMP; OUTCOME]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `12 <= n` THENL
   [ASM_REWRITE_TAC[WP; SUMP; OUTCOME]; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  SUBGOAL_THEN
   `?K. e = 209936 + 64 * K /\ 1 <= K /\ K < 1000 /\
        COVERED B n 209936 K (ALL_FIT n)
          (WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)`
  STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PILED]) THEN
    STRIP_TAC THEN EXISTS_TAC `K:num` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t DIV 32 <= 127` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `a <= 127 <=> a < 128`] THEN
    SIMP_TAC[RDIV_LT_EQ; ARITH_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:num->num`; `n:num`; `K:num`; `ALL_FIT n`;
    `WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool`; `c1 + 1`;
    `t:num`] SYMMETRY_WP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [ASM_ARITH_TAC; ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC ALL_FIT_FITTED THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN REWRITE_TAC[WHEEL_OK] THEN
      SUBGOAL_THEN `~(n = 12)` (fun th -> REWRITE_TAC[th]) THEN
      ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\p. (B:num->num) (209936 + 64 * K + p)) = (\p. B (e + p)) /\
    209936 + 64 * K = e` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[ADD_ASSOC]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th ->
    concl th = `e = 209936 + 64 * K`)) THEN
  DISCH_THEN WP_FROM THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`D:num->num`; `r:num`] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN `STANDING D n rs1 rs2 /\ SPARED B D` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC COUNTS_SPARED THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `r = 0` THENL
   [ASM_REWRITE_TAC[WP; SUMP; OUTCOME] THEN
    ASM_MESON_TAC[SPARED_TRANS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP; SUMP] THEN
  SUBST1_TAC(SYM(ASSUME `WADD c1 1 = c1 + 1`)) THEN
  MATCH_MP_TAC PILED_POP THEN EXISTS_TAC `B:num->num` THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
   [ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[WHEEL_OK] THEN STRIP_TAC THEN
  DISJ1_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ASSUME `~(r = 0)`] o
    check (is_imp o concl)) THEN
  EXISTS_TAC `v:A` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let COVERED_START = prove
 (`!B n (OK:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool).
     n <= 12 /\ (!i. i < 5 * n ==> B (210000 + i) = 255) /\
     B (210000 + 5 * n) = WSHL 1 (WSUB n 5)
     ==> COVERED B n 209936 1 (ALL_FIT n) OK`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COVERED] THEN REPEAT STRIP_TAC THEN
  DISJ2_TAC THEN EXISTS_TAC `1` THEN REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC FITTED_SAME THEN EXISTS_TAC `ALL_FIT n` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `p:num` THEN DISCH_TAC THEN
  REWRITE_TAC[ALL_FIT; ARITH_RULE `209936 + 64 * 1 + p = 210000 + p`] THEN
  COND_CASES_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p = 5 * n` (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_ARITH_TAC);;

let CASES_WP = prove
 (`!A n rs1 rs2 c0 x30 b c.
     STANDING A n rs1 rs2 /\ c0 <= 160000 /\
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS
     ==> WP (\(B,r). (!i. i < 200000 \/ 345520 < i ==> B i = A i) /\
                     r <= 160000 /\
                     (~(r = 0)
                      ==> STANDING B n rs1 rs2 /\
                          !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
                             WHEEL_AT G w v n ==> WHEEL_OK n G w v))
            (cw_cases A c0 x30 b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef cases_defs "cw_cases"] THEN
  ABBREV_TAC `A1 = UPD A 345502 x30` THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `!i. ~(i = 345502) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 345502 = x30` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `A1:num->num`)) THEN
  SUBGOAL_THEN `n <= 12 /\ 5 <= n /\ (A:num->num) 204500 = n`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[STANDING]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 204500 = n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH_EQ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A1:num->num`; `n:num`] CASES_20) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_FROM THEN
  X_GEN_TAC `B1:num->num` THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `WADD (WMUL n 5) 210000 = 210000 + 5 * n /\
                210000 + 5 * n < 345536` (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `B = UPD B1 (210000 + 5 * n) (WSHL 1 (WSUB n 5))` THEN
  SUBGOAL_THEN
   `!i. ~(210000 <= i /\ i <= 210000 + 5 * n) ==> (B:num->num) i = A1 i`
  ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXPAND_TAC "B" THEN
    REWRITE_TAC[UPD] THEN COND_CASES_TAC THENL
     [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `COVERED B n 209936 1 (ALL_FIT n)
      (WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC COVERED_START THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "B" THEN REWRITE_TAC[UPD; EQ_ADD_LCANCEL] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 5 * n ==> ~(i = 5 * n)`]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `B:num->num`)) THEN
  SUBGOAL_THEN `STANDING B n rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC STANDING_HIGH THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(A1:num->num) i` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!D. SPARED B D
        ==> D 345502 = x30 /\
            !i. i < 200000 \/ 345520 < i ==> (D:num->num) i = A i`
  ASSUME_TAC THENL
   [REWRITE_TAC[SPARED] THEN REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) 345502` THEN
      CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[];
                      ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) 345502` THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) i` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) i` THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) i` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) i` THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND; sdef cases_defs "cw_cases_102"] THEN
  MP_TAC(ISPECL
   [`PILED B rs1 rs2 n
       (WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)`;
    `\(D:num->num,e:num,c1,n':num). 160000 - c1`;
    `OUTCOME B rs1 rs2 n
       (WHEEL_OK n:(A->bool)#(A->A->bool)#(A->A->A)->A->A->bool)`;
    `cw_cases_102_body b c`] ITER_WP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`D:num->num`; `e:num`; `c1:num`; `n1:num`] THEN
    DISCH_TAC THEN SUBGOAL_THEN `n1 = n:num` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PILED]) THEN SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`B:num->num`; `rs1:(num list)list`; `rs2:(num list)list`;
      `n:num`; `b:num`; `c:num`; `D:num->num`; `e:num`; `c1:num`]
      CASES_ROUND) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(B:num->num,210000,c0:num,n:num)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[PILED; SPARED] THEN EXISTS_TAC `1` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_FROM THEN REWRITE_TAC[OUTCOME] THEN
  REPEAT(MATCH_MP_TAC sum_INDUCT THEN CONJ_TAC) THEN
  REWRITE_TAC[SUMP; SUMCASE] THENL
   [X_GEN_TAC `D:num->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `SPARED B D`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[WP; LE_0];
    X_GEN_TAC `D:num->num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `SPARED B D`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[WP; LE_0];
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`D:num->num`; `r:num`] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `SPARED B D`)) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[WP]]);;

(* main *)

let TABLES_IN = new_definition
 `TABLES_IN (A:num->num) rs1 rs2 <=>
    INDEXED A /\ RULED A rs1 rs2 /\ SLOTS_64 A /\
    !t. t < 64 ==> A (204200 + t) <= 8`;;

let STANDING_TABLES = prove
 (`!A n rs1 rs2. STANDING A n rs1 rs2 ==> TABLES_IN A rs1 rs2`,
  SIMP_TAC[STANDING; TABLES_IN]);;

let TABLES_STANDING = prove
 (`!A B n rs1 rs2.
     TABLES_IN A rs1 rs2 /\ 5 <= n /\ n <= 12 /\ B 204500 = n /\
     B 204501 = (if n = 12 then 2 else 0) /\
     B 204502 = (if n = 12 then 11 else n) /\
     (!i. i < 204500 ==> B i = A i)
     ==> STANDING B n rs1 rs2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TABLES_IN; STANDING] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 200000 ==> (B:num->num) i = A i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[INDEXED_SAME]; ASM_MESON_TAC[RULED_SAME];
    UNDISCH_TAC `SLOTS_64 A` THEN REWRITE_TAC[SLOTS_64] THEN
    ASM_SIMP_TAC[ARITH_RULE `s < 32 ==> 204100 + s < 204500`];
    ASM_SIMP_TAC[ARITH_RULE `s < 64 ==> 204200 + s < 204500`]]);;

let TABLES_SAME = prove
 (`!A B rs1 rs2.
     TABLES_IN A rs1 rs2 /\ (!i. i < 204500 ==> B i = A i)
     ==> TABLES_IN B rs1 rs2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TABLES_IN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. i < 200000 ==> (B:num->num) i = A i` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[INDEXED_SAME]; ASM_MESON_TAC[RULED_SAME];
    UNDISCH_TAC `SLOTS_64 A` THEN REWRITE_TAC[SLOTS_64] THEN
    ASM_SIMP_TAC[ARITH_RULE `s < 32 ==> 204100 + s < 204500`];
    ASM_SIMP_TAC[ARITH_RULE `s < 64 ==> 204200 + s < 204500`]]);;

let DONE_BELOW = new_definition
 `DONE_BELOW (t:(A->bool)#(A->A->bool)#(A->A->A)->bool) k <=>
    !n (G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
       5 <= n /\ n < k /\ WHEEL_AT G w v n ==> WHEEL_OK n G w v`;;

let DONE_NEXT = prove
 (`!t:(A->bool)#(A->A->bool)#(A->A->A)->bool k.
     DONE_BELOW t k /\
     (!G:(A->bool)#(A->A->bool)#(A->A->A) w v.
        WHEEL_AT G w v k ==> WHEEL_OK k G w v)
     ==> DONE_BELOW t (k + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DONE_BELOW] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n:num = k` THENL
   [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let MAIN_ROUND = prove
 (`!(t:(A->bool)#(A->A->bool)#(A->A->A)->bool) rs1 rs2 b c B k c1.
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS /\
     TABLES_IN B rs1 rs2 /\ 5 <= k /\ k <= 13 /\ c1 <= 160000 /\
     DONE_BELOW t k
     ==> WP (SUMP (\w. (\(B,k,c1). TABLES_IN B rs1 rs2 /\ 5 <= k /\ k <= 13 /\
                            c1 <= 160000 /\ DONE_BELOW t k) w /\
                       (\(B:num->num,k,c1:num). 13 - k) w < 13 - k)
                  (\(B:num->num,r). r = 0 ==> DONE_BELOW t 13))
            (cw_main_45_body b c (B,k,c1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef cw_main_defs "cw_main_45_body"] THEN
  ASM_CASES_TAC `k < 13` THENL
   [ALL_TAC;
    SUBGOAL_THEN `k = 13` SUBST_ALL_TAC THENL
     [ASM_ARITH_TAC; ASM_REWRITE_TAC[WP; SUMP; LT_REFL]]] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `!D. (!i. i < 204500 ==> D i = (B:num->num) i) /\ D 204500 = k /\
        D 204501 = (if k = 12 then 2 else 0) /\
        D 204502 = (if k = 12 then 11 else k) /\ D 345535 = k
        ==> WP (SUMP (\w. (\(B,k,c1). TABLES_IN B rs1 rs2 /\ 5 <= k /\
                            k <= 13 /\ c1 <= 160000 /\ DONE_BELOW t k) w /\
                       (\(B:num->num,k,c1:num). 13 - k) w < 13 - k)
                  (\(B:num->num,r). r = 0 ==>
             DONE_BELOW (t:(A->bool)#(A->A->bool)#(A->A->A)->bool) 13))
         (OBIND (cw_cases D c1 (c + 4 * 1089) b c)
          (\(A,x0). if A 345535 = k
                    then if x0 = 0 then SOME (INR (A,k))
                         else SOME (INL (A,WADD k 1,x0))
                    else NONE))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[WP_OBIND] THEN
    SUBGOAL_THEN `STANDING D k rs1 rs2` ASSUME_TAC THENL
     [MATCH_MP_TAC TABLES_STANDING THEN EXISTS_TAC `B:num->num` THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`D:num->num`; `k:num`; `rs1:(num list)list`;
      `rs2:(num list)list`; `c1:num`; `c + 4 * 1089`; `b:num`; `c:num`]
      CASES_WP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN WP_FROM THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`E:num->num`; `r:num`] THEN
    CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN STRIP_TAC THEN
    SUBGOAL_THEN `(E:num->num) 345535 = k` ASSUME_TAC THENL
     [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `r = 0` THENL
     [ASM_REWRITE_TAC[WP; SUMP] THEN DISCH_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[WP; SUMP] THEN
    SUBGOAL_THEN `WADD k 1 = k + 1` SUBST1_TAC THENL
     [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[STANDING_TABLES]; ASM_ARITH_TAC; ASM_ARITH_TAC;
      MATCH_MP_TAC DONE_NEXT THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ASSUME `~(r = 0)`] o
        check (is_imp o concl)) THEN SIMP_TAC[];
      ASM_ARITH_TAC]; ALL_TAC] THEN
  COND_CASES_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[UPD; ARITH_EQ] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `i < 204500 ==> ~(i = 204500) /\ ~(i = 204501) /\
                           ~(i = 204502) /\ ~(i = 345535)`]);;

let MAIN_WP = prove
 (`!(t:(A->bool)#(A->A->bool)#(A->A->A)->bool) A rs1 rs2 x30 b c.
     TABLES_IN A rs1 rs2 /\ A 162 <= 160000 /\
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS
     ==> WP (\(B,r). r = 0 ==> DONE_BELOW t 13) (cw_main A x30 b c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef cw_main_defs "cw_main"] THEN
  COND_CASES_TAC THENL [REWRITE_TAC[WP; ARITH_EQ]; ALL_TAC] THEN
  ABBREV_TAC `A1 = UPD A 345521 x30` THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `!i. ~(i = 345521) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `A1:num->num`)) THEN
  SUBGOAL_THEN `TABLES_IN A1 rs1 rs2` ASSUME_TAC THENL
   [MATCH_MP_TAC TABLES_SAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 162 = A 162` SUBST1_TAC THENL
   [ASM_SIMP_TAC[ARITH_EQ]; ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND; sdef cw_main_defs "cw_main_45"] THEN
  MP_TAC(ISPECL
   [`\(B,k,c1). TABLES_IN B rs1 rs2 /\ 5 <= k /\ k <= 13 /\
                c1 <= 160000 /\
                DONE_BELOW (t:(A->bool)#(A->A->bool)#(A->A->A)->bool) k`;
    `\(B:num->num,k,c1:num). 13 - k`;
    `\(B:num->num,r). r = 0 ==>
                DONE_BELOW (t:(A->bool)#(A->A->bool)#(A->A->A)->bool) 13`;
    `cw_main_45_body b c`] ITER_WP) THEN
  ANTS_TAC THENL
   [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN X_GEN_TAC `B:num->num` THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `c1:num`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`t:(A->bool)#(A->A->bool)#(A->A->A)->bool`;
      `rs1:(num list)list`; `rs2:(num list)list`; `b:num`; `c:num`;
      `B:num->num`; `k:num`; `c1:num`] MAIN_ROUND) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONV_RULE(TOP_DEPTH_CONV GEN_BETA_CONV)) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(A1:num->num,5,(A:num->num) 162)`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARITH; DONE_BELOW;
      ARITH_RULE `5 <= n /\ n < 5 /\ p <=> F`]; ALL_TAC] THEN
  DISCH_THEN WP_FROM THEN GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`D:num->num`; `r:num`] THEN
  CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN SIMP_TAC[WP]);;

(* with 12 spokes or more the bounds for all turned wheels are needed        *)

let ALL_SETTLED = prove
 (`!(t:(A->bool)#(A->A->bool)#(A->A->A)->bool).
     DONE_BELOW t 13
     ==> !(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n.
           WHEEL_AT G w v n ==> SETTLED G w`,
  GEN_TAC THEN REWRITE_TAC[DONE_BELOW] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; wG; `w:A`; `v:A`]) THEN
    ASM_REWRITE_TAC[WHEEL_OK] THEN
    ASM_SIMP_TAC[ARITH_RULE `n < 12 ==> n < 13 /\ ~(n = 12)`];
    FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  ASM_CASES_TAC `SETTLED G (w:A)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `CHARGE G (w:A) <= &0` MP_TAC THENL
   [MATCH_MP_TAC CHARGE_12 THEN EXISTS_TAC `v:A` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `v':A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`12`; wG; `w:A`; `v':A`]) THEN
    ASM_REWRITE_TAC[WHEEL_OK; ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[WHEEL_AT; ARITH];
    ASM_MESON_TAC[SETTLED]]);;

type_invention_error := false;;
