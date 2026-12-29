(* ========================================================================= *)
(* What the functions of the reducibility program port/src/verified.c do:    *)
(* specifications of the functions that the decompiler made (program.ml).    *)
(*                                                                           *)
(* WP q r: the computation r does not fail and its result satisfies q.  A    *)
(* loop is handled by ITER_WP: an invariant and a measure.  RUN_TAC runs     *)
(* straight-line code: it removes the reductions modulo 2 EXP 64 and the     *)
(* tests on addresses, by linear arithmetic from the assumptions.            *)
(* ========================================================================= *)

needs "stillreal.ml";;
needs "rsst.ml";;
needs "codes.ml";;

prioritize_num();;

let WP = define
 `(WP (q:V->bool) NONE <=> F) /\ (WP q (SOME x) <=> q x)`;;

let SUMP = define
 `(SUMP (p:V->bool) (q:E->bool) (INL x) <=> p x) /\
  (SUMP p q (INR y) <=> q y)`;;

let WP_CASES = prove
 (`!q r. WP (q:V->bool) r <=> ?x. r = SOME x /\ q x`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[WP; injectivity "option"; distinctness "option"] THEN
  MESON_TAC[]);;

let WP_OBIND = prove
 (`!q r (f:U->V option). WP q (OBIND r f) <=> WP (\x. WP q (f x)) r`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[WP; OBIND]);;

let WP_COND = prove
 (`!q c a b. WP (q:V->bool) (if c then a else b) <=>
             if c then WP q a else WP q b`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]);;

let WP_MONO = prove
 (`!p q r. WP (p:V->bool) r /\ (!x. p x ==> q x) ==> WP q r`,
  REWRITE_TAC[WP_CASES] THEN MESON_TAC[]);;

let ITER_WP = prove
 (`!J meas (q:E->bool) (f:V->(V+E)option).
     (!v. J v ==> WP (SUMP (\w. J w /\ meas w < meas v) q) (f v))
     ==> !v. J v ==> WP q (ITER f v)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[WP_CASES] THEN
  MATCH_MP_TAC ITER_RULE THEN EXISTS_TAC `meas:V->num` THEN
  GEN_TAC THEN DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
  REWRITE_TAC[WP_CASES] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:V+E` MP_TAC) THEN
  DISJ_CASES_THEN2 (X_CHOOSE_THEN `w:V` SUBST1_TAC)
                   (X_CHOOSE_THEN `e:E` SUBST1_TAC)
    (ISPEC `x:V+E` (cases "sum")) THEN
  REWRITE_TAC[SUMP] THEN MESON_TAC[]);;

(* the reductions that do nothing *)

let WSUB_SMALL = prove
 (`!x y. y <= x /\ x < 18446744073709551616 ==> WSUB x y = x - y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WSUB] THEN
  SUBGOAL_THEN `y MOD 18446744073709551616 = y` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x + 18446744073709551616 - y =
                1 * 18446744073709551616 + (x - y)` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]] THEN
  MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let WMUL_SMALL = prove
 (`!x y. x * y < 18446744073709551616 ==> WMUL x y = x * y`,
  SIMP_TAC[WMUL; MOD_LT]);;

(* Linear arithmetic from the numeric assumptions that share a variable with *)
(* the goal (or with another such assumption); functions do not count.       *)

let is_numrel =
  let rec f tm = if is_neg tm then f (rand tm) else match tm with
      Comb(Comb(Const(("<"|"<="|">"|">="),_),_),_) -> true
    | Comb(Comb(Const("=",_),x),_) -> type_of x = `:num`
    | Comb(Comb(Const(("/\\"|"\\/"),_),x),y) -> f x && f y
    | _ -> false in f;;

let NPROVE =
  let vars tm = filter (fun v -> not (can dest_fun_ty (type_of v))) (frees tm)
  and is_imp_true th = th in
  fun ths tm ->
    let hs = filter (is_numrel o concl) ths in
    let rec close vs used rest =
      let a,b = partition (fun th -> let us = vars (concl th) in
                             us = [] || intersect us vs <> []) rest in
      if a = [] then used else
      close (itlist (union o vars o concl) a vs) (a @ used) b in
    let us = close (vars tm) [] hs in
    let th = ARITH_RULE(itlist (fun h t -> mk_imp(concl h,t)) us tm) in
    is_imp_true (rev_itlist (fun h t -> MP t h) us th);;

let NPROVE_TAC = W(fun (asl,w) -> ACCEPT_TAC(NPROVE (map snd asl) w));;

(* words, sums of numerals and updated arrays, inside a term *)

let NUM_SUMS = prove
 (`(!x. x + NUMERAL m + NUMERAL n = x + (NUMERAL m + NUMERAL n)) /\
   (!x. (x + NUMERAL m) + NUMERAL n = x + (NUMERAL m + NUMERAL n)) /\
   (!x. x + 0 = x) /\ (!x. 0 + x = x)`,
  REWRITE_TAC[ADD_ASSOC; ADD_CLAUSES]);;

let UPD_EQ = prove
 (`!A i x j. j = i ==> UPD A i x j = x`,SIMP_TAC[UPD]);;

let UPD_NE = prove
 (`!A i x j. ~(j = i) ==> UPD A i x j = A j`,SIMP_TAC[UPD]);;

let W_CONV ths =
  let rule th tm =
    let ith = PART_MATCH (lhs o rand) th tm in
    MP ith (NPROVE ths (lhand (concl ith))) in
  let one tm = match tm with
      Comb(Comb(Const("WADD",_),_),_) -> rule WADD_SMALL tm
    | Comb(Comb(Const("WSUB",_),_),_) -> rule WSUB_SMALL tm
    | Comb(Comb(Const("WMUL",_),_),_) -> rule WMUL_SMALL tm
    | Comb(Comb(Comb(Comb(Const("UPD",_),_),_),_),_) ->
        (try rule UPD_EQ tm with Failure _ -> rule UPD_NE tm)
    | Comb(Comb(Const("+",_),_),n) when is_numeral n ->
        (NUM_ADD_CONV ORELSEC
         (GEN_REWRITE_CONV I [NUM_SUMS] THENC TRY_CONV(RAND_CONV
           NUM_ADD_CONV))) tm
    | Comb(Comb(Const(("+"|"-"|"*"|"DIV"|"MOD"),_),_),_) ->
        NUM_RED_CONV tm
    | _ -> fail () in
  let rec conv tm =
    if is_abs tm then REFL tm else
    (TRY_CONV (fun t -> if is_comb t then
        (match t with
           Comb(Comb(Comb(Comb(Const("UPD",_),_),_),_),_) ->
             (RAND_CONV conv THENC
              (fun t -> try CHANGED_CONV one t with Failure _ ->
                RATOR_CONV conv t)) t
         | _ -> COMB_CONV conv t) else fail ()) THENC
     (fun t -> try (CHANGED_CONV one THENC conv) t
               with Failure _ | Unchanged -> REFL t)) tm in
  conv;;

let CONV_ASM c = W(fun (asl,_) -> CONV_TAC(c (map snd asl)));;

(* one step of the computation at the head; stops at a test that arithmetic *)
(* does not decide and at a call or loop                                    *)

let decide ths tm =
  if not (is_numrel tm) then failwith "decide" else
  try EQT_INTRO(NPROVE ths tm) with Failure _ ->
  EQF_INTRO(NPROVE ths (mk_neg tm));;

let HEAD_CONV ths tm =
  let wp,r = dest_comb tm in
  if is_cond r then
   (let c = lhand (rator r) in
    let cth = W_CONV ths c in
    let c' = rand (concl cth) in
    let dth = (if c' = `T` || c' = `F` then REFL c' else
      try decide ths c' with Failure _ ->
      tryfind (fun th -> if concl th = c' then EQT_INTRO th else
        if concl th = mk_neg c' then EQF_INTRO th else fail ()) ths) in
    RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV(K(TRANS cth dth)))) THENC
              GEN_REWRITE_CONV I [COND_CLAUSES]) tm)
  else if is_let r then
    RAND_CONV(RAND_CONV(W_CONV ths) THENC let_CONV) tm
  else match r with
    Comb(Comb(Const("OBIND",_),Comb(Const("SOME",_),_)),_) ->
      (RAND_CONV(GEN_REWRITE_CONV I [CONJUNCT2 OBIND] THENC
                 GEN_BETA_CONV)) tm
  | Comb(Comb(Const("OBIND",_),_),_) ->
      (REWR_CONV WP_OBIND THENC RATOR_CONV(RAND_CONV(ABS_CONV(RAND_CONV
        (TRY_CONV GEN_BETA_CONV)))) THENC RAND_CONV(W_CONV ths)) tm
  | Comb(Const("SOME",_),x) ->
      (RAND_CONV(RAND_CONV(W_CONV ths)) THENC
       GEN_REWRITE_CONV I [CONJUNCT2 WP] THENC
       TRY_CONV GEN_BETA_CONV THENC
       TRY_CONV (GEN_REWRITE_CONV I [SUMP]) THENC
       TOP_DEPTH_CONV GEN_BETA_CONV) tm
  | _ -> fail ();;

let is_wp tm = match tm with
    Comb(Comb(Const("WP",_),_),_) -> true | _ -> false;;

let RUN_TAC =
  REPEAT(W(fun (asl,w) -> if is_wp w then
    CONV_TAC(HEAD_CONV (map snd asl)) else NO_TAC));;

(* ------------------------------------------------------------------------- *)
(* The loops of main that fill an array.                                     *)
(* ------------------------------------------------------------------------- *)

let sdef defs s = find (fun th ->
  fst(dest_const(fst(strip_comb(lhs(snd(strip_forall(concl th))))))) = s)
  defs;;

let POWERS = new_definition
 `POWERS (A:num->num) <=> !i. i < 15 ==> A (100500 + i) = 3 EXP i`;;

let MAIN_30 = prove
 (`!A. A 100500 = 1
       ==> WP (\A'. POWERS A' /\
                    !i. i < 100500 \/ 100515 <= i ==> A' i = A i)
              (main_30 (A,1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef main_defs "main_30"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,k). 1 <= k /\ k <= 15 /\
       (!i. i < k ==> B (100500 + i) = 3 EXP i) /\
       (!i. i < 100500 \/ 100515 <= i ==> B i = A i)`;
    `\(B:num->num,k). 15 - k`;
    `\A':num->num. POWERS A' /\
                   !i. i < 100500 \/ 100515 <= i ==> A' i = A i`;
    `main_30_body`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ARITH; ARITH_RULE `i < 1 <=> i = 0`] THEN
    SIMP_TAC[ADD_CLAUSES; EXP] THEN ASM_REWRITE_TAC[]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `k:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef main_defs "main_30_body"] THEN
  ASM_CASES_TAC `k < 15` THENL
   [ALL_TAC; RUN_TAC THEN ASM_REWRITE_TAC[POWERS] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NPROVE_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (k + 100499) = 3 EXP (k - 1) /\
                3 EXP (k - 1) <= 3 EXP 13`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `k + 100499 = 100500 + (k - 1)` SUBST1_TAC THENL
       [NARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC];
      REWRITE_TAC[LE_EXP; ARITH] THEN NARITH_TAC]; ALL_TAC] THEN
  RULE_ASSUM_TAC(CONV_RULE(ONCE_DEPTH_CONV NUM_EXP_CONV)) THEN
  RUN_TAC THEN
  REPEAT CONJ_TAC THENL
   [NPROVE_TAC; NPROVE_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    ASM_CASES_TAC `i:num = k` THENL
     [ASM_REWRITE_TAC[ADD_SYM] THEN
      SUBGOAL_THEN `k = SUC (k - 1)`
       (fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [th]) THENL
       [NARITH_TAC; REWRITE_TAC[EXP] THEN ARITH_TAC];
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    NPROVE_TAC]);;

(* a loop that writes f k (which may depend on the old memory outside the    *)
(* written part) to B + k for k < n *)

let FILL_WP = prove
 (`!body B n A (g:num->num).
     B + n < 32065536 /\
     (!A' k. k < n /\ (!i. i < B \/ B + n <= i ==> A' i = A i)
             ==> body (A',k) = SOME (INL (UPD A' (k + B) (g k),k + 1))) /\
     (!A'. body (A',n) = SOME (INR A'))
     ==> WP (\A'. (!i. i < n ==> A' (B + i) = g i) /\
                  (!i. i < B \/ B + n <= i ==> A' i = A i))
            (ITER body (A,0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(A':num->num,k). k <= n /\ (!i. i < k ==> A' (B + i) = g i) /\
                       (!i. i < B \/ B + n <= i ==> A' i = A i)`;
    `\(A':num->num,k). n - k:num`;
    `\A':num->num. (!i. i < n ==> A' (B + i) = g i) /\
                   (!i. i < B \/ B + n <= i ==> A' i = A i)`;
    `body:(num->num)#num->(((num->num)#num)+(num->num))option`]
    ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LE_0; LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`A':num->num`; `k:num`] THEN STRIP_TAC THEN
  ASM_CASES_TAC `k:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[WP; SUMP]; ALL_TAC] THEN
  SUBGOAL_THEN `k < n:num` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `body (A':num->num,k:num) =
                SOME (INL (UPD A' (k + B) (g k),k + 1)):
                  (((num->num)#num)+(num->num))option` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[WP; SUMP] THEN CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV) THEN
  REPEAT CONJ_TAC THENL
   [NARITH_TAC;
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    ASM_CASES_TAC `i:num = k` THENL
     [ASM_REWRITE_TAC[ADD_SYM];
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    NARITH_TAC]);;

let MAIN_71 = prove
 (`!A n. n <= 797162
     ==> WP (\A'. (!i. i < n ==> A' (200000 + i) = 1) /\
                  (!i. i < 200000 \/ 200000 + n <= i ==> A' i = A i))
            (main_71 n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef main_defs "main_71"] THEN
  MP_TAC(ISPECL [`main_71_body n`; `200000`; `n:num`; `A:num->num`;
                 `\k:num. 1`] FILL_WP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[sdef main_defs "main_71_body"; LT_REFL] THEN
  CONJ_TAC THENL [NPROVE_TAC; REPEAT STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_ASM W_CONV THEN
  CONV_ASM (fun ths -> ONCE_DEPTH_CONV (decide ths)) THEN REWRITE_TAC[]);;

let MAIN_80 = prove
 (`!A n. n <= 2999999
     ==> WP (\A'. (!i. i < n ==> A' (4000000 + i) = A (1000000 + i)) /\
                  (!i. i < 4000000 \/ 4000000 + n <= i ==> A' i = A i))
            (main_80 n (A,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef main_defs "main_80"] THEN
  MP_TAC(ISPECL [`main_80_body n`; `4000000`; `n:num`; `A:num->num`;
                 `\k. (A:num->num) (1000000 + k)`] FILL_WP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[sdef main_defs "main_80_body"; LT_REFL] THEN
  CONJ_TAC THENL [NPROVE_TAC; REPEAT STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_ASM W_CONV THEN
  CONV_ASM (fun ths -> ONCE_DEPTH_CONV (decide ths)) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(A':num->num) (k + 1000000) = A (1000000 + k)`
   (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ARITH_RULE `k + 1000000 = 1000000 + k`] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN NPROVE_TAC);;

(* use a specification of the computation at hand *)

let BETAS_TAC = CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV);;

let WP_USE_TAC th =
  MATCH_MP_TAC WP_MONO THEN EXISTS_TAC (rand (rator (concl th))) THEN
  CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC;;

(* ------------------------------------------------------------------------- *)
(* update: the entries equal to 15 stay live, and entry 0 if it is > 1.      *)
(* ------------------------------------------------------------------------- *)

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

let CNT_EXT = prove
 (`!P Q n. (!i. i < n ==> (P i <=> Q i)) ==> CNT P n = CNT Q n`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[CNT; LT] THEN
  ASM_SIMP_TAC[]);;

let STAYS = new_definition
 `STAYS (A:num->num) i <=> A (200000 + i) = 15 \/ i = 0 /\ ~(A 200000 < 2)`;;

let UPDATE_23 = prove
 (`!A n. n <= 797162
     ==> WP (\(A',m). m = CNT (\i. A (200000 + i) = 15) n /\
               (!i. i < n ==> A' (200000 + i) =
                              if A (200000 + i) = 15 then 1 else 0) /\
               (!i. i < 200000 \/ 200000 + n <= i ==> A' i = A i))
            (update_23 (A,n,0,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef update_defs "update_23"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,n',k,m). n' = n /\ k <= n /\
       m = CNT (\i. A (200000 + i) = 15) k /\
       (!i. i < k ==> B (200000 + i) =
                      if A (200000 + i) = 15 then 1 else 0) /\
       (!i. i < 200000 \/ 200000 + k <= i ==> B i = A i)`;
    `\(B:num->num,n':num,k,m:num). n - k:num`;
    `\(A':num->num,m). m = CNT (\i. A (200000 + i) = 15) n /\
       (!i. i < n ==> A' (200000 + i) =
                      if A (200000 + i) = 15 then 1 else 0) /\
       (!i. i < 200000 \/ 200000 + n <= i ==> A' i = A i)`;
    `update_23_body`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[LE_0; LT; CNT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `n':num`; `k:num`; `m:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[sdef update_defs "update_23_body"] THEN
  ASM_CASES_TAC `k:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN RUN_TAC THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k < n:num` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (k + 200000) = A (200000 + k)` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `k + 200000 = 200000 + k`] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`\i. (A:num->num) (200000 + i) = 15`; `k:num`] CNT_LE) THEN
  UNDISCH_THEN `m = CNT (\i. (A:num->num) (200000 + i) = 15) k`
    (fun th -> SUBST1_TAC(SYM th) THEN ASSUME_TAC th) THEN DISCH_TAC THEN
  RUN_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `(A:num->num) (200000 + k) = 15` THEN ASM_REWRITE_TAC[] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[GSYM ADD1; CNT; ADD_CLAUSES] THEN
  (REPEAT CONJ_TAC THENL
    [NARITH_TAC;
     X_GEN_TAC `i:num` THEN REWRITE_TAC[LT; UPD] THEN DISCH_TAC THEN
     ASM_CASES_TAC `i:num = k` THENL
      [FIRST_X_ASSUM SUBST_ALL_TAC THEN
       REWRITE_TAC[ARITH_RULE `200000 + k = k + 200000 <=> T`] THEN
       ASM_REWRITE_TAC[];
       COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]];
     GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
     COND_CASES_TAC THENL
      [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
     NARITH_TAC]));;

let UPDATE = prove
 (`!A n. 0 < n /\ n <= 797162
     ==> WP (\(A',m). m = CNT (STAYS A) n /\
               (!i. i < n ==> A' (200000 + i) =
                              if STAYS A i then 1 else 0) /\
               (!i. i < 200000 \/ 200000 + n <= i ==> A' i = A i))
            (update A n)`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[sdef update_defs "update"] THEN
  REWRITE_TAC[sdef update_defs "update_8"] THEN
  MATCH_MP_TAC(MESON[]
   `(?B. (!i. ~(i = 200000) ==> B i = A i) /\
         (B 200000 = 15 <=> STAYS A 0) /\
         WP q (OBIND (update_23 (B,n,0,0)) (\(A,x0). SOME (A,x0))) /\
         (if A 200000 < 2 then B = A else B = UPD A 200000 15))
    ==> WP q (if A 200000 < 2
              then OBIND (update_23 (A,n,0,0)) (\(A,x0). SOME (A,x0))
              else OBIND (update_23 (UPD A 200000 15,n,0,0))
                         (\(A,x0). SOME (A,x0)))`) THEN
  EXISTS_TAC `if A 200000 < 2 then A else UPD A 200000 15` THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN COND_CASES_TAC THEN SIMP_TAC[UPD];
    REWRITE_TAC[STAYS; ADD_CLAUSES] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[UPD];
    ALL_TAC;
    COND_CASES_TAC THEN REWRITE_TAC[]] THEN
  ABBREV_TAC `B = if A 200000 < 2 then A else UPD A 200000 15` THEN
  SUBGOAL_THEN `!i. (B (200000 + i) = 15 <=> STAYS A i)` ASSUME_TAC THENL
   [X_GEN_TAC `i:num` THEN REWRITE_TAC[STAYS] THEN EXPAND_TAC "B" THEN
    COND_CASES_TAC THEN ASM_CASES_TAC `i = 0` THEN
    ASM_REWRITE_TAC[UPD; ADD_CLAUSES; ARITH_RULE `m + i = m <=> i = 0`];
    ALL_TAC] THEN
  REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`B:num->num`; `n:num`] UPDATE_23) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN WP_USE_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[WP] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(i = 200000)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) i` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "B" THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[UPD]]);;

(* ------------------------------------------------------------------------- *)
(* filter: records with a dead code go, the codes of the others are marked.  *)
(* ------------------------------------------------------------------------- *)

let HAS = new_definition `HAS x v <=> WOR x v = x`;;

(* the values of WOR that occur, evaluated once *)

let WOR_TABLE = end_itlist CONJ (map (fun (x,v) ->
  (REWRITE_CONV[WOR] THENC ARM_EVAL_CONV)
    (list_mk_comb(`WOR`,[mk_small_numeral x; mk_small_numeral v])))
  (allpairs (fun x v -> x,v) (0--15) [1;2;4;8]));;

let WAND_TABLE = end_itlist CONJ (map (fun x ->
  (REWRITE_CONV[WAND] THENC ARM_EVAL_CONV)
    (list_mk_comb(`WAND`,[mk_small_numeral x; `15`])))
  (0--31));;

let ISBIT = new_definition
 `ISBIT v <=> v = 1 \/ v = 2 \/ v = 4 \/ v = 8`;;

let LT16 = prove
 (`!x. x < 16 <=> x = 0 \/ x = 1 \/ x = 2 \/ x = 3 \/ x = 4 \/ x = 5 \/
                  x = 6 \/ x = 7 \/ x = 8 \/ x = 9 \/ x = 10 \/ x = 11 \/
                  x = 12 \/ x = 13 \/ x = 14 \/ x = 15`,
  GEN_TAC THEN EQ_TAC THENL
   [SPEC_TAC(`x:num`,`x:num`) THEN CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC NUM_REDUCE_CONV;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV]);;

let WOR_BIT = prove
 (`!x v. x < 16 /\ ISBIT v
         ==> WOR x v < 16 /\ (~(x = 0) ==> ~(WOR x v = 0)) /\
             HAS (WOR x v) v /\ !w. ISBIT w /\ HAS x w ==> HAS (WOR x v) w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[LT16; ISBIT] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[HAS; WOR_TABLE; ARITH_EQ] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[WOR_TABLE; ARITH_EQ] THEN
  POP_ASSUM MP_TAC THEN ASM_REWRITE_TAC[WOR_TABLE; ARITH_EQ]);;

let HAS_ALL = prove
 (`!x. x < 16 /\ HAS x 1 /\ HAS x 2 /\ HAS x 4 /\ HAS x 8 ==> x = 15`,
  GEN_TAC THEN REWRITE_TAC[LT16; HAS] THEN
  STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WOR_TABLE; ARITH_EQ]);;

let HAS_BIG = prove
 (`!x. x < 16 /\ (HAS x 2 \/ HAS x 4 \/ HAS x 8) ==> ~(x < 2)`,
  GEN_TAC THEN REWRITE_TAC[LT16; HAS] THEN
  STRIP_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[WOR_TABLE; ARITH_EQ] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let GROW = new_definition
 `GROW (A:num->num) A' <=>
    !i. i < 797162
        ==> A' (200000 + i) < 16 /\
            (A' (200000 + i) = 0 <=> A (200000 + i) = 0) /\
            !v. ISBIT v /\ HAS (A (200000 + i)) v
                ==> HAS (A' (200000 + i)) v`;;

let GROW_REFL = prove
 (`!A. (!i. i < 797162 ==> A (200000 + i) < 16) ==> GROW A A`,
  REWRITE_TAC[GROW] THEN SIMP_TAC[]);;

let GROW_TRANS = prove
 (`!A B C. GROW A B /\ GROW B C ==> GROW A C`,
  REWRITE_TAC[GROW] THEN MESON_TAC[]);;

let MARKOF = new_definition
 `MARKOF on (e:int) = if on = 0 then 2 else if &0 <= e then 4 else 8`;;

let LIVEIX_IN = prove
 (`!e. CODE_OK e ==> ?i. i < 797162 /\ LIVEIX e = 200000 + i`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `num_of_int (abs e)` THEN
  REWRITE_TAC[LIVEIX] THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP ABS_OK) THEN
  ARITH_TAC);;

let MARKS_GROW = prove
 (`!P L v A. ISBIT v /\ (!i. i < 797162 ==> A (200000 + i) < 16)
             ==> GROW A (MARKS P L v A) /\
                 (!e. MEM e L /\ P e /\ CODE_OK e
                      ==> HAS (MARKS P L v A (LIVEIX e)) v) \/
                 ?i. i < 797162 /\ A (200000 + i) = 0 /\
                     ?e. MEM e L /\ P e /\ 200000 + i = LIVEIX e`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `?i. i < 797162 /\ (A:num->num) (200000 + i) = 0 /\
                     ?e. MEM e L /\ P e /\ 200000 + i = LIVEIX e` THENL
   [ASM_REWRITE_TAC[]; DISJ1_TAC] THEN
  REWRITE_TAC[GROW; MARKS] THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `~((A:num->num) (200000 + i) = 0)` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`(A:num->num) (200000 + i)`; `v:num`] WOR_BIT) THEN
      ASM_SIMP_TAC[]; ASM_SIMP_TAC[]];
    X_GEN_TAC `e:int` THEN STRIP_TAC THEN
    COND_CASES_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
                MATCH_MP LIVEIX_IN) THEN
    MP_TAC(SPECL [`(A:num->num) (200000 + i)`; `v:num`] WOR_BIT) THEN
    ASM_SIMP_TAC[]]);;

let MARKED_GROW = prove
 (`!A L on. (!i. i < 797162 ==> A (200000 + i) < 16) /\
            ALL CODE_OK L /\ ALL (\e. ~(A (LIVEIX e) = 0)) L
            ==> GROW A (MARKED A L on) /\
                !e. MEM e L ==> HAS (MARKED A L on (LIVEIX e)) (MARKOF on e)`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[MARKED; MARKOF] THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`\e:int. T`; `L:int list`; `2`; `A:num->num`]
      MARKS_GROW) THEN ASM_REWRITE_TAC[ISBIT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\e:int. ~(&0 <= e)`; `L:int list`; `8`; `A:num->num`]
    MARKS_GROW) THEN ASM_REWRITE_TAC[ISBIT] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC MP_TAC) THENL
   [ALL_TAC; ASM_MESON_TAC[]] THEN
  ABBREV_TAC `B = MARKS (\e:int. ~(&0 <= e)) L 8 A` THEN
  MP_TAC(ISPECL [`\e:int. &0 <= e`; `L:int list`; `4`; `B:num->num`]
    MARKS_GROW) THEN ASM_REWRITE_TAC[ISBIT] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[GROW]; ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2 STRIP_ASSUME_TAC MP_TAC) THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[GROW_TRANS]; ALL_TAC] THEN
    X_GEN_TAC `e:int` THEN DISCH_TAC THEN COND_CASES_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `HAS (B (LIVEIX e)) 8` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
      MATCH_MP LIVEIX_IN o C MATCH_MP (ASSUME `MEM (e:int) L`)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    UNDISCH_TAC `GROW B (MARKS (\e:int. &0 <= e) L 4 B)` THEN
    REWRITE_TAC[GROW] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ISBIT];
    ASM_MESON_TAC[GROW]]);;

(* a record at e: its codes L (all sums) and whether it marks both ways *)

let REC = new_definition
 `REC (A:num->num) e L on <=>
    ?col ch k. k <= 7 /\ on <= 1 /\ A e = k + 16 * on /\ A (e + 1) = IW col /\
               (!h. 2 <= h /\ h <= k ==> A (e + h) = IW (ch h)) /\
               L = CODES col ch (k - 1) /\ ALL CODE_OK L /\
               7000000 <= e /\ e <= 31999900`;;

let REC_EXT = prove
 (`!A B e L on. REC A e L on /\ (!i. 7000000 <= i ==> B i = A i)
                ==> REC B e L on`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`col:int`; `ch:num->int`; `k:num`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!i. (B:num->num) (e + i) = A (e + i)` ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let FILTER_27 = prove
 (`!A k e. k <= 7 /\ 7000000 <= e /\ e <= 31999900
     ==> WP (\B. (!h. 2 <= h /\ h <= k ==> B (102400 + h) = A (e + h)) /\
                 (!i. ~(102402 <= i /\ i <= 102407) ==> B i = A i))
            (filter_27 k e (A,2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef filter_defs "filter_27"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,j). 2 <= j /\ j <= 8 /\
        (!h. 2 <= h /\ h < j ==> B (102400 + h) = A (e + h)) /\
        (!i. ~(102402 <= i /\ i <= 102407) ==> B i = A i)`;
    `\(B:num->num,j). 8 - j`;
    `\B. (!h. 2 <= h /\ h <= k ==> B (102400 + h) = (A:num->num) (e + h)) /\
         (!i. ~(102402 <= i /\ i <= 102407) ==> B i = A i)`;
    `filter_27_body k e`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ARITH; ARITH_RULE `~(2 <= h /\ h < 2)`]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `j:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[sdef filter_defs "filter_27_body"] THEN
  ASM_CASES_TAC `j:num <= k` THENL
   [ALL_TAC;
    RUN_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (e + j) = A (e + j)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ALL_TAC] THEN
  RUN_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [NARITH_TAC; NARITH_TAC;
    X_GEN_TAC `h:num` THEN STRIP_TAC THEN REWRITE_TAC[UPD] THEN
    ASM_CASES_TAC `h:num = j` THENL
     [ASM_REWRITE_TAC[ADD_SYM];
      COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC];
    GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[UPD] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    NARITH_TAC]);;

let HEADER = prove
 (`!k on. k <= 7 /\ on <= 1
          ==> WAND (k + 16 * on) 15 = k /\ (k + 16 * on) DIV 16 = on`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `k <= 7 <=> k = 0 \/ k = 1 \/ k = 2 \/ k = 3 \/
    k = 4 \/ k = 5 \/ k = 6 \/ k = 7`; ARITH_RULE `n <= 1 <=> n = 0 \/ n = 1`]
  THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[WAND_TABLE]);;

let QUIET = new_definition
 `QUIET (A:num->num) B <=>
    !i. ~(102400 <= i /\ i < 102800) /\ ~(200000 <= i /\ i < 997162)
        ==> B i = A i`;;

let FILTER_STEP = prove
 (`!A e L on (q:V->bool) cont.
     REC A e L on /\ (!i. i < 797162 ==> A (200000 + i) < 16) /\
     (!B v. GROW A B /\ QUIET A B /\
            (if ALL (\e. ~(A (LIVEIX e) = 0)) L
             then ~(v = 0) /\ !c. MEM c L ==> HAS (B (LIVEIX c)) (MARKOF on c)
             else v = 0)
            ==> WP q (cont (B,v)))
     ==> WP q (OBIND (filter_27 (WAND (A e) 15) e (A,2))
                (\A'. if WADD e 1 < 32065536
                      then OBIND (stillreal A' (A' (WADD e 1))
                                   (WAND (A e) 15) (A e DIV 16)) cont
                      else NONE))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[HEADER] THEN REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `k:num`; `e:num`] FILTER_27) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `B:num->num` THEN STRIP_TAC THEN RUN_TAC THEN
  SUBGOAL_THEN `(B:num->num) (e + 1) = IW col /\
                (!c. B (LIVEIX c) = A (LIVEIX c)) /\
                (!i. B (200000 + i) = A (200000 + i))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM o
        check (fun th -> rand (concl th) = `IW col`));
      GEN_TAC THEN REWRITE_TAC[LIVEIX]; GEN_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`B:num->num`; `ch:num->int`; `col:int`; `k:num`; `on:num`]
    STILLREAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  UNDISCH_THEN `L = CODES col ch (k - 1)` (SUBST_ALL_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:num->num` (X_CHOOSE_THEN `v:num`
   (CONJUNCTS_THEN2 SUBST1_TAC MP_TAC))) THEN
  REWRITE_TAC[WP] THEN
  SUBGOAL_THEN `!i. i < 797162 ==> (B:num->num) (200000 + i) < 16`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!D. GROW B D ==> GROW A D` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GROW]; ALL_TAC] THEN
  COND_CASES_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THENL
   [MP_TAC(SPECL [`B:num->num`; `L:int list`; `on:num`] MARKED_GROW) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i. (C:num->num) (200000 + i) = MARKED B L on (200000 + i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN UNDISCH_TAC `SCRATCH (MARKED B L on) C` THEN
      REWRITE_TAC[SCRATCH] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ARITH_EQ] THEN REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `GROW B (MARKED B L on)` THEN ASM_REWRITE_TAC[GROW];
      REWRITE_TAC[QUIET] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(C:num->num) i = MARKED B L on i /\ B i = A i`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [UNDISCH_TAC `SCRATCH (MARKED B L on) C` THEN
          REWRITE_TAC[SCRATCH] THEN DISCH_THEN MATCH_MP_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `!e. MEM e L ==> ~(i = LIVEIX e)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN
        SUBGOAL_THEN `CODE_OK e'` MP_TAC THENL
         [ASM_MESON_TAC[ALL_MEM]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o MATCH_MP LIVEIX_IN) THEN ASM_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[MARKED; MARKS] THEN ASM_MESON_TAC[];
      REWRITE_TAC[LIVEIX] THEN ASM_REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[GSYM LIVEIX]];
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `!i. (C:num->num) (200000 + i) = B (200000 + i)`
    ASSUME_TAC THENL
     [GEN_TAC THEN UNDISCH_TAC `SCRATCH B C` THEN
      REWRITE_TAC[SCRATCH] THEN DISCH_THEN MATCH_MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GROW] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[QUIET] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) i` THEN CONJ_TAC THENL
     [UNDISCH_TAC `SCRATCH B C` THEN
      REWRITE_TAC[SCRATCH] THEN DISCH_THEN MATCH_MP_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC] THEN ASM_ARITH_TAC]);;

(* the working pointers P i are a sublist, in place, of the ones at the start *)

let KEPT = new_definition
 `KEPT (A:num->num) B m (L:num->int list) on i <=>
    ~ALL (\c. ~(A (LIVEIX c) = 0)) (L (A (4000000 + i))) \/
    (?j. j < m /\ B (4000000 + j) = A (4000000 + i)) /\
    !c. MEM c (L (A (4000000 + i)))
        ==> HAS (B (LIVEIX c)) (MARKOF (on (A (4000000 + i))) c)`;;

let FILTERED = new_definition
 `FILTERED (A:num->num) B n i m (L:num->int list) on <=>
    m <= i /\ i <= n /\
    (!j. j < m ==> ?j'. j' < i /\ B (4000000 + j) = A (4000000 + j')) /\
    (!j. j < i ==> KEPT A B m L on j) /\ GROW A B /\
    (!p. ~(102400 <= p /\ p < 102800) /\ ~(200000 <= p /\ p < 997162) /\
         ~(4000000 <= p /\ p < 4000000 + m) ==> B p = A p)`;;

let HAS_GROW = prove
 (`!A B c v. GROW A B /\ CODE_OK c /\ ISBIT v /\ HAS (A (LIVEIX c)) v
             ==> HAS (B (LIVEIX c)) v`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
    MATCH_MP LIVEIX_IN) THEN ASM_MESON_TAC[GROW]);;

let ISBIT_MARKOF = prove
 (`!on c. ISBIT (MARKOF on c)`,
  REWRITE_TAC[ISBIT; MARKOF] THEN MESON_TAC[]);;

let ALIVE_EQ = prove
 (`!A B L. GROW A B /\ ALL CODE_OK L
           ==> (ALL (\c. ~(B (LIVEIX c) = 0)) L <=>
                ALL (\c. ~(A (LIVEIX c) = 0)) L)`,
  REWRITE_TAC[GSYM ALL_MEM] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!c. MEM c L ==> (B (LIVEIX c) = 0 <=> A (LIVEIX c) = 0)`
   (fun th -> MESON_TAC[th]) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `CODE_OK c` MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC o
    MATCH_MP LIVEIX_IN) THEN ASM_MESON_TAC[GROW]);;

let LIVEIX_BOUNDS = prove
 (`!c. CODE_OK c ==> 200000 <= LIVEIX c /\ LIVEIX c < 997162`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP LIVEIX_IN) THEN ARITH_TAC);;

let KEPT_MONO = prove
 (`!A B C m m' L on j.
     KEPT A B m L on j /\ GROW B C /\ m <= m' /\
     (!i. i < m ==> C (4000000 + i) = B (4000000 + i)) /\
     ALL CODE_OK (L (A (4000000 + j)))
     ==> KEPT A C m' L on j`,
  REWRITE_TAC[KEPT; GSYM ALL_MEM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL [ASM_MESON_TAC[]; DISJ2_TAC] THEN CONJ_TAC THENL
   [EXISTS_TAC `j':num` THEN ASM_SIMP_TAC[] THEN NARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_GROW THEN
    EXISTS_TAC `B:num->num` THEN ASM_SIMP_TAC[ISBIT_MARKOF]]);;

let GROW_SAME = prove
 (`!A B. GROW A B ==> !i. i < 797162 ==> B (200000 + i) < 16`,
  REWRITE_TAC[GROW] THEN MESON_TAC[]);;

let GROW_UPD = prove
 (`!A B p x. GROW A B /\ 997162 <= p ==> GROW A (UPD B p x)`,
  REWRITE_TAC[GROW; UPD] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(200000 + i = p)` (fun th -> REWRITE_TAC[th]) THENL
   [NARITH_TAC; ASM_SIMP_TAC[]]);;

let FILTER_BODY = prove
 (`!q A n L on B i m.
     n <= 2999999 /\ FILTERED A B n i m L on /\ i < n /\
     (!j. j < n ==> REC A (A (4000000 + j)) (L (A (4000000 + j)))
                                            (on (A (4000000 + j))))
     ==> WP (SUMP (\(B,i',m). FILTERED A B n i' m L on /\ n - i' < n - i) q)
            (filter_41_body n (B,i,m))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `e = (A:num->num) (4000000 + i)` THEN
  SUBGOAL_THEN `REC A e (L e) (on e)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [FILTERED]) THEN
  SUBGOAL_THEN `!p. 4000000 + m <= p ==> (B:num->num) p = A p`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (i + 4000000) = e` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[ARITH_RULE `4000000 + i = i + 4000000`]
    THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `REC B e (L e) (on e)` ASSUME_TAC THENL
   [MATCH_MP_TAC REC_EXT THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `7000000 <= e /\ e <= 31999900 /\ ALL CODE_OK (L e)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `REC B e (L e) (on e)` THEN REWRITE_TAC[REC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[sdef filter_defs "filter_41_body"] THEN RUN_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REWRITE_RULE[WP_OBIND] FILTER_STEP) THEN
  MAP_EVERY EXISTS_TAC [`(L:num->int list) e`; `(on:num->num) e`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[GROW_SAME]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`C:num->num`; `v:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))
  THEN MP_TAC(SPECL [`A:num->num`; `B:num->num`; `(L:num->int list) e`]
    ALIVE_EQ) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN BETAS_TAC THEN
  SUBGOAL_THEN `GROW A C` ASSUME_TAC THENL
   [ASM_MESON_TAC[GROW_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `!p. ~(102400 <= p /\ p < 102800) /\
                    ~(200000 <= p /\ p < 997162) ==> (C:num->num) p = B p`
  ASSUME_TAC THENL
   [UNDISCH_TAC `QUIET B C` THEN REWRITE_TAC[QUIET]; ALL_TAC] THEN
  ASM_CASES_TAC `ALL (\c. ~((A:num->num) (LIVEIX c) = 0)) (L (e:num))` THENL
   [UNDISCH_TAC `if ALL (\c. ~((A:num->num) (LIVEIX c) = 0)) (L (e:num))
      then ~(v = 0) /\
           (!c. MEM c (L e) ==> HAS (C (LIVEIX c)) (MARKOF (on e) c))
      else v = 0` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN RUN_TAC THEN
    CONJ_TAC THENL [REWRITE_TAC[FILTERED]; NARITH_TAC] THEN
    ABBREV_TAC `D = UPD C (m + 4000000) e` THEN
    SUBGOAL_THEN `(D:num->num) (4000000 + m) = e /\
                  (!p. ~(p = 4000000 + m) ==> D p = C p)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN SIMP_TAC[UPD; ADD_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `GROW A D /\ GROW B D` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "D" THEN CONJ_TAC THEN MATCH_MP_TAC GROW_UPD THEN
      ASM_REWRITE_TAC[] THEN NARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `!j. j < m ==> (D:num->num) (4000000 + j) = B (4000000 + j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(C:num->num) (4000000 + j)` THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [NARITH_TAC; NARITH_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = m` THENL
       [EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN NARITH_TAC;
        SUBGOAL_THEN `j:num < m` ASSUME_TAC THENL
         [NARITH_TAC; ASM_SIMP_TAC[]] THEN
        ASM_MESON_TAC[ARITH_RULE `j < i ==> j < i + 1`]];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = i` THENL
       [ASM_REWRITE_TAC[KEPT] THEN CONJ_TAC THENL
         [EXISTS_TAC `m:num` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
          REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_GROW THEN
          EXISTS_TAC `C:num->num` THEN ASM_SIMP_TAC[ISBIT_MARKOF] THEN
          CONJ_TAC THENL
           [EXPAND_TAC "D" THEN MATCH_MP_TAC GROW_UPD THEN
            CONJ_TAC THENL
             [MATCH_MP_TAC GROW_REFL THEN ASM_MESON_TAC[GROW_SAME];
              NARITH_TAC];
            ASM_MESON_TAC[ALL_MEM]]];
        MATCH_MP_TAC KEPT_MONO THEN
        MAP_EVERY EXISTS_TAC [`B:num->num`; `m:num`] THEN
        SUBGOAL_THEN `j < i:num /\ j < n` STRIP_ASSUME_TAC THENL
         [NARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
        ASM_MESON_TAC[REC]];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(C:num->num) p` THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) p` THEN
      CONJ_TAC THEN
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC)];
    UNDISCH_TAC `if ALL (\c. ~((A:num->num) (LIVEIX c) = 0)) (L (e:num))
      then ~(v = 0) /\
           (!c. MEM c (L e) ==> HAS (C (LIVEIX c)) (MARKOF (on e) c))
      else v = 0` THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN RUN_TAC THEN
    CONJ_TAC THENL [REWRITE_TAC[FILTERED]; NARITH_TAC] THEN
    SUBGOAL_THEN `!j. j < m ==> (C:num->num) (4000000 + j) = B (4000000 + j)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [NARITH_TAC; NARITH_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_MESON_TAC[ARITH_RULE `j < i ==> j < i + 1`];
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = i` THENL
       [ASM_REWRITE_TAC[KEPT];
        MATCH_MP_TAC KEPT_MONO THEN
        MAP_EVERY EXISTS_TAC [`B:num->num`; `m:num`] THEN
        SUBGOAL_THEN `j < i:num /\ j < n` STRIP_ASSUME_TAC THENL
         [NARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[LE_REFL] THEN ASM_MESON_TAC[REC]];
      X_GEN_TAC `p:num` THEN STRIP_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(B:num->num) p` THEN
      CONJ_TAC THEN
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_ARITH_TAC)]]);;

let FILTER = prove
 (`!A n x30 L on.
     n <= 2999999 /\ (!i. i < 797162 ==> A (200000 + i) < 16) /\
     (!j. j < n ==> REC A (A (4000000 + j)) (L (A (4000000 + j)))
                                            (on (A (4000000 + j))))
     ==> WP (\(B,m).
               m <= n /\
               (!j. j < m ==> ?j'. j' < n /\
                                   B (4000000 + j) = A (4000000 + j')) /\
               (!j. j < n ==> KEPT A B m L on j) /\ GROW A B /\
               (!p. ~(102400 <= p /\ p < 102800) /\
                    ~(200000 <= p /\ p < 997162) /\
                    ~(4000000 <= p /\ p < 4000000 + n) /\ ~(p = 32065501)
                    ==> B p = A p))
            (filter A n x30)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[sdef filter_defs "filter"] THEN
  ABBREV_TAC `A1 = UPD A 32065501 x30` THEN
  SUBGOAL_THEN `(A1:num->num) 32065501 = x30 /\
                (!p. ~(p = 32065501) ==> A1 p = (A:num->num) p)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(!i. i < 797162
                     ==> A1 (200000 + i) = (A:num->num) (200000 + i)) /\
                (!j. j < n ==> A1 (4000000 + j) = A (4000000 + j)) /\
                (!c. CODE_OK c ==> A1 (LIVEIX c) = A (LIVEIX c))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    TRY(FIRST_X_ASSUM(MP_TAC o MATCH_MP LIVEIX_BOUNDS)) THEN
    TRY STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j < n ==> REC A1 (A1 (4000000 + j)) (L (A1 (4000000 + j)))
                                     (on (A1 (4000000 + j)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `j:num < n`) o
      check (fun th -> can (find_term ((=) `REC`)) (concl th))) THEN
    REWRITE_TAC[REC] THEN STRIP_TAC THEN
    MAP_EVERY EXISTS_TAC [`col:int`; `ch:num->int`; `k:num`] THEN
    ABBREV_TAC `e = (A:num->num) (4000000 + j)` THEN
    SUBGOAL_THEN `!h. h <= 7 ==> (A1:num->num) (e + h) = A (e + h)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC;
      ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o SPEC `0`) THEN
    FIRST_ASSUM(MP_TAC o SPEC `1`) THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ADD_CLAUSES] THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `h <= 7` ASSUME_TAC THENL
     [NARITH_TAC; ASM_SIMP_TAC[]]; ALL_TAC] THEN
  REWRITE_TAC[sdef filter_defs "filter_41"; WP_OBIND] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,i,m). FILTERED A1 B n i m L on`;
    `\(B:num->num,i,m:num). n - i:num`;
    `\(B:num->num,m). FILTERED A1 B n n m L on`;
    `filter_41_body n`] ITER_WP) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC THEN
    MAP_EVERY X_GEN_TAC [`B:num->num`; `i:num`; `m:num`] THEN DISCH_TAC THEN
    ASM_CASES_TAC `i:num < n` THENL
     [MP_TAC(ISPECL [`\(B:num->num,m). FILTERED A1 B n n m L on`;
        `A1:num->num`; `n:num`; `L:num->int list`;
        `on:num->num`; `B:num->num`; `i:num`; `m:num`] FILTER_BODY) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `(p <=> q) ==> p ==> q`) THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; FORALL_PAIR_THM];
      SUBGOAL_THEN `i:num = n` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FILTERED]) THEN
        STRIP_TAC THEN NARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[sdef filter_defs "filter_41_body"] THEN RUN_TAC THEN
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `(A1:num->num),0,0`) THEN BETAS_TAC THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FILTERED; LE_0; LT] THEN
    MATCH_MP_TAC GROW_REFL THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `m:num`] THEN
  REWRITE_TAC[FILTERED] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) 32065501 = x30` ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(A1:num->num) 32065501` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[WP] THEN BETAS_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o C MATCH_MP (ASSUME `j:num < n`) o
      check (fun th -> can (find_term ((=) `KEPT`)) (concl th))) THEN
    REWRITE_TAC[KEPT] THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ALL CODE_OK (L ((A:num->num) (4000000 + j)))` MP_TAC THENL
     [ASM_MESON_TAC[REC]; REWRITE_TAC[GSYM ALL_MEM]] THEN
    ASM_MESON_TAC[];
    UNDISCH_TAC `GROW A1 B` THEN REWRITE_TAC[GROW] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `p:num` THEN STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `(A1:num->num) p` THEN CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]);;
