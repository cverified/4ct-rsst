(* ========================================================================= *)
(* Tools for proofs about the functions that the decompiler makes            *)
(* (program.ml): integers as words, the codes of a signed matching, and      *)
(* specifications.                                                           *)
(*                                                                           *)
(* WP q r: the computation r does not fail and its result satisfies q.  A    *)
(* loop is handled by ITER_WP: an invariant and a measure.  RUN_TAC runs     *)
(* straight-line code: it removes the reductions modulo 2 EXP 64 and the     *)
(* tests on addresses, by linear arithmetic from the assumptions.            *)
(* ========================================================================= *)

needs "program.ml";;

prioritize_num();;

(* integers as words, two's complement *)

let IW = new_definition
 `IW (e:int) = num_of_int (e rem &18446744073709551616)`;;

let IW_INT = prove
 (`!e. &(IW e) = e rem &18446744073709551616`,
  GEN_TAC THEN REWRITE_TAC[IW] THEN MATCH_MP_TAC INT_OF_NUM_OF_INT THEN
  MATCH_MP_TAC INT_REM_POS THEN CONV_TAC INT_REDUCE_CONV);;

let IW_LT = prove
 (`!e. IW e < 18446744073709551616`,
  REWRITE_TAC[GSYM INT_OF_NUM_LT; IW_INT; INT_LT_REM_EQ] THEN
  CONV_TAC INT_REDUCE_CONV);;

let IW_NUM = prove
 (`!n. n < 18446744073709551616 ==> IW (&n) = n`,
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; IW_INT] THEN
  SIMP_TAC[INT_REM_LT; INT_OF_NUM_LT; INT_POS]);;

let IW_WSUB = prove
 (`!x y. WSUB (IW x) (IW y) = IW (x - y)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(MESON[MOD_LT]
    `x < 18446744073709551616 /\ y < 18446744073709551616 /\
     x MOD 18446744073709551616 = y MOD 18446744073709551616 ==> x = y`) THEN
  REWRITE_TAC[IW_LT] THEN CONJ_TAC THENL
   [REWRITE_TAC[WSUB; MOD_WORD]; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] CONG_NUM) THEN
  MAP_EVERY EXISTS_TAC [`&(IW x) - &(IW y):int`; `x - y:int`] THEN
  REWRITE_TAC[W_CONG; IW_INT] THEN CONJ_TAC THENL
   [REWRITE_TAC[INT_CONG_LREM] THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_REM_EQ] THEN CONV_TAC INT_REM_DOWN_CONV THEN
  REFL_TAC);;

let IW_WADD = prove
 (`!x y. WADD (IW x) (IW y) = IW (x + y)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC(MESON[MOD_LT]
    `x < 18446744073709551616 /\ y < 18446744073709551616 /\
     x MOD 18446744073709551616 = y MOD 18446744073709551616 ==> x = y`) THEN
  REWRITE_TAC[IW_LT] THEN CONJ_TAC THENL
   [REWRITE_TAC[WADD; MOD_WORD]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_EQ; GSYM INT_OF_NUM_REM; IW_INT; WADD;
              GSYM INT_OF_NUM_ADD] THEN
  CONV_TAC INT_REM_DOWN_CONV THEN REWRITE_TAC[]);;

let IW_0 = prove
 (`IW (&0) = 0`,
  MATCH_MP_TAC IW_NUM THEN ARITH_TAC);;

(* the range of the codes *)

let CODE_OK = new_definition
 `CODE_OK (e:int) <=> abs e <= &797161`;;

let IW_NONNEG = prove
 (`!e. CODE_OK e /\ &0 <= e ==> IW e = num_of_int (abs e)`,
  REWRITE_TAC[CODE_OK] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[IW] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[INT_REM_LT; INT_ARITH
    `&0 <= e /\ abs e <= &797161 ==> e < &18446744073709551616:int`] THEN
  ASM_INT_ARITH_TAC);;

let IW_LT31 = prove
 (`!e. CODE_OK e ==> (IW e < 2147483648 <=> &0 <= e)`,
  GEN_TAC THEN REWRITE_TAC[CODE_OK; GSYM INT_OF_NUM_LT; IW_INT] THEN
  DISCH_TAC THEN ASM_CASES_TAC `&0:int <= e` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `e rem &18446744073709551616 = e` SUBST1_TAC THENL
     [MATCH_MP_TAC INT_REM_LT THEN ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC];
    SUBGOAL_THEN `e rem &18446744073709551616 = e + &18446744073709551616`
    SUBST1_TAC THENL
     [MATCH_MP_TAC INT_REM_UNIQ THEN EXISTS_TAC `-- &1:int` THEN
      ASM_INT_ARITH_TAC; ASM_INT_ARITH_TAC]]);;

let ABS_OK = prove
 (`!e. CODE_OK e ==> num_of_int (abs e) <= 797161`,
  REWRITE_TAC[CODE_OK; GSYM INT_OF_NUM_LE] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]);;

let NEG_WORD = prove
 (`!e. CODE_OK e /\ ~(&0 <= e) ==> WSUB 0 (IW e) = num_of_int (abs e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `0 = IW (&0)` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IW_NUM THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IW_WSUB] THEN
  SUBGOAL_THEN `&0 - e:int = abs e` SUBST1_TAC THENL
   [ASM_INT_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs e:int = abs(abs e) /\ CODE_OK (abs e)` MP_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CODE_OK]) THEN REWRITE_TAC[CODE_OK] THEN
    ASM_INT_ARITH_TAC;
    MESON_TAC[IW_NONNEG; INT_ABS_POS]]);;

let WADD_SMALL = prove
 (`!x y. x + y < 18446744073709551616 ==> WADD x y = x + y`,
  SIMP_TAC[WADD; MOD_LT]);;

(* bits *)

let BIT_LEMMA = prove
 (`!a p. (2 * a + (if p then 1 else 0)) DIV 2 = a /\
         (ODD (2 * a + (if p then 1 else 0)) <=> p)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN
  REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN ARITH_TAC);;

let WAND_WOR = prove
 (`!x a b. WAND x (WOR a b) = 0 <=> WAND x a = 0 /\ WAND x b = 0`,
  REWRITE_TAC[WAND; WOR] THEN SPEC_TAC(`64`,`k:num`) THEN
  INDUCT_TAC THEN REWRITE_TAC[arm_def "ARM_BITS"] THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[BIT_LEMMA; ADD_EQ_0; MULT_EQ_0; ARITH_EQ] THEN
  MAP_EVERY ASM_CASES_TAC [`ODD x`; `ODD a`; `ODD b`] THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN CONV_TAC TAUT);;

let BITS_MASK = prove
 (`!n k x. n <= k ==> ARM_BITS (/\) k x (2 EXP n - 1) = x MOD 2 EXP n`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[EXP; SUB_REFL; MOD_1] THEN SPEC_TAC(`x:num`,`x:num`) THEN
    SPEC_TAC(`k:num`,`k:num`) THEN INDUCT_TAC THEN
    ASM_REWRITE_TAC[arm_def "ARM_BITS"; ARITH; DIV_0]; ALL_TAC] THEN
  INDUCT_TAC THENL [REWRITE_TAC[LE; NOT_SUC]; REWRITE_TAC[LE_SUC]] THEN
  POP_ASSUM(K ALL_TAC) THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
  REWRITE_TAC[arm_def "ARM_BITS"] THEN
  SUBGOAL_THEN `(2 EXP SUC n - 1) DIV 2 = 2 EXP n - 1 /\ ODD(2 EXP SUC n - 1)`
   (fun th -> REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `2 EXP SUC n - 1 = 2 * (2 EXP n - 1) + 1` SUBST1_TAC THENL
     [MP_TAC(SPECL [`n:num`; `2`] EXP_LT_0) THEN REWRITE_TAC[EXP] THEN
      ARITH_TAC; REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[EXP; MOD_MULT_MOD] THEN
  AP_TERM_TAC THEN MP_TAC(SPEC `x:num` ODD_MOD) THEN
  MP_TAC(SPECL [`x:num`; `2`] MOD_LT_EQ) THEN REWRITE_TAC[ARITH_EQ] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC);;

(* ARITH_TAC with the assumptions that are relations between numbers *)

let NARITH_TAC =
  let rec numeric tm =
    if is_neg tm then numeric (rand tm) else
    match tm with
      Comb(Comb(Const(("=" | "<" | "<=" | ">" | ">="),_),x),_) ->
        type_of x = `:num`
    | _ -> false in
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (numeric o concl))) THEN ARITH_TAC;;

(* the specification: all sums col - c_i1 - ... - c_ij with the i's from     *)
(* 2, ..., k + 1, in the order of the program                                *)

let CODES = define
 `(CODES col (ch:num->int) 0 = [col]) /\
  (CODES col ch (SUC k) =
     APPEND (CODES col ch k) (MAP (\e. e - ch (k + 2)) (CODES col ch k)))`;;

let LENGTH_CODES = prove
 (`!col ch k. LENGTH (CODES col ch k) = 2 EXP k`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[CODES; LENGTH; LENGTH_APPEND; LENGTH_MAP; EXP] THEN
  ARITH_TAC);;

let CODES_PREFIX = prove
 (`!P col ch k m. k <= m /\ ALL P (CODES col ch m) ==> ALL P (CODES col ch k)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[LE]; ALL_TAC] THEN
  REWRITE_TAC[LE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN2 SUBST1_TAC ASSUME_TAC)
                             ASSUME_TAC) THENL
   [FIRST_ASSUM ACCEPT_TAC; FIRST_X_ASSUM MATCH_MP_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[CODES; ALL_APPEND]) THEN
  ASM_REWRITE_TAC[]);;

let ALL_MAP_SPLIT = prove
 (`!P f:A->B l1 x l2. ALL P (MAP f (APPEND l1 (CONS x l2))) ==> P (f x)`,
  REWRITE_TAC[MAP_APPEND; ALL_APPEND; MAP; ALL] THEN SIMP_TAC[]);;

(* specifications *)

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
     ==> !v. J v ==> WP q (RERUN f v)`,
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
        (GEN_REWRITE_CONV I [ADD_SUB] ORELSEC NUM_RED_CONV) tm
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
      try tryfind (fun th -> if concl th = c' then EQT_INTRO th else
        if concl th = mk_neg c' then EQF_INTRO th else fail ()) ths
      with Failure _ -> REFL c') in
    let eth = TRANS cth dth in
    if rand (concl eth) = c then fail () else
    RAND_CONV(RATOR_CONV(RATOR_CONV(RAND_CONV(K eth))) THENC
              TRY_CONV(GEN_REWRITE_CONV I [COND_CLAUSES])) tm)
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

let sdef defs s = find (fun th ->
  fst(dest_const(fst(strip_comb(lhs(snd(strip_forall(concl th))))))) = s)
  defs;;

(* a loop that writes f k (which may depend on the old memory outside the    *)
(* written part) to B + k for k < n *)

let FILL_WP = prove
 (`!body B n A (g:num->num).
     B + n < 35065536 /\
     (!A' k. k < n /\ (!i. i < B \/ B + n <= i ==> A' i = A i)
             ==> body (A',k) = SOME (INL (UPD A' (k + B) (g k),k + 1))) /\
     (!A'. body (A',n) = SOME (INR A'))
     ==> WP (\A'. (!i. i < n ==> A' (B + i) = g i) /\
                  (!i. i < B \/ B + n <= i ==> A' i = A i))
            (RERUN body (A,0))`,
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

(* use a specification of the computation at hand *)

let BETAS_TAC = CONV_TAC(TOP_DEPTH_CONV GEN_BETA_CONV);;

let WP_USE_TAC th =
  MATCH_MP_TAC WP_MONO THEN EXISTS_TAC (rand (rator (concl th))) THEN
  CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN BETAS_TAC;;

(* an assumption that fits, with arithmetic for its conditions *)

let USE_ARITH_TAC =
  FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN
                          (NPROVE_TAC ORELSE ASM_ARITH_TAC));;

let WP_FORALL = prove
 (`!q r. (!k:K. WP (q k:V->bool) r) ==> WP (\x. !k. q k x) r`,
  GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN REWRITE_TAC[WP]);;

let WP_AND = prove
 (`!p q r. WP (p:V->bool) r /\ WP q r ==> WP (\x. p x /\ q x) r`,
  GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[WP]);;

