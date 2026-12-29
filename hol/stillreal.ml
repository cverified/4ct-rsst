(* ========================================================================= *)
(* stillreal, from the machine code of the straight port to what it          *)
(* computes: the pilot for the decompiler in decomp.ml.                      *)
(*                                                                           *)
(* The first part is automatic: decompile gives the function stillreal (and  *)
(* one for each loop) and the theorem stillreal_sim that the code computes   *)
(* it.  The rest is about these functions and never mentions instructions,   *)
(* until STILLREAL_ARM combines both:                                        *)
(*                                                                           *)
(*   the code started at instruction 1219 reaches its return at 1348, with   *)
(*   1 in x0 if the entries of live for all codes (col minus every sum of    *)
(*   some of the choices ch 2, ..., ch depth) are nonzero, and then those    *)
(*   entries are marked; and with 0 otherwise, live unchanged.  Outside the  *)
(*   scratch memory 102500, ..., 102799 nothing else changes.                *)
(*                                                                           *)
(* STRAIGHT_STILLREAL_ARM is this for the whole program build/m/straight.hol *)
(* (made by make).                                                           *)
(* ========================================================================= *)

needs "reduce.ml";;
needs "decomp.ml";;

let sr_words =
  let _,_,code,_ = cc_read "../build/m/straight.hol" in
  map dest_numeral (Array.to_list code);;

let stillreal_sim,stillreal_defs =
  let k0 = 1219 and n = 130 in
  let words = fst (chop_list n (snd (chop_list k0 sr_words))) in
  decompile "stillreal" `1065536` k0 words [0;2;3];;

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

let LIVEIX = new_definition
 `LIVEIX (e:int) = 200000 + num_of_int (abs e)`;;

let ABS_OK = prove
 (`!e. CODE_OK e ==> num_of_int (abs e) <= 797161`,
  REWRITE_TAC[CODE_OK; GSYM INT_OF_NUM_LE] THEN
  SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS]);;

let IX_POS = prove
 (`!e. CODE_OK e /\ &0 <= e ==> WADD (IW e) 200000 = LIVEIX e`,
  SIMP_TAC[IW_NONNEG; LIVEIX; WADD] THEN REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABS_OK) THEN
  SIMP_TAC[MOD_LT; ARITH_RULE
    `n <= 797161 ==> n + 200000 < 18446744073709551616`; ADD_SYM]);;

let IX_NEG = prove
 (`!e. CODE_OK e /\ ~(&0 <= e) ==> WSUB 200000 (IW e) = LIVEIX e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `200000 = IW (&200000)` (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC IW_NUM THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IW_WSUB] THEN
  SUBGOAL_THEN `&200000 - e:int = &(LIVEIX e)` SUBST1_TAC THENL
   [REWRITE_TAC[LIVEIX; GSYM INT_OF_NUM_ADD] THEN
    SIMP_TAC[INT_OF_NUM_OF_INT; INT_ABS_POS] THEN ASM_INT_ARITH_TAC;
    MATCH_MP_TAC IW_NUM THEN REWRITE_TAC[LIVEIX] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP ABS_OK) THEN ARITH_TAC]);;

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

(* the four marking loops: or the bits v into live, at the indices I that    *)
(* are in the array at B                                                     *)

let BIT_LEMMA = prove
 (`!a p. (2 * a + (if p then 1 else 0)) DIV 2 = a /\
         (ODD (2 * a + (if p then 1 else 0)) <=> p)`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `p:bool` THEN
  REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN ARITH_TAC);;

let ARM_BITS_OR_IDEM = prove
 (`!k x v. ARM_BITS (\/) k (ARM_BITS (\/) k x v) v = ARM_BITS (\/) k x v`,
  INDUCT_TAC THEN REWRITE_TAC[arm_def "ARM_BITS"] THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[BIT_LEMMA; DISJ_ACI]);;

let WOR_IDEM = prove
 (`!x v. WOR (WOR x v) v = WOR x v`,
  REWRITE_TAC[WOR] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ARM_BITS_OR_IDEM]);;

let MARK_LOOP = prove
 (`!f B v n.
     (!A k. f (A,k) =
        if k < n then
          if WADD k B < 1065536 then
            let x5 = A (WADD k B) in
            if WADD x5 200000 < 1065536 then
              if WADD x5 200000 < 1065536 then
                SOME (INL (UPD A (WADD x5 200000)
                            (WOR (A (WADD x5 200000)) v),WADD k 1))
              else NONE
            else NONE
          else NONE
        else SOME (INR A))
     ==> B + n <= 200000
     ==> !A0 xs. LENGTH xs = n /\ (!k. k < n ==> A0 (B + k) = EL k xs) /\
                (!k. k < n ==> EL k xs <= 797161)
                ==> ?A'. ITER f (A0,0) = SOME A' /\
                         !i. A' i = if ?x. MEM x xs /\ i = 200000 + x
                                    then WOR (A0 i) v else A0 i`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  STRIP_TAC THEN MP_TAC(ISPECL
   [`f:(num->num)#num->(((num->num)#num)+(num->num))option`;
    `\(A,k). k <= n /\ !i. A i = if ?j. j < k /\ i = 200000 + EL j xs
                                 then WOR (A0 i) v else A0 i`;
    `\(A:num->num,k). n - k`;
    `\A'. !i. A' i = if ?x. MEM x xs /\ i = 200000 + x
                     then WOR (A0 i) v else A0 i`] ITER_RULE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`A:num->num`; `k:num`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `k:num < n` THENL
     [DISJ1_TAC; DISJ2_TAC THEN EXISTS_TAC `A:num->num` THEN
      SUBGOAL_THEN `k:num = n` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      ASM_REWRITE_TAC[LT_REFL; MEM_EXISTS_EL] THEN GEN_TAC THEN
      AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      MESON_TAC[]] THEN
    SUBGOAL_THEN `WADD k B = B + k /\ WADD k 1 = k + 1` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REWRITE_TAC[WADD] THEN
      REWRITE_TAC[ARITH_RULE `B + k = k + B:num`] THEN
      MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(A:num->num) (B + k) = EL k xs` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `EL k xs <= 797161` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `WADD (EL k xs) 200000 = 200000 + EL k xs` ASSUME_TAC THENL
     [REWRITE_TAC[WADD] THEN REWRITE_TAC[ARITH_RULE
       `200000 + x = x + 200000`] THEN MATCH_MP_TAC MOD_LT THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `UPD A (200000 + EL k xs) (WOR (A (200000 + EL k xs)) v),
                k + 1` THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `!i. (A:num->num) i =
        if ?j. j < k /\ i = 200000 + EL j xs then WOR (A0 i) v else A0 i` THEN
      DISCH_THEN(K ALL_TAC) THEN
      FIRST_X_ASSUM(CONV_TAC o LAND_CONV o REWR_CONV o
        check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `B + k < 1065536 /\ 200000 + EL k xs < 1065536`
       (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN REWRITE_TAC[UPD] THEN
    REWRITE_TAC[ARITH_RULE `j < k + 1 <=> j < k \/ j = k`] THEN
    ASM_CASES_TAC `i = 200000 + EL k xs` THENL
     [SUBGOAL_THEN `?j. (j < k \/ j = k) /\ i = 200000 + EL j xs`
        (fun th -> REWRITE_TAC[th]) THENL
       [EXISTS_TAC `k:num` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN REWRITE_TAC[] THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[WOR_IDEM];
      ASM_REWRITE_TAC[] THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_MESON_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `(A0:num->num),0`) THEN
    REWRITE_TAC[LE_0; LT]]);;

(* the state while the codes are generated: L the codes so far, n and p the  *)
(* numbers of negative and nonnegative ones, A0 the memory at the start      *)

let NEGS = new_definition `NEGS L = FILTER (\e:int. ~(&0 <= e)) L`;;
let NNEGS = new_definition `NNEGS L = FILTER (\e:int. &0 <= e) L`;;

let SCRATCH = new_definition
 `SCRATCH A0 (A:num->num) <=>
    !i. ~(102500 <= i /\ i < 102800) ==> A i = A0 i`;;

let CODES_AT = new_definition
 `CODES_AT A0 A n p m L <=>
    m = LENGTH L /\ n = LENGTH (NEGS L) /\ p = LENGTH (NNEGS L) /\
    (!k. k < LENGTH L ==> A (102500 + k) = IW (EL k L)) /\
    (!k. k < n ==> A (102600 + k) = num_of_int (abs (EL k (NEGS L)))) /\
    (!k. k < p ==> A (102700 + k) = num_of_int (abs (EL k (NNEGS L)))) /\
    SCRATCH A0 A /\
    ALL (\e. ~(A0 (LIVEIX e) = 0)) L`;;

let FILTER_LE = prove
 (`!P l:A list. LENGTH (FILTER P l) <= LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; LENGTH] THEN
  TRY COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN ASM_ARITH_TAC);;

let EL_SNOC = prove
 (`!l:A list x k. EL k (APPEND l [x]) =
     if k < LENGTH l then EL k l
     else if k = LENGTH l then x else EL (k - LENGTH l) [x]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EL_APPEND] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[SUB_REFL; EL; HD]);;

let NEGS_SNOC = prove
 (`(!L e. ~(&0 <= e) ==> NEGS (APPEND L [e]) = APPEND (NEGS L) [e] /\
                         NNEGS (APPEND L [e]) = NNEGS L) /\
   (!L e. &0 <= e ==> NEGS (APPEND L [e]) = NEGS L /\
                      NNEGS (APPEND L [e]) = APPEND (NNEGS L) [e])`,
  SIMP_TAC[NEGS; NNEGS; FILTER_APPEND; FILTER; APPEND_NIL]);;

(* the start and the addition of a code *)

let CODES_NIL = prove
 (`!A0. CODES_AT A0 A0 0 0 0 []`,
  REWRITE_TAC[CODES_AT; NEGS; NNEGS; FILTER; LENGTH; LT; SCRATCH; ALL]);;

let CODES_NEG = prove
 (`!A0 A n p m L e.
     CODES_AT A0 A n p m L /\ m < 64 /\ CODE_OK e /\ ~(&0 <= e) /\
     ~(A0 (LIVEIX e) = 0)
     ==> CODES_AT A0 (UPD (UPD A (102600 + n) (num_of_int (abs e)))
                          (102500 + m) (IW e)) (n + 1) p (m + 1)
                  (APPEND L [e])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CODES_AT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NEGS_SNOC; LENGTH_APPEND; LENGTH; ARITH; ALL_APPEND; ALL] THEN
  MP_TAC(ISPECL [`\e:int. ~(&0 <= e)`; `L:int list`] FILTER_LE) THEN
  MP_TAC(ISPECL [`\e:int. &0 <= e`; `L:int list`] FILTER_LE) THEN
  REWRITE_TAC[GSYM NEGS; GSYM NNEGS] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[UPD; EL_SNOC] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `k = LENGTH (L:int list)` THEN
    ASM_REWRITE_TAC[LT_REFL] THEN
    SUBGOAL_THEN `k < LENGTH (L:int list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[EQ_ADD_LCANCEL]] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; REFL_TAC];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `k = LENGTH (NEGS L)` THEN
    ASM_REWRITE_TAC[LT_REFL] THEN
    SUBGOAL_THEN `k < LENGTH (NEGS L)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[EQ_ADD_LCANCEL]];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    REWRITE_TAC[SCRATCH] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SCRATCH]) THEN ASM_SIMP_TAC[]]);;

let CODES_NNEG = prove
 (`!A0 A n p m L e.
     CODES_AT A0 A n p m L /\ m < 64 /\ CODE_OK e /\ &0 <= e /\
     ~(A0 (LIVEIX e) = 0)
     ==> CODES_AT A0 (UPD (UPD A (102700 + p) (IW e))
                          (102500 + m) (IW e)) n (p + 1) (m + 1)
                  (APPEND L [e])`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CODES_AT] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NEGS_SNOC; LENGTH_APPEND; LENGTH; ARITH; ALL_APPEND; ALL] THEN
  MP_TAC(ISPECL [`\e:int. ~(&0 <= e)`; `L:int list`] FILTER_LE) THEN
  MP_TAC(ISPECL [`\e:int. &0 <= e`; `L:int list`] FILTER_LE) THEN
  REWRITE_TAC[GSYM NEGS; GSYM NNEGS] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[UPD; EL_SNOC] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    ASM_CASES_TAC `k = LENGTH (L:int list)` THEN
    ASM_REWRITE_TAC[LT_REFL] THEN
    SUBGOAL_THEN `k < LENGTH (L:int list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[EQ_ADD_LCANCEL]] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; REFL_TAC];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_CASES_TAC `k = LENGTH (NNEGS L)` THEN
    ASM_SIMP_TAC[LT_REFL; IW_NONNEG] THEN
    SUBGOAL_THEN `k < LENGTH (NNEGS L)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[EQ_ADD_LCANCEL]];
    REWRITE_TAC[SCRATCH] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[SCRATCH]) THEN ASM_SIMP_TAC[]]);;

let sr_def s = find (fun th ->
    fst (dest_const (fst (strip_comb (lhs (concl th))))) = "stillreal" ^ s)
  stillreal_defs;;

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

(* the inner loop: the codes minus c; it stops early at a dead one *)

(* one time around the inner loop, with the code e = x - c *)

let LIVEIX_LT = prove
 (`!e. CODE_OK e ==> LIVEIX e < 1065536`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIVEIX] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP ABS_OK) THEN ARITH_TAC);;

let INNER_BODY = prove
 (`!B m c x7 x11 x12 x13 x e.
     x7 < m /\ x7 < 64 /\ x11 < 64 /\ x12 < 64 /\ x13 < 64 /\
     B (102500 + x7) = IW x /\ x - c = e /\ CODE_OK e
     ==> stillreal_75_body m (IW c) (B,x7,x11,x12,x13) =
         if B (LIVEIX e) = 0 then SOME (INR (INR B))
         else if &0 <= e
         then SOME (INL (UPD (UPD B (102700 + x12) (IW e)) (102500 + x13)
                             (IW e),x7 + 1,x11,x12 + 1,x13 + 1))
         else SOME (INL (UPD (UPD B (102600 + x11) (num_of_int (abs e)))
                             (102500 + x13) (IW e),
                         x7 + 1,x11 + 1,x12,x13 + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sr_def "_75_body"] THEN
  SUBGOAL_THEN
   `WADD x7 102500 = 102500 + x7 /\ WADD x11 102600 = 102600 + x11 /\
    WADD x12 102700 = 102700 + x12 /\ WADD x13 102500 = 102500 + x13 /\
    WADD x7 1 = x7 + 1 /\ WADD x11 1 = x11 + 1 /\ WADD x12 1 = x12 + 1 /\
    WADD x13 1 = x13 + 1 /\
    102500 + x7 < 1065536 /\ 102600 + x11 < 1065536 /\
    102700 + x12 < 1065536 /\ 102500 + x13 < 1065536`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(W(fun (_,w) ->
      MP_TAC(PART_MATCH (lhs o rand) WADD_SMALL (lhs w)))) THEN
    NARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[IW_WSUB] THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC[IW_LT31] THEN
  ASM_CASES_TAC `&0:int <= e` THEN
  ASM_SIMP_TAC[IX_POS; IX_NEG; NEG_WORD; LIVEIX_LT]);;

(* the inner loop: the codes minus c; it stops early at a dead one *)

let INNER_LOOP = prove
 (`!A0 A L c n p.
     CODES_AT A0 A n p (LENGTH L) L /\ LENGTH L <= 32 /\
     ALL CODE_OK L /\ ALL CODE_OK (MAP (\e. e - c) L)
     ==> ?r. stillreal_75 (LENGTH L) (IW c) (A,0,n,p,LENGTH L) = SOME r /\
             ((?A' n' p' m'.
                 r = INL (A',n',p',m') /\
                 CODES_AT A0 A' n' p' m' (APPEND L (MAP (\e. e - c) L))) \/
              (?A'. r = INR A' /\ SCRATCH A0 A' /\
                    ~ALL (\e. ~(A0 (LIVEIX e) = 0)) (MAP (\e. e - c) L)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sr_def "_75"] THEN
  MP_TAC(ISPECL
   [`stillreal_75_body (LENGTH (L:int list)) (IW c)`;
    `\(A,x7,x11,x12,x13). ?L1 L2. L = APPEND L1 L2 /\ x7 = LENGTH L1 /\
        CODES_AT A0 A x11 x12 x13 (APPEND L (MAP (\e. e - c) L1))`;
    `\(A:num->num,x7:num,x11:num,x12:num,x13:num). LENGTH (L:int list) - x7`;
    `\r. (?A' n' p' m'.
            r = INL (A',n',p',m') /\
            CODES_AT A0 A' n' p' m' (APPEND L (MAP (\e. e - c) L))) \/
         (?A'. r = INR A' /\ SCRATCH A0 A' /\
               ~ALL (\e. ~(A0 (LIVEIX e) = 0)) (MAP (\e. e - c) L))`]
   ITER_RULE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC
     `A:num->num,0,n:num,p:num,LENGTH (L:int list)`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`[]:int list`; `L:int list`] THEN
    ASM_REWRITE_TAC[APPEND; LENGTH; MAP; APPEND_NIL]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `x7:num`; `x11:num`; `x12:num`;
                       `x13:num`] THEN
  DISCH_THEN(X_CHOOSE_THEN `L1:int list` (X_CHOOSE_THEN `L2:int list`
    STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `L2:int list = []` THENL
   [DISJ2_TAC THEN
    SUBGOAL_THEN `L1:int list = L` SUBST_ALL_TAC THENL
     [ASM_REWRITE_TAC[APPEND_NIL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[LT_REFL; sr_def "_75_body"] THEN
    EXISTS_TAC `INL (B,x11,x12,x13):(num->num)#num#num#num+(num->num)` THEN
    REWRITE_TAC[] THEN DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`B:num->num`; `x11:num`; `x12:num`; `x13:num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `x:int` (X_CHOOSE_THEN `L3:int list`
    SUBST_ALL_TAC) o MATCH_MP (MESON[list_CASES]
      `~(l:A list = []) ==> ?h t. l = CONS h t`)) THEN
  ABBREV_TAC `e:int = x - c` THEN
  SUBGOAL_THEN `CODE_OK e` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL CODE_OK (MAP (\e. e - c) L)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP ALL_MAP_SPLIT) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (L:int list) =
                LENGTH (L1:int list) + SUC (LENGTH (L3:int list))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\e:int. ~(&0 <= e)`;
                 `APPEND L (MAP (\e. e - c) L1):int list`] FILTER_LE) THEN
  MP_TAC(ISPECL [`\e:int. &0 <= e`;
                 `APPEND L (MAP (\e. e - c) L1):int list`] FILTER_LE) THEN
  REWRITE_TAC[GSYM NEGS; GSYM NNEGS; LENGTH_APPEND; LENGTH_MAP] THEN
  REPEAT DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CODES_AT]) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH_MAP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) (102500 + LENGTH (L1:int list)) = IW x`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `LENGTH (L1:int list)` o
      check (can (term_match [] `!k. k < a + b ==> c`) o concl)) THEN
    ANTS_TAC THENL [NARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[EL_APPEND] THEN
    ASM_REWRITE_TAC[ARITH_RULE `m < m + SUC n`; EL_APPEND; LT_REFL;
                    SUB_REFL; EL; HD]; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (LIVEIX e) = A0 (LIVEIX e)` ASSUME_TAC THENL
   [UNDISCH_TAC `SCRATCH A0 B` THEN REWRITE_TAC[SCRATCH] THEN
    DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[LIVEIX] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:num->num`; `LENGTH (L:int list)`; `c:int`; `x7:num`;
    `x11:num`; `x12:num`; `x13:num`; `x:int`; `e:int`] INNER_BODY) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [NARITH_TAC; NARITH_TAC; NARITH_TAC; NARITH_TAC; NARITH_TAC;
      UNDISCH_TAC `x7 = LENGTH (L1:int list)` THEN
      DISCH_THEN SUBST1_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `APPEND L (MAP (\e. e - c) (APPEND L1 [x])) =
      APPEND (APPEND L (MAP (\e. e - c) L1)) [e:int]` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[MAP_APPEND; MAP; APPEND_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `L = APPEND (APPEND L1 [x:int]) L3` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM APPEND_ASSOC; APPEND]; ALL_TAC] THEN
  ASM_CASES_TAC `(B:num->num) (LIVEIX e) = 0` THENL
   [DISJ2_TAC THEN EXISTS_TAC `INR B:(num->num)#num#num#num+(num->num)` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(fun th -> REWRITE_TAC[th] THEN NO_TAC); DISJ2_TAC] THEN
    EXISTS_TAC `B:num->num` THEN REWRITE_TAC[] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ONCE_ASM_REWRITE_TAC[] THEN REWRITE_TAC[MAP_APPEND; ALL_APPEND; MAP; ALL]
    THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISJ1_TAC THEN
  SUBGOAL_THEN `~((A0:num->num) (LIVEIX e) = 0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `x13 < 64 /\ x7 < LENGTH (L:int list)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `x7 + 1 = LENGTH (APPEND L1 [x:int])` ASSUME_TAC THENL
   [REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN NARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0:int <= e` THENL
   [EXISTS_TAC `UPD (UPD B (102700 + x12) (IW e)) (102500 + x13) (IW e),
                x7 + 1,x11:num,x12 + 1,x13 + 1`;
    EXISTS_TAC `UPD (UPD B (102600 + x11) (num_of_int (abs e)))
                    (102500 + x13) (IW e),
                x7 + 1,x11 + 1,x12:num,x13 + 1`] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[ASSUME `~((B:num->num) (LIVEIX e) = 0)`] THEN
     (REWRITE_TAC[ASSUME `&0:int <= e`] THEN NO_TAC ORELSE
      REWRITE_TAC[ASSUME `~(&0:int <= e)`]);
     REWRITE_TAC[] THEN CONJ_TAC THENL [ALL_TAC; NARITH_TAC]] THEN
   MAP_EVERY EXISTS_TAC [`APPEND L1 [x:int]`; `L3:int list`] THEN
   CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV
     [check (fun th -> can (term_match [] `APPEND L (MAP f l) = APPEND k m`)
                           (concl th)) th]) THEN
   (MATCH_MP_TAC CODES_NNEG ORELSE MATCH_MP_TAC CODES_NEG) THEN
   REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC));;

(* the outer loop, for i = 2, ..., depth *)

let OUTER_LOOP = prove
 (`!A0 A ch col depth n p.
     CODES_AT A0 A n p 1 [col] /\ depth <= 7 /\
     (!i. 2 <= i /\ i <= depth ==> A0 (102400 + i) = IW (ch i)) /\
     ALL CODE_OK (CODES col ch (depth - 1))
     ==> ?r. stillreal_79 depth (A,n,p,1,2,1) = SOME r /\
             ((?A' n' p' m'.
                 r = INL (A',n',p') /\
                 CODES_AT A0 A' n' p' m' (CODES col ch (depth - 1))) \/
              (?A'. r = INR A' /\ SCRATCH A0 A' /\
                    ~ALL (\e. ~(A0 (LIVEIX e) = 0))
                         (CODES col ch (depth - 1))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sr_def "_79"] THEN
  MP_TAC(ISPECL
   [`stillreal_79_body depth`;
    `\(A,x11,x12,x13,x14,x15). ?k. x14 = k + 2 /\ x15 = 2 EXP k /\
        x13 = 2 EXP k /\ k <= depth - 1 /\
        CODES_AT A0 A x11 x12 x13 (CODES col ch k)`;
    `\(A:num->num,x11:num,x12:num,x13:num,x14:num,x15:num).
        (depth + 2) - x14`;
    `\r. (?A' n' p' m'.
            r = INL (A',n',p') /\
            CODES_AT A0 A' n' p' m' (CODES col ch (depth - 1))) \/
         (?A'. r = INR A' /\ SCRATCH A0 A' /\
               ~ALL (\e. ~(A0 (LIVEIX e) = 0)) (CODES col ch (depth - 1)))`]
   ITER_RULE) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `A:num->num,n:num,p:num,1,2,1`) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[CODES; EXP; ARITH; LE_0]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `x11:num`; `x12:num`; `x13:num`;
                       `x14:num`; `x15:num`] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num`
    (REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)) THEN
  REWRITE_TAC[sr_def "_79_body"] THEN
  ASM_CASES_TAC `depth < k + 2` THENL
   [DISJ2_TAC THEN
    SUBGOAL_THEN `k = depth - 1` SUBST_ALL_TAC THENL
     [NARITH_TAC; ALL_TAC] THEN
    EXISTS_TAC `INL (B,x11,x12):(num->num)#num#num+(num->num)` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[GSYM NOT_LT]; REWRITE_TAC[]] THEN
    DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`B:num->num`; `x11:num`; `x12:num`; `x13:num`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k + 2 <= depth /\ SUC k <= depth - 1 /\ k <= 5`
  STRIP_ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `2 EXP k <= 2 EXP 5` MP_TAC THENL
   [ASM_REWRITE_TAC[LE_EXP; ARITH]; CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC]
  THEN
  SUBGOAL_THEN `WADD x14 102400 = 102400 + (k + 2) /\
                WADD x14 1 = SUC k + 2 /\ WMUL x15 2 = 2 EXP SUC k /\
                102400 + (k + 2) < 1065536`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[WADD; WMUL; EXP] THEN
    REPEAT CONJ_TAC THEN TRY NARITH_TAC THEN
    W(fun (_,w) -> MP_TAC(PART_MATCH (lhs o rand) MOD_LT (lhs w))) THEN
    NARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (102400 + (k + 2)) = IW (ch (k + 2))`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o el 6 o CONJUNCTS o
                GEN_REWRITE_RULE I [CODES_AT]) THEN
    REWRITE_TAC[SCRATCH] THEN DISCH_THEN(MP_TAC o SPEC `102400 + (k + 2)`) THEN
    ANTS_TAC THENL [NARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ALL CODE_OK (CODES col ch k) /\
                ALL CODE_OK (CODES col ch (SUC k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC CODES_PREFIX THEN
    EXISTS_TAC `depth - 1` THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A0:num->num`; `B:num->num`; `CODES col ch k`;
                 `(ch:num->int) (k + 2)`; `x11:num`; `x12:num`]
    INNER_LOOP) THEN
  REWRITE_TAC[LENGTH_CODES; GSYM(CONJUNCT2 CODES)] THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[CODES; ALL_APPEND]) THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN
    `r:(num->num)#num#num#num+(num->num)`
    (CONJUNCTS_THEN2 (LABEL_TAC "r") MP_TAC)) THEN
  SUBGOAL_THEN `x14 <= depth` ASSUME_TAC THENL [NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(if x14 <= depth
       then if WADD x14 102400 < 1065536
            then OBIND
                 (stillreal_75 x15 (B (WADD x14 102400)) (B,0,x11,x12,x13))
                 (SUMCASE
                  (\(A,x11,x12,x13).
                       SOME (INL (A,x11,x12,x13,WADD x14 1,WMUL x15 2)))
                 (\A. SOME (INR (INR A))))
            else NONE
       else SOME (INR (INL (B,x11,x12)))) =
     SUMCASE (\(A,x11,x12,x13).
         SOME (INL (A,x11,x12,x13,SUC k + 2,2 EXP SUC k)))
       (\A. SOME (INR (INR A))) (r:(num->num)#num#num#num+(num->num))`
  (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[OBIND] THEN
    USE_THEN "r" (fun th -> REWRITE_TAC[th; OBIND]); ALL_TAC] THEN
  DISCH_THEN(DISJ_CASES_THEN2
   (X_CHOOSE_THEN `C:num->num` (X_CHOOSE_THEN `n':num` (X_CHOOSE_THEN `p':num`
     (X_CHOOSE_THEN `m':num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))))
   (X_CHOOSE_THEN `C:num->num` (CONJUNCTS_THEN2 SUBST1_TAC
     (CONJUNCTS_THEN ASSUME_TAC)))) THENL
   [DISJ1_TAC THEN
    EXISTS_TAC `C:num->num,n':num,p':num,m':num,SUC k + 2,2 EXP SUC k` THEN
    REWRITE_TAC[SUMCASE] THEN CONJ_TAC THENL [ALL_TAC; NARITH_TAC] THEN
    EXISTS_TAC `SUC k` THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `m' = 2 EXP SUC k` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [CODES_AT]) THEN
      REWRITE_TAC[LENGTH_CODES]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    DISJ2_TAC THEN EXISTS_TAC `INR C:(num->num)#num#num+(num->num)` THEN
    REWRITE_TAC[SUMCASE] THEN DISJ2_TAC THEN EXISTS_TAC `C:num->num` THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\e. ~((A0:num->num) (LIVEIX e) = 0)`; `col:int`;
      `ch:num->int`; `SUC k`; `depth - 1`] CODES_PREFIX) THEN
    ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[CODES; ALL_APPEND] THEN ASM_REWRITE_TAC[]]);;

(* the marking: both loops, after which every code has marked its place *)

let MARKER = new_definition
 `MARKER f B v n <=>
    !A0 xs. LENGTH xs = n /\ (!k. k < n ==> A0 (B + k) = EL k xs) /\
            (!k. k < n ==> EL k xs <= 797161)
            ==> ?A'. ITER f (A0,0) = SOME A' /\
                     !i. A' i = if ?x. MEM x xs /\ i = 200000 + x
                                then WOR (A0 i) v else A0 i`;;

let marker k =
  let th = sr_def ("_" ^ k ^ "_body") in
  let th = MATCH_MP MARK_LOOP (GENL [`A:num->num`; `x14:num`] th) in
  REWRITE_RULE[GSYM MARKER; ETA_AX] th;;

let MARKER_NEG2 = marker "115" and MARKER_NNEG2 = marker "126"
and MARKER_NEG8 = marker "92" and MARKER_NNEG4 = marker "103";;

let MARKS = new_definition
 `MARKS (P:int->bool) L v A =
    \i. if ?e. MEM e L /\ P e /\ i = LIVEIX e then WOR (A i) v else A i`;;

let MEM_NEGS = prove
 (`(!L i. (?x. MEM x (MAP (\e. num_of_int (abs e)) (NEGS L)) /\
               i = 200000 + x) <=>
          (?e. MEM e L /\ ~(&0 <= e) /\ i = LIVEIX e)) /\
   (!L i. (?x. MEM x (MAP (\e. num_of_int (abs e)) (NNEGS L)) /\
               i = 200000 + x) <=>
          (?e. MEM e L /\ &0 <= e /\ i = LIVEIX e))`,
  REWRITE_TAC[NEGS; NNEGS; MEM_MAP; MEM_FILTER; LIVEIX] THEN MESON_TAC[]);;

let ALL_EL_OK = prove
 (`!P L. ALL CODE_OK L
         ==> !k. k < LENGTH (FILTER P L) ==> CODE_OK (EL k (FILTER P L))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `MEM (EL k (FILTER P L)) (FILTER P (L:int list))` MP_TAC THENL
   [ASM_SIMP_TAC[MEM_EL]; REWRITE_TAC[MEM_FILTER]] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[GSYM ALL_MEM]) THEN ASM_SIMP_TAC[]);;

let TWO_MARKS = prove
 (`!f g v w A0 A n p m L.
     MARKER f 102600 v n /\ MARKER g 102700 w p /\
     CODES_AT A0 A n p m L /\ ALL CODE_OK L /\ LENGTH L <= 64
     ==> ?A1 A2. ITER f (A,0) = SOME A1 /\ ITER g (A1,0) = SOME A2 /\
                 !i. ~(102500 <= i /\ i < 102800)
                     ==> A2 i = MARKS (\e. &0 <= e) L w
                                  (MARKS (\e. ~(&0 <= e)) L v A0) i`,
  REWRITE_TAC[CODES_AT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhand (concl th) = `n:num`))
  THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> lhand (concl th) = `p:num`))
  THEN
  MP_TAC(ISPECL [`\e:int. ~(&0 <= e)`; `L:int list`] FILTER_LE) THEN
  MP_TAC(ISPECL [`\e:int. &0 <= e`; `L:int list`] FILTER_LE) THEN
  MP_TAC(ISPECL [`\e:int. ~(&0 <= e)`; `L:int list`] ALL_EL_OK) THEN
  MP_TAC(ISPECL [`\e:int. &0 <= e`; `L:int list`] ALL_EL_OK) THEN
  ASM_REWRITE_TAC[GSYM NEGS; GSYM NNEGS] THEN REPEAT DISCH_TAC THEN
  UNDISCH_TAC `MARKER f 102600 v (LENGTH (NEGS L))` THEN
  REWRITE_TAC[MARKER] THEN
  DISCH_THEN(MP_TAC o SPECL [`A:num->num`;
    `MAP (\e:int. num_of_int (abs e)) (NEGS L)`]) THEN
  REWRITE_TAC[LENGTH_MAP; MEM_NEGS] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EL_MAP; ABS_OK]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A1:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "A1"))) THEN
  UNDISCH_TAC `MARKER g 102700 w (LENGTH (NNEGS L))` THEN
  REWRITE_TAC[MARKER] THEN
  DISCH_THEN(MP_TAC o SPECL [`A1:num->num`;
    `MAP (\e:int. num_of_int (abs e)) (NNEGS L)`]) THEN
  REWRITE_TAC[LENGTH_MAP; MEM_NEGS] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[EL_MAP; ABS_OK] THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o check (is_exists o concl)) THEN
    REWRITE_TAC[LIVEIX] THEN NARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A2:num->num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "A2"))) THEN
  MAP_EVERY EXISTS_TAC [`A1:num->num`; `A2:num->num`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(A:num->num) i = A0 i` ASSUME_TAC THENL
   [UNDISCH_TAC `SCRATCH A0 A` THEN REWRITE_TAC[SCRATCH] THEN
    DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  USE_THEN "A2" (fun th -> REWRITE_TAC[th]) THEN
  USE_THEN "A1" (fun th -> REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[MARKS]);;

(* what the marks are: with on = 0 all codes give 2, otherwise 8 for the     *)
(* negative and 4 for the other ones                                         *)

let MARKED = new_definition
 `MARKED A L on =
    if on = 0 then MARKS (\e. T) L 2 A
    else MARKS (\e. &0 <= e) L 4 (MARKS (\e. ~(&0 <= e)) L 8 A)`;;

let MARKS_BOTH = prove
 (`!L v A. MARKS (\e. &0 <= e) L v (MARKS (\e. ~(&0 <= e)) L v A) =
           MARKS (\e. T) L v A`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; MARKS] THEN
  X_GEN_TAC `i:num` THEN
  MAP_EVERY ASM_CASES_TAC
   [`?e. MEM e L /\ &0 <= e /\ i = LIVEIX e`;
    `?e. MEM e L /\ ~(&0 <= e) /\ i = LIVEIX e`] THEN
  ASM_REWRITE_TAC[WOR_IDEM] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* the function: 0 if some code is dead (then live is unchanged), otherwise  *)
(* 1 and the codes are marked; only the scratch memory changes besides       *)

let STILLREAL = prove
 (`!A ch col depth on.
     depth <= 7 /\
     (!i. 2 <= i /\ i <= depth ==> A (102400 + i) = IW (ch i)) /\
     ALL CODE_OK (CODES col ch (depth - 1))
     ==> ?A' v. stillreal A (IW col) depth on = SOME (A',v) /\
                if ALL (\e. ~(A (LIVEIX e) = 0)) (CODES col ch (depth - 1))
                then v = 1 /\
                     SCRATCH (MARKED A (CODES col ch (depth - 1)) on) A'
                else v = 0 /\ SCRATCH A A'`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`CODE_OK`; `col:int`; `ch:num->int`; `0`; `depth - 1`]
    CODES_PREFIX) THEN
  ASM_REWRITE_TAC[LE_0; CODES; ALL] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\e. ~((A:num->num) (LIVEIX e) = 0)`; `col:int`;
    `ch:num->int`; `0`; `depth - 1`] CODES_PREFIX) THEN
  REWRITE_TAC[LE_0; CODES; ALL] THEN DISCH_TAC THEN
  SUBGOAL_THEN `stillreal A (IW col) depth on =
     if A (LIVEIX col) = 0 then SOME (A,0) else
     if &0 <= col
     then stillreal_35 (UPD A 102700 (IW col)) (IW col) depth on 0 1
     else stillreal_35 (UPD A 102600 (num_of_int (abs col)))
                       (IW col) depth on 1 0`
  SUBST1_TAC THENL
   [REWRITE_TAC[sr_def ""] THEN ASM_SIMP_TAC[IW_LT31] THEN
    ASM_CASES_TAC `&0:int <= col` THEN
    ASM_SIMP_TAC[IX_POS; IX_NEG; NEG_WORD; LIVEIX_LT]; ALL_TAC] THEN
  ASM_CASES_TAC `(A:num->num) (LIVEIX col) = 0` THENL
   [ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`A:num->num`; `0`] THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; REWRITE_TAC[SCRATCH]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?B n p. CODES_AT A (UPD B 102500 (IW col)) n p 1 [col] /\
     (if &0 <= col
      then stillreal_35 (UPD A 102700 (IW col)) (IW col) depth on 0 1
      else stillreal_35 (UPD A 102600 (num_of_int (abs col)))
                       (IW col) depth on 1 0) =
     stillreal_35 B (IW col) depth on n p`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `&0:int <= col` THENL
     [MAP_EVERY EXISTS_TAC [`UPD A 102700 (IW col)`; `0`; `1`] THEN
      MP_TAC(SPECL [`A:num->num`; `A:num->num`; `0`; `0`; `0`; `[]:int list`;
                    `col:int`] CODES_NNEG);
      MAP_EVERY EXISTS_TAC [`UPD A 102600 (num_of_int (abs col))`; `1`; `0`]
      THEN
      MP_TAC(SPECL [`A:num->num`; `A:num->num`; `0`; `0`; `0`; `[]:int list`;
                    `col:int`] CODES_NEG)] THEN
    ASM_REWRITE_TAC[CODES_NIL; APPEND; ARITH]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[sr_def "_35"] THEN
  MP_TAC(ISPECL [`A:num->num`; `UPD B 102500 (IW col)`; `ch:num->int`;
    `col:int`; `depth:num`; `n:num`; `p:num`] OUTER_LOOP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:(num->num)#num#num+(num->num)`
    (CONJUNCTS_THEN2 SUBST1_TAC
    (DISJ_CASES_THEN2
     (X_CHOOSE_THEN `C:num->num` (X_CHOOSE_THEN `n':num`
       (X_CHOOSE_THEN `p':num` (X_CHOOSE_THEN `m':num`
         (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)))))
     (X_CHOOSE_THEN `C:num->num` (CONJUNCTS_THEN2 SUBST1_TAC
       STRIP_ASSUME_TAC))))) THENL
   [REWRITE_TAC[OBIND; SUMCASE];
    REWRITE_TAC[OBIND; SUMCASE] THEN
    MAP_EVERY EXISTS_TAC [`C:num->num`; `0`] THEN
    ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `L = CODES col ch (depth - 1)` THEN
  SUBGOAL_THEN `LENGTH (L:int list) <= 64` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[LENGTH_CODES] THEN
    SUBGOAL_THEN `2 EXP (depth - 1) <= 2 EXP 6` MP_TAC THENL
     [REWRITE_TAC[LE_EXP; ARITH] THEN NARITH_TAC; ARITH_TAC]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CODES_AT]) THEN
  MP_TAC(ISPECL [`\e:int. ~(&0 <= e)`; `L:int list`] FILTER_LE) THEN
  MP_TAC(ISPECL [`\e:int. &0 <= e`; `L:int list`] FILTER_LE) THEN
  REWRITE_TAC[GSYM NEGS; GSYM NNEGS] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `102600 + n' <= 200000 /\ 102700 + p' <= 200000`
  STRIP_ASSUME_TAC THENL [CONJ_TAC THEN NARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\e. ~((A:num->num) (LIVEIX e) = 0)) L`
   (fun th -> REWRITE_TAC[th]) THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `on = 0` THENL
   [MP_TAC(ISPECL [`stillreal_115_body n'`; `stillreal_126_body p'`; `2`; `2`;
      `A:num->num`; `C:num->num`; `n':num`; `p':num`; `m':num`;
      `L:int list`] TWO_MARKS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MARKER_NEG2; MARKER_NNEG2]; ALL_TAC];
    MP_TAC(ISPECL [`stillreal_92_body n'`; `stillreal_103_body p'`; `8`; `4`;
      `A:num->num`; `C:num->num`; `n':num`; `p':num`; `m':num`;
      `L:int list`] TWO_MARKS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[MARKER_NEG8; MARKER_NNEG4]; ALL_TAC]] THEN
  STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq (concl th) &&
    mem (lhand (concl th)) [`n':num`; `p':num`]))) THEN
  ASM_REWRITE_TAC[sr_def "_115"; sr_def "_126"; sr_def "_92";
                  sr_def "_103"; OBIND] THEN
  MAP_EVERY EXISTS_TAC [`A2:num->num`; `1`] THEN
  ASM_REWRITE_TAC[SCRATCH; MARKED] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[MARKS_BOTH]) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The machine code: from its entry to its return.                           *)
(* ------------------------------------------------------------------------- *)

let stillreal_words = new_definition
 (mk_eq(`stillreal_words:num list`,
        rand (find (can (term_match [] `ARM_CODE (x:num list) k w`))
                   (hyp stillreal_sim))));;

let STILLREAL_ARM = prove
 (`!code c b A ch col depth on r z cf s.
     ARM_PLACE code 1065536 c b /\
     ARM_CODE code 1219 stillreal_words /\
     depth <= 7 /\
     (!i. 2 <= i /\ i <= depth ==> A (102400 + i) = IW (ch i)) /\
     ALL CODE_OK (CODES col ch (depth - 1)) /\
     ARM_AT c b 1065536 r [0;1;4;5;6;7;8;11;12;13;14;15;17;19]
       (1219,[0,IW col; 2,depth; 3,on; 9,b],A) z cf s
     ==> ?A' v s' z' cf'.
           ARM_STEPS code c b 1065536 s s' /\
           ARM_AT c b 1065536 r [0;1;4;5;6;7;8;11;12;13;14;15;17;19]
             (1348,[0,v],A') z' cf' s' /\
           (if ALL (\e. ~(A (LIVEIX e) = 0)) (CODES col ch (depth - 1))
            then v = 1 /\ SCRATCH (MARKED A (CODES col ch (depth - 1)) on) A'
            else v = 0 /\ SCRATCH A A')`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`A:num->num`; `ch:num->int`; `col:int`; `depth:num`;
                `on:num`] STILLREAL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A':num->num` (X_CHOOSE_THEN `v:num`
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(INST [`IW col`,`x0:num`; `depth:num`,`x2:num`; `on:num`,`x3:num`]
    (REWRITE_RULE[GSYM stillreal_words] (DISCH_ALL stillreal_sim))) THEN
  ASM_REWRITE_TAC[ARM_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`r:num->num`; `s:astate`;
                             `(A':num->num),(v:num)`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s':astate` (X_CHOOSE_THEN `z':bool`
    (X_CHOOSE_THEN `cf':bool` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`A':num->num`; `v:num`; `s':astate`; `z':bool`;
                        `cf':bool`] THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

(* the words are at instruction 1219 of the straight port *)

let ARM_CODE_APPEND = prove
 (`!ws l1 l2:num list.
     ARM_CODE (APPEND l1 (APPEND ws l2)) (LENGTH l1) ws`,
  LIST_INDUCT_TAC THEN REPEAT GEN_TAC THEN REWRITE_TAC[ARM_CODE] THEN
  REWRITE_TAC[APPEND; LENGTH_APPEND; LENGTH; EL_APPEND; LT_REFL; SUB_REFL;
              EL; HD; LT_0] THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND l1 [h:num]`; `l2:num list`]) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH; GSYM APPEND_ASSOC; APPEND]);;

let straight_code = new_definition
 (mk_eq(`straight_code:num list`,
        mk_list(map mk_numeral sr_words,`:num`)));;

let rec sr_length tm =
  (GEN_REWRITE_CONV I [CONJUNCT1 LENGTH] ORELSEC
   (GEN_REWRITE_CONV I [CONJUNCT2 LENGTH] THENC RAND_CONV sr_length THENC
    NUM_SUC_CONV)) tm;;

let STRAIGHT_STILLREAL = prove
 (`ARM_CODE straight_code 1219 stillreal_words`,
  let l1,l = chop_list 1219 sr_words in
  let ws,l2 = chop_list 130 l in
  let lt l = mk_list(map mk_numeral l,`:num`) in
  let th = SPECL [lt ws; lt l1; lt l2] ARM_CODE_APPEND in
  let th = CONV_RULE (RATOR_CONV (RAND_CONV sr_length) THENC
    RATOR_CONV (RATOR_CONV (RAND_CONV
      (RAND_CONV dc_append THENC dc_append)))) th in
  REWRITE_TAC[straight_code; stillreal_words] THEN ACCEPT_TAC th);;

let STRAIGHT_STILLREAL_ARM =
  REWRITE_RULE[STRAIGHT_STILLREAL]
    (SPEC `straight_code` STILLREAL_ARM);;
