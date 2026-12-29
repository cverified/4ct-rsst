(* ========================================================================= *)
(* (3.2) of RSST: every good configuration is D-reducible or has a contract  *)
(* with at most four edges.  The program port/src/verified.c is run as ARM   *)
(* code by the rule ARM_COMPUTE; that it halts normally with 0 implies (3.2) *)
(* by the theorem about the machine code (MAIN) and the check of its data    *)
(* (TABLE_DATA).  The only hypothesis is ARM_COMPUTATION.                    *)
(* ========================================================================= *)

needs "verify.ml";;
needs "tabledata.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The machine is deterministic: a run that halts is the only one.           *)
(* ------------------------------------------------------------------------- *)

let STEP_FUN = prove
 (`!code c b size s t u. ARM_STEP code c b size s t /\
                         ARM_STEP code c b size s u ==> t = u`,
  REWRITE_TAC[arm_def "ARM_STEP"] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `SOME (t:astate) = SOME u` MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[injectivity "option"]]);;

let HALTED_NO_STEP = prove
 (`!code c b size s t. ARM_HALTED code c s ==> ~ARM_STEP code c b size s t`,
  REWRITE_TAC[arm_def "ARM_HALTED"; arm_def "ARM_STEP";
              arm_def "ARM_FETCH"] THEN
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LT_REFL; arm_def "ARM_EXEC"; distinctness "option"]);;

let RUN_UNIQUE = prove
 (`!code c b size s u. ARM_STEPS code c b size s u
     ==> ARM_HALTED code c u
         ==> !t. ARM_STEPS code c b size s t ==> ARM_STEPS code c b size t u`,
  MATCH_MP_TAC ARM_STEPS_INDUCT THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN
    ASM_MESON_TAC[HALTED_NO_STEP; ARM_STEPS_RULES]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN X_GEN_TAC `t:astate` THEN
  GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN STRIP_TAC THENL
   [ASM_MESON_TAC[ARM_STEPS_RULES; STEP_FUN];
    ASM_MESON_TAC[STEP_FUN]]);;

let RUN_HALTED = prove
 (`!code c b size s u. ARM_STEPS code c b size s u ==> ARM_HALTED code c s
                       ==> u = s`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN
  MESON_TAC[HALTED_NO_STEP]);;

(* ------------------------------------------------------------------------- *)
(* The program from the first instruction, a jump to main.                   *)
(* ------------------------------------------------------------------------- *)

let WORDS_EL = prove
 (`!l s a. ARM_WORDS s a l
           ==> !i. i < LENGTH l ==> ARM_MEM s (a + 8 * i) = EL i l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[arm_def "ARM_WORDS"; LENGTH; LT] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[GSYM LT] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[EL; HD; TL; MULT_CLAUSES; ADD_CLAUSES;
                                  LT_SUC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPECL [`s:astate`; `a + 8`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[ADD_ASSOC]);;

(* LENGTH and the size of the words of a long list, from the end             *)

let list_tails =
  let rec go acc tm =
    if is_comb tm then go ((lhand tm,rand tm)::acc) (rand tm) else acc in
  go [];;

let WORD_LENGTH_CONV =
  let h = `h:num` and t = `t:num list` and i = `i:num` and n = `n:num` in
  let step = INST_TYPE [`:num`,`:B`] tb_length in
  let one (th,k) (x,tl) =
    tb_mps (INST [x,h; tl,t; rand(concl th),i; mk_small_numeral (k + 1),n]
              step) [th; NUM_ADD_CONV (mk_binop `(+):num->num->num`
                                         (rand(concl th)) `1`)],k + 1 in
  fun tm -> fst (List.fold_left one
                   (prove(`LENGTH ([]:num list) = 0`,REWRITE_TAC[LENGTH]),0)
                   (list_tails (rand tm)));;

let WORDS_SMALL =
  let nil,cons = (CONJ_PAIR o prove)
   (`ALL (\w. w < 18446744073709551616) [] /\
     ((h < 18446744073709551616 <=> T) ==>
      ALL (\w. w < 18446744073709551616) t ==>
      ALL (\w. w < 18446744073709551616) (CONS h t))`,
    SIMP_TAC[ALL]) in
  let h = `h:num` and t = `t:num list`
  and less = `(<):num->num->bool` and top = `18446744073709551616` in
  let lt = tb_memo (fun x -> NUM_LT_CONV (mk_binop less x top)) in
  let one th (x,tl) = tb_mps (INST [x,h; tl,t] cons) [lt x; th] in
  fun l -> List.fold_left one nil (list_tails l);;

let CODE_LENGTH =
  let len = `LENGTH:num list->num` in
  let th = TRANS (AP_TERM len (ASSUME `code = verified_code`))
                 (AP_TERM len verified_code) in
  TRANS th (WORD_LENGTH_CONV (rand(concl th)));;

let PROGRAM_SIM =
  let b = MATCH_MP SIM_B (ASSUME `ARM_PLACE code 32065536 c b`) in
  let b = MATCH_MP (MATCH_MP b (snd vf_prog.(0))) (fst vf_prog.(500)) in
  let b = MATCH_MP b (EQT_ELIM (NUM_REDUCE_CONV
    `2000 < 18446744073709551616 /\
     (4 * 0 + 2000 = 4 * 500 \/
      4 * 0 + 2000 = 4 * 500 + 18446744073709551616)`)) in
  MATCH_MP b main_sim;;

let INITIAL_AT = prove
 (`!size m code c b s data fr.
     8 * size = m /\ ARM_PLACE code size c b /\
     ARM_INITIAL code c [9,b; 10,b + 8 * size; 30,0] data b size s /\
     LENGTH data <= size /\ ALL (\w. w < 18446744073709551616) data
     ==> ARM_AT c b size (ARM_REG s) fr
           (0,[9,b; 10,WADD b m; 30,0],(\i. ARM_MEM s (b + 8 * i)))
           (ARM_Z s) (ARM_C s) s /\
         (!i. i < LENGTH data ==> ARM_MEM s (b + 8 * i) = EL i data) /\
         (!i. LENGTH data <= i /\ i < size
              ==> ARM_MEM s (b + 8 * i) = 0)`,
  REPEAT GEN_TAC THEN STRUCT_CASES_TAC (ISPEC `s:astate` (cases "astate")) THEN
  REWRITE_TAC[arm_def "ARM_INITIAL"; arm_def "ARM_REGS"; arm_def "ARM_PC";
              arm_def "ARM_REG"; arm_def "ARM_MEM"; arm_def "ARM_Z";
              arm_def "ARM_C"] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM)
    (CONJUNCTS_THEN2 ASSUME_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `b + 8 * size <= 1099511627776` ASSUME_TAC THENL
   [ASM_MESON_TAC[arm_def "ARM_PLACE"]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < LENGTH data ==> a4 (b + 8 * i) = EL i (data:num list)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP WORDS_EL) THEN
    REWRITE_TAC[arm_def "ARM_MEM"]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. LENGTH (data:num list) <= i /\ i < size
                    ==> a4 (b + 8 * i) = 0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARM_AT] THEN
  MAP_EVERY EXISTS_TAC [`a1:num->num`; `a4:num->num`] THEN
  REWRITE_TAC[MULT_CLAUSES; ADD_CLAUSES] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `WADD b (8 * size) = b + 8 * size` SUBST1_TAC THENL
     [REWRITE_TAC[WADD] THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[MEM; PAIR_EQ] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i < LENGTH (data:num list)` THENL
   [ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ALL (\w. w < 18446744073709551616) data` THEN
    REWRITE_TAC[GSYM ALL_EL] THEN ASM_SIMP_TAC[];
    SUBGOAL_THEN `(a4:num->num) (b + 8 * i) = 0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[GSYM NOT_LT];
      ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Every run ends, and if it ends with 0 all configurations are reducible.   *)
(* ------------------------------------------------------------------------- *)

let PROGRAM_RUN = prove
 (`!code c b s data Cs.
     code = verified_code /\ ARM_PLACE code 32065536 c b /\
     ARM_INITIAL code c [9,b; 10,b + 8 * 32065536; 30,0] data b 32065536 s /\
     LENGTH data <= 100000 /\ ALL (\w. w < 18446744073709551616) data /\
     DATA Cs data
     ==> ?t. ARM_STEPS code c b 32065536 s t /\ ARM_HALTED code c t /\
             (ARM_REG t 0 = 0 ==> ALL REDUCED Cs)`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[IMP_CONJ] THEN
  DISCH_THEN SUBST1_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`32065536`; `256524288`; `verified_code`; `c:num`; `b:num`;
    `s:astate`; `data:num list`; rand(rator(rator(rator(rator(rator
      (concl PROGRAM_SIM))))))] INITIAL_AT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `A = \i. ARM_MEM s (b + 8 * i)` THEN
  SUBGOAL_THEN `(!i. i < LENGTH data ==> A i = EL i (data:num list)) /\
                (!i. LENGTH data <= i /\ i < 32065536 ==> A i = 0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`Cs:(num#(num#num)list#(num list)list)list`;
                `data:num list`; `A:num->num`; `0`] DATA_CHAIN) THEN
  ASM_REWRITE_TAC[SUF; ADD_CLAUSES] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num list` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`A:num->num`; `A:num->num`; `l:num list`; `0`; `b:num`;
                `c:num`] MAIN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `main A 0 b c = NONE \/ ?B v. main A 0 b c = SOME (B,v)`
    (DISJ_CASES_THEN2 SUBST1_TAC (X_CHOOSE_THEN `B:num->num`
      (X_CHOOSE_THEN `v:num` ASSUME_TAC))) THENL
   [MP_TAC(ISPEC `main A 0 b c` (cases "option")) THEN
    MESON_TAC[PAIR_SURJECTIVE];
    REWRITE_TAC[WP]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
  REWRITE_TAC[WP] THEN DISCH_TAC THEN
  MP_TAC(DISCH_ALL(INST [`verified_code`,`code:num list`; `0`,`x30:num`;
    `ARM_Z s`,`z:bool`; `ARM_C s`,`cf:bool`] PROGRAM_SIM)) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARM_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`ARM_REG s`; `s:astate`;
                             `(B:num->num),(v:num)`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:astate` (X_CHOOSE_THEN `z':bool`
    (X_CHOOSE_THEN `cf':bool` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  CONV_TAC(LAND_CONV(ONCE_DEPTH_CONV GEN_BETA_CONV)) THEN
  REWRITE_TAC[ARM_AT] THEN STRIP_TAC THEN
  EXISTS_TAC `t:astate` THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    REWRITE_TAC[arm_def "ARM_HALTED"] THEN
    ASM_REWRITE_TAC[arm_def "ARM_PC"] THEN
    REWRITE_TAC[PROVE_HYP (REFL `verified_code`)
      (INST [`verified_code`,`code:num list`] CODE_LENGTH)];
    DISCH_TAC THEN SUBGOAL_THEN `v = 0` ASSUME_TAC THENL
     [ALL_TAC; ASM_MESON_TAC[]] THEN
    UNDISCH_TAC `ARM_REG t 0 = 0` THEN
    ASM_REWRITE_TAC[arm_def "ARM_REG"] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `v:num`] o check (fun th ->
      can (find_term ((=) `MEM:num#num->(num#num)list->bool`))
          (concl th))) THEN
    REWRITE_TAC[MEM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The safety theorem for the rule, and what its result means.               *)
(* ------------------------------------------------------------------------- *)

let PROGRAM_SAFE = prove
 (`!code data Cs.
     code = verified_code /\ LENGTH data <= 100000 /\
     ALL (\w. w < 18446744073709551616) data /\ DATA Cs data
     ==> !c b. ARM_PLACE code 32065536 c b
               ==> !s s'. ARM_INITIAL code c
                            [9,b; 10,b + 8 * 32065536; 30,0]
                            data b 32065536 s /\
                          ARM_STEPS code c b 32065536 s s'
                          ==> ARM_HALTED code c s' \/
                              ?s''. ARM_STEP code c b 32065536 s' s''`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`code:num list`; `c:num`; `b:num`; `s:astate`;
    `data:num list`; `Cs:(num#(num#num)list#(num list)list)list`]
    PROGRAM_RUN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:astate` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ARM_STEPS code c b 32065536 s' t` MP_TAC THENL
   [ASM_MESON_TAC[RUN_UNIQUE]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ARM_STEPS_CASES] THEN ASM_MESON_TAC[]);;

let PROGRAM_RESULT = prove
 (`!code data Cs c b lo.
     (code = verified_code /\ LENGTH data <= 100000 /\
      ALL (\w. w < 18446744073709551616) data /\ DATA Cs data) /\
     ARM_PLACE code 32065536 c b /\
     (?s s'. ARM_INITIAL code c [9,b; 10,b + 8 * 32065536; 30,0]
               data b 32065536 s /\
             ARM_STEPS code c b 32065536 s s' /\
             ARM_HALTED code c s' /\ ARM_REGS s' [0,0] /\
             ARM_MEM s' lo = LENGTH ([]:num list) /\
             ARM_WORDS s' (lo + 8) [])
     ==> ALL REDUCED Cs`,
  REWRITE_TAC[arm_def "ARM_REGS"] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`code:num list`; `c:num`; `b:num`; `s:astate`;
    `data:num list`; `Cs:(num#(num#num)list#(num list)list)list`]
    PROGRAM_RUN) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:astate` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `ARM_STEPS code c b 32065536 s' t` ASSUME_TAC THENL
   [ASM_MESON_TAC[RUN_UNIQUE]; ALL_TAC] THEN
  SUBGOAL_THEN `t:astate = s'` SUBST_ALL_TAC THENL
   [ASM_MESON_TAC[RUN_HALTED]; ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The run (about 70 seconds) and (3.2).                                     *)
(* ------------------------------------------------------------------------- *)

let RUN_READY =
  let data = rand(concl TABLE_DATA) in
  let len = WORD_LENGTH_CONV (mk_comb(`LENGTH:num list->num`,data)) in
  let le = `(<=):num->num->bool` and top = `100000` in
  let small = TRANS (AP_THM (AP_TERM le len) top)
                (NUM_LE_CONV (mk_binop le (rand(concl len)) top)) in
  end_itlist CONJ [SYM verified_code; EQT_ELIM small; WORDS_SMALL data;
                   TABLE_DATA];;

let RUN_SPEC th =
  SPECL [rand(concl verified_code); rand(concl TABLE_DATA);
         rand(rator(concl TABLE_DATA))] th;;

let RUN_RESULT =
  ARM_COMPUTE (MP (RUN_SPEC PROGRAM_SAFE) RUN_READY)
    `[0]` `b + 8 * 32000000`;;

let ALL_REDUCED =
  let ini = lhand(snd(strip_exists(concl RUN_RESULT))) in
  let args = snd(strip_comb ini) in
  let c = el 1 args and b = el 4 args in
  let lo = vsubst [b,`b:num`] `b + 8 * 32000000` in
  let th = SPECL [c; b; lo] (RUN_SPEC PROGRAM_RESULT) in
  let place = lhand(rand(lhand(concl th))) in
  let ok = prove(subst [`verified_code`,rand(concl verified_code)] place,
    REWRITE_TAC[arm_def "ARM_PLACE";
      PROVE_HYP (REFL `verified_code`)
        (INST [`verified_code`,`code:num list`] CODE_LENGTH)] THEN
    CONV_TAC NUM_REDUCE_CONV) in
  let app = rator(rator(rator(rator place))) in
  let eq = AP_THM (AP_THM (AP_THM (AP_TERM app verified_code)
                                  `32065536`) c) b in
  MP th (CONJ RUN_READY (CONJ (EQ_MP eq ok) RUN_RESULT));;

let RSST_3_2 =
  let all = MP GOOD_REDUCED ALL_REDUCED in
  let reduced = prove
   (`!C. (!x. MEM x GOOD ==> REDUCED x) ==> MEM C GOOD
         ==> if THICK C = [] then D_REDUCIBLE C
             else LENGTH (THICK C) <= 4 /\ CONTRACT C (THICK C)`,
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REDUCED] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]) in
  GEN_ALL(MP (SPEC_ALL reduced) all);;

if hyp RSST_3_2 <> [`ARM_COMPUTATION`] || frees (concl RSST_3_2) <> []
then failwith "RSST_3_2: other hypotheses";;

type_invention_error := false;;
