(* ========================================================================= *)
(* Decompilation of ARM code into logic: the theory (see decomp.ml for the   *)
(* tool).  Words are nums below 2 EXP 64.                                    *)
(*                                                                           *)
(* A description (k,l,A) of a state at instruction k: l is a list of         *)
(* (register, value) pairs that hold and A the data memory as an array of    *)
(* words (A i is the word at b + 8 * i).  ARM_AT adds the flags, that all    *)
(* these values are words, and that the registers not in the list fr have    *)
(* the values of the register file r (the frame).                            *)
(*                                                                           *)
(* ARM_SIM code c b size fr X T d z cf: if the option T is SOME e, then from *)
(* any state with description d (and flags z, cf) the code reaches a state   *)
(* with description X e, changing only the registers in fr.  So T is what    *)
(* the code computes; it is NONE where the code would fault or not halt.     *)
(* The rules below go backwards through the code, one per instruction.       *)
(* ========================================================================= *)

needs "arm_tools.ml";;

(* ------------------------------------------------------------------------- *)
(* Word operations on nums.                                                  *)
(* ------------------------------------------------------------------------- *)

let WADD = new_definition `WADD x y = (x + y) MOD 18446744073709551616`;;
let WSUB = new_definition
 `WSUB x y = (x + (18446744073709551616 - y MOD 18446744073709551616))
             MOD 18446744073709551616`;;
let WMUL = new_definition `WMUL x y = (x * y) MOD 18446744073709551616`;;
let WSHL = new_definition
 `WSHL x y = (x * 2 EXP (y MOD 64)) MOD 18446744073709551616`;;
let WSHR = new_definition `WSHR x y = x DIV 2 EXP (y MOD 64)`;;
let WAND = new_definition `WAND x y = ARM_BITS (/\) 64 x y`;;
let WOR = new_definition `WOR x y = ARM_BITS (\/) 64 x y`;;
let WXOR = new_definition `WXOR x y = ARM_BITS (\p q. ~(p <=> q)) 64 x y`;;

let UPD = new_definition
 `UPD (A:num->num) i x = \j. if j = i then x else A j`;;

let MOD_WORD = prove
 (`!n. n MOD 18446744073709551616 < 18446744073709551616`,
  REWRITE_TAC[MOD_LT_EQ] THEN ARITH_TAC);;

let ARM_BITS_LT = prove
 (`!f k x y. ARM_BITS f k x y < 2 EXP k`,
  GEN_TAC THEN INDUCT_TAC THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[arm_def "ARM_BITS"; EXP] THENL [ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x DIV 2`; `y DIV 2`]) THEN
  COND_CASES_TAC THEN ARITH_TAC);;

let BITS64_LT = prove
 (`!f x y. ARM_BITS f 64 x y < 18446744073709551616`,
  MP_TAC(SPECL [`f:bool->bool->bool`; `64`] ARM_BITS_LT) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EXP_CONV) THEN MESON_TAC[ARM_BITS_LT;
    NUM_REDUCE_CONV `2 EXP 64`]);;

let DIV_LE' = prove
 (`!m n. m DIV n <= m`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 0` THEN
  ASM_REWRITE_TAC[DIV_ZERO; LE_0; DIV_LE]);;

let WORD_LT = prove
 (`(!x y. WADD x y < 18446744073709551616) /\
   (!x y. WSUB x y < 18446744073709551616) /\
   (!x y. WMUL x y < 18446744073709551616) /\
   (!x y. WSHL x y < 18446744073709551616) /\
   (!x y. WAND x y < 18446744073709551616) /\
   (!x y. WOR x y < 18446744073709551616) /\
   (!x y. WXOR x y < 18446744073709551616) /\
   (!x y. x < 18446744073709551616 ==> WSHR x y < 18446744073709551616)`,
  REWRITE_TAC[WADD; WSUB; WMUL; WSHL; WAND; WOR; WXOR; WSHR; MOD_WORD;
              BITS64_LT] THEN
  MESON_TAC[LET_TRANS; DIV_LE']);;

(* bitwise operations: identities *)

let BITS_ID = prove
 (`!k x. x < 2 EXP k ==> ARM_BITS (\/) k 0 x = x /\ ARM_BITS (\/) k x 0 = x`,
  INDUCT_TAC THEN REWRITE_TAC[EXP; arm_def "ARM_BITS"] THENL
   [ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x DIV 2`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `0 DIV 2 = 0`; ARITH_ODD] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(SPECL [`x:num`; `2`] DIVISION) THEN REWRITE_TAC[ODD_MOD] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let LOGIC_MOV = prove
 (`!x. x < 18446744073709551616 ==> ARM_LOGIC 1 0 x = x`,
  REWRITE_TAC[arm_def "ARM_LOGIC"] THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`64`; `x:num`] BITS_ID) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_EXP_CONV) THEN ASM_SIMP_TAC[]);;

(* and with the masks 2^k - 1 and 2^64 - 2^s *)

let BITS_AND_LOW = prove
 (`!n k x. k <= n ==> ARM_BITS (/\) n x (2 EXP k - 1) = x MOD 2 EXP k`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [SIMP_TAC[LE; EXP; arm_def "ARM_BITS"; MOD_1]; ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THENL
   [REWRITE_TAC[EXP; MOD_1; SUB_REFL] THEN DISCH_TAC THEN
    REWRITE_TAC[arm_def "ARM_BITS"; ARITH_ODD] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `x DIV 2`]) THEN
    REWRITE_TAC[EXP; MOD_1; SUB_REFL; LE_0; ARITH_RULE `0 DIV 2 = 0`] THEN
    ARITH_TAC;
    REWRITE_TAC[LE_SUC] THEN DISCH_TAC THEN
    REWRITE_TAC[arm_def "ARM_BITS"] THEN
    SUBGOAL_THEN `(2 EXP SUC n' - 1) DIV 2 = 2 EXP n' - 1 /\
                  ODD(2 EXP SUC n' - 1)` (fun th -> REWRITE_TAC[th]) THENL
     [MP_TAC(SPECL [`2`; `n':num`] EXP_EQ_0) THEN REWRITE_TAC[EXP] THEN
      SPEC_TAC(`2 EXP n'`,`p:num`) THEN GEN_TAC THEN
      STRUCT_CASES_TAC(SPEC `p:num` num_CASES) THEN
      REWRITE_TAC[ARITH_EQ; NOT_SUC;
                  ARITH_RULE `2 * SUC q - 1 = 2 * q + 1 /\ SUC q - 1 = q`;
                  ARITH_RULE `(2 * q + 1) DIV 2 = q`] THEN
      REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH_ODD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[EXP] THEN
    SIMP_TAC[MOD_MULT_MOD; ARITH_EQ; EXP_EQ_0] THEN
    REWRITE_TAC[ODD_MOD] THEN
    MP_TAC(SPECL [`x:num`; `2`] DIVISION) THEN COND_CASES_TAC THEN
    ASM_ARITH_TAC]);;

let BITS_AND_HIGH = prove
 (`!n s x. s <= n /\ x < 2 EXP n
           ==> ARM_BITS (/\) n x (2 EXP n - 2 EXP s) = x - x MOD 2 EXP s`,
  INDUCT_TAC THEN REPEAT GEN_TAC THENL
   [SIMP_TAC[LE; EXP; arm_def "ARM_BITS"; MOD_1; SUB_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  STRUCT_CASES_TAC(SPEC `s:num` num_CASES) THENL
   [REWRITE_TAC[EXP; MOD_1; SUB_0; LE_0] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`SUC n`; `SUC n`; `x:num`] BITS_AND_LOW) THEN
    REWRITE_TAC[LE_REFL; EXP] THEN
    ASM_SIMP_TAC[MOD_LT; GSYM EXP];
    REWRITE_TAC[LE_SUC] THEN STRIP_TAC THEN
    REWRITE_TAC[arm_def "ARM_BITS"] THEN
    SUBGOAL_THEN `(2 EXP SUC n - 2 EXP SUC n') DIV 2 = 2 EXP n - 2 EXP n' /\
                  ~ODD(2 EXP SUC n - 2 EXP SUC n')`
     (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[EXP; GSYM LEFT_SUB_DISTRIB; ODD_MULT; ARITH_ODD] THEN
      ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n':num`; `x DIV 2`]) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `x < 2 EXP SUC n` THEN
      REWRITE_TAC[EXP] THEN ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[EXP] THEN SIMP_TAC[MOD_MULT_MOD; ARITH_EQ; EXP_EQ_0] THEN
    MP_TAC(SPECL [`x:num`; `2`] DIVISION) THEN
    MP_TAC(SPECL [`x DIV 2`; `2 EXP n'`] MOD_LE) THEN ARITH_TAC]);;

(* the shifts by an immediate: ubfm *)

let ROR_LT = prove
 (`!r x. r <= 64 /\ x < 2 EXP 64 ==> ARM_ROR 64 x r < 2 EXP 64`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[arm_def "ARM_ROR"] THEN
  SUBGOAL_THEN `2 EXP 64 = 2 EXP r * 2 EXP (64 - r)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM EXP_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `x DIV 2 EXP r < 2 EXP (64 - r)` MP_TAC THENL
   [SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `x MOD 2 EXP r + 1 <= 2 EXP r` MP_TAC THENL
   [REWRITE_TAC[ARITH_RULE `a + 1 <= b <=> a < b`; MOD_LT_EQ; EXP_EQ_0;
                ARITH_EQ]; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST1_TAC THEN
  SPEC_TAC(`2 EXP (64 - r)`,`p:num`) THEN GEN_TAC THEN
  SPEC_TAC(`x MOD 2 EXP r`,`y:num`) THEN GEN_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `p:num` o MATCH_MP (MESON[LE_MULT_RCANCEL]
   `y + 1 <= e ==> !p. (y + 1) * p <= e * p`)) THEN
  ARITH_TAC);;

let DIV_WORD_LT = prove
 (`!r s x. r + s = 64 /\ x < 2 EXP 64 ==> x DIV 2 EXP r < 2 EXP s`,
  REPEAT STRIP_TAC THEN SIMP_TAC[RDIV_LT_EQ; EXP_EQ_0; ARITH_EQ] THEN
  ASM_REWRITE_TAC[GSYM EXP_ADD]);;

let UBFM_LSL = prove
 (`!r s x. r + s = 64 /\ x < 18446744073709551616
     ==> ARM_LOGIC 0 (ARM_LOGIC 0 (ARM_ROR 64 x r) (2 EXP 64 - 2 EXP s))
                     (2 EXP 64 - 1) = WMUL x (2 EXP s)`,
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 64`)] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[arm_def "ARM_LOGIC"; ARITH_EQ] THEN
  SUBGOAL_THEN `ARM_ROR 64 x r < 2 EXP 64 /\ s <= 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC ROR_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BITS_AND_HIGH; BITS_AND_LOW; LE_REFL] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ARM_ROR 64 x r - ARM_ROR 64 x r MOD 2 EXP s` THEN CONJ_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`r:num`; `s:num`; `x:num`] DIV_WORD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[arm_def "ARM_ROR"; WMUL] THEN
  SUBGOAL_THEN `64 - r = s` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; ONCE_REWRITE_RULE[ADD_SYM] MOD_MULT_ADD;
               ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD; MOD_LT; ADD_SUB2] THEN
  SUBGOAL_THEN `18446744073709551616 = 2 EXP r * 2 EXP s` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM EXP_ADD] THEN CONV_TAC NUM_REDUCE_CONV;
    REWRITE_TAC[MOD_MULT2; ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT2]]);;

let UBFM_LSR = prove
 (`!r s x. r + s = 64 /\ x < 18446744073709551616
     ==> ARM_LOGIC 0 (ARM_LOGIC 0 (ARM_ROR 64 x r) (2 EXP 64 - 1))
                     (2 EXP s - 1) = x DIV 2 EXP r`,
  REWRITE_TAC[SYM(NUM_REDUCE_CONV `2 EXP 64`)] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[arm_def "ARM_LOGIC"; ARITH_EQ] THEN
  SUBGOAL_THEN `ARM_ROR 64 x r < 2 EXP 64 /\ s <= 64` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC ROR_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BITS_AND_LOW; LE_REFL; MOD_LT] THEN
  MP_TAC(SPECL [`r:num`; `s:num`; `x:num`] DIV_WORD_LT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[arm_def "ARM_ROR"] THEN
  SUBGOAL_THEN `64 - r = s` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ONCE_REWRITE_RULE[ADD_SYM] MOD_MULT_ADD;
               ONCE_REWRITE_RULE[MULT_SYM] MOD_MULT_ADD; MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* Descriptions of states, and the simulation.                               *)
(* ------------------------------------------------------------------------- *)

let ARM_AT = new_definition
 `ARM_AT c b size (r:num->num) fr (k,l,A) z cf s <=>
    ?R m. s = ARM_STATE (c + 4 * k) R z cf m /\
          (!i v. MEM (i,v) l ==> R i = v /\ v < 18446744073709551616) /\
          (!i. ~MEM i fr ==> R i = r i) /\
          (!i. i < size ==> m (b + 8 * i) = A i /\
                            A i < 18446744073709551616)`;;

let ARM_SIM = new_definition
 `ARM_SIM code c b size fr (X:E->num#(num#num)list#(num->num)) W d z cf <=>
    !r s e. W = SOME e /\ ARM_AT c b size r fr d z cf s
            ==> ?s' z' cf'. ARM_STEPS code c b size s s' /\
                            ARM_AT c b size r fr (X e) z' cf' s'`;;

let ARM_INSTR = new_definition
 `ARM_INSTR code k i <=> k < LENGTH code /\ ARM_DECODE (EL k code) = SOME i`;;

(* the value of register n in a list l (register 31 is the zero register),
   and l without register d *)

let LOOK = new_definition
 `LOOK n v l <=> n = 31 /\ v = 0 \/ ~(n = 31) /\ MEM (n,v) l`;;

let DROPR = new_definition
 `DROPR d (l:(num#num)list) = FILTER (\p. ~(FST p = d)) l`;;

let SETR = new_definition
 `SETR d v l = if d = 31 then l else CONS (d,v) (DROPR d l)`;;

let MEM_SETR = prove
 (`!d v l i w. MEM (i,w) (SETR d v l) <=>
     if d = 31 then MEM (i,w) l
     else i = d /\ w = v \/ ~(i = d) /\ MEM (i,w) l`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SETR; DROPR] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MEM; MEM_FILTER; PAIR_EQ]);;

let AT_LOOK = prove
 (`!l n v R z cf m pc.
     (!i v. MEM (i,v) l ==> R i = v /\ v < 18446744073709551616) /\
     LOOK n v l
     ==> ARM_X (ARM_STATE pc R z cf m) n = v /\ v < 18446744073709551616`,
  REWRITE_TAC[LOOK; arm_def "ARM_X"; arm_def "ARM_REG"] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARITH_RULE
   `0 < 18446744073709551616`]);;

(* one step of the machine, from an instruction of the code *)

let ARM_STEP_INSTR = prove
 (`!code c b size k i R z cf m s'.
     ARM_INSTR code k i /\
     ARM_RUN i b size (ARM_STATE (c + 4 * k) R z cf m) = SOME s'
     ==> ARM_STEP code c b size (ARM_STATE (c + 4 * k) R z cf m) s'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ARM_INSTR] THEN STRIP_TAC THEN
  REWRITE_TAC[arm_def "ARM_STEP"; arm_def "ARM_PC"; arm_def "ARM_FETCH"] THEN
  REWRITE_TAC[LE_ADD; LT_ADD_LCANCEL; LT_MULT_LCANCEL; ADD_SUB2] THEN
  ASM_SIMP_TAC[MOD_MULT; DIV_MULT; ARITH_EQ; arm_def "ARM_EXEC";
               arm_def "ARM_EXEC1"]);;

let SIM_STEP = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf i
    k' l' A' z' cf'.
     ARM_INSTR code k i /\
     (!R m. (!i v. MEM (i,v) l ==> R i = v /\ v < 18446744073709551616) /\
            (!i. i < size ==> m (b + 8 * i) = A i /\
                              A i < 18446744073709551616)
            ==> ?R' m'. ARM_RUN i b size (ARM_STATE (c + 4 * k) R z cf m) =
                          SOME (ARM_STATE (c + 4 * k') R' z' cf' m') /\
              (!i v. MEM (i,v) l' ==> R' i = v /\
                                      v < 18446744073709551616) /\
              (!i. ~MEM i fr ==> R' i = R i) /\
              (!i. i < size ==> m' (b + 8 * i) = A' i /\
                                A' i < 18446744073709551616)) /\
     ARM_SIM code c b size fr X W (k',l',A') z' cf'
     ==> ARM_SIM code c b size fr X W (k,l,A) z cf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ARM_SIM] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[ARM_AT] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:num->num`; `m:num->num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`r:num->num`;
    `ARM_STATE (c + 4 * k') R' z' cf' m'`; `e:E`] o
    GEN_REWRITE_RULE I [ARM_SIM]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ARM_AT] THEN
    MAP_EVERY EXISTS_TAC [`R':num->num`; `m':num->num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(CONJUNCT2 ARM_STEPS_RULES) THEN
  EXISTS_TAC `ARM_STATE (c + 4 * k') R' z' cf' m'` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ARM_STEP_INSTR THEN EXISTS_TAC `i:ainstr` THEN
  ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* The rules for the instructions.                                           *)
(* ------------------------------------------------------------------------- *)

let PLACE_LT = prove
 (`!code size c b k. ARM_PLACE code size c b /\ k <= 1099511627776
     ==> c + 4 * k < 18446744073709551616`,
  REWRITE_TAC[arm_def "ARM_PLACE"] THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC);;

let PLACE_INDEX = prove
 (`!code size c b i a. ARM_PLACE code size c b /\ i < size /\
       a = (b + 8 * i) MOD 18446744073709551616
     ==> a = b + 8 * i /\ a MOD 8 = 0 /\ b <= a /\ a + 8 <= b + 8 * size`,
  REWRITE_TAC[arm_def "ARM_PLACE"] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC
              (CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC)) THEN
  (SUBGOAL_THEN `(b + 8 * i) MOD 18446744073709551616 = b + 8 * i`
    SUBST1_TAC THENL
    [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC;
     ASM_REWRITE_TAC[ONCE_REWRITE_RULE[ADD_SYM] MOD_MULT_ADD] THEN
     ASM_ARITH_TAC]));;

let ARM_ADD_MOD = prove
 (`!x y. x < 18446744073709551616 /\ y < 18446744073709551616
         ==> ARM_ADD x y = (x + y) MOD 18446744073709551616`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[arm_def "ARM_ADD"] THEN COND_CASES_TAC THEN
  ASM_SIMP_TAC[MOD_LT] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC);;

let PC_NEXT = prove
 (`!code size c b k k'. ARM_PLACE code size c b /\ k < LENGTH(code:num list) /\
     k + 1 = k' ==> ARM_ADD (c + 4 * k) 4 = c + 4 * k'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[arm_def "ARM_ADD"] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [arm_def "ARM_PLACE"]) THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN STRIP_TAC THEN COND_CASES_TAC THEN
  ASM_ARITH_TAC);;

(* writing a register (31: none), possibly setting the flags *)

let SIM_WRITE = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf i k'
    d v z' cf'.
     ARM_PLACE code size c b /\ ARM_INSTR code k i /\ k + 1 = k' /\
     (~(d = 31) ==> MEM d fr) /\
     (!R m. (!i v. MEM (i,v) l ==> R i = v /\ v < 18446744073709551616)
            ==> v < 18446744073709551616 /\
                ARM_RUN i b size (ARM_STATE (c + 4 * k) R z cf m) =
                SOME (ARM_NEXTPC (ARM_WRITE_X d v
                  (ARM_STATE (c + 4 * k) R z' cf' m)))) /\
     ARM_SIM code c b size fr X W (k',SETR d v l,A) z' cf'
     ==> ARM_SIM code c b size fr X W (k,l,A) z cf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC SIM_STEP THEN
  MAP_EVERY EXISTS_TAC [`i:ainstr`; `k':num`; `SETR d v l`; `A:num->num`;
                        `z':bool`; `cf':bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:num->num`; `m:num->num`]) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  EXISTS_TAC `\i. if i = d /\ ~(d = 31) then v else (R:num->num) i` THEN
  EXISTS_TAC `m:num->num` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`code:num list`; `size:num`; `c:num`; `b:num`; `k:num`;
                `k':num`] PC_NEXT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ARM_INSTR]; DISCH_TAC] THEN
  REWRITE_TAC[arm_def "ARM_WRITE_X"; MEM_SETR] THEN
  ASM_CASES_TAC `d = 31` THEN
  ASM_REWRITE_TAC[arm_def "ARM_NEXTPC"; arm_def "ARM_PC"; arm_def "ARM_GOTO";
                  ETA_AX] THEN ASM_MESON_TAC[]);;

(* the arithmetic of ARM_AWC *)

let AWC_ADD = prove
 (`!x y. ARM_AWC x y F = (WADD x y,(WADD x y = 0),~(WADD x y = x + y))`,
  REWRITE_TAC[arm_def "ARM_AWC"; WADD; ADD_CLAUSES] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[]);;

let AWC_SUB = prove
 (`!x y. x < 18446744073709551616 /\ y < 18446744073709551616
     ==> ARM_AWC x (ARM_NOT y) T = (WSUB x y,(x = y),(y <= x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[arm_def "ARM_AWC"; WSUB; arm_def "ARM_NOT"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN ASM_SIMP_TAC[MOD_LT] THEN
  SUBGOAL_THEN `x + 18446744073709551615 - y + 1 =
                x + 18446744073709551616 - y` SUBST1_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[PAIR_EQ] THEN ASM_CASES_TAC `y:num <= x` THENL
   [SUBGOAL_THEN `(x + 18446744073709551616 - y) MOD 18446744073709551616 =
                  x - y` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `1` THEN ASM_ARITH_TAC;
      ASM_ARITH_TAC];
    SUBGOAL_THEN `(x + 18446744073709551616 - y) MOD 18446744073709551616 =
                  x + 18446744073709551616 - y` SUBST1_TAC THENL
     [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ASM_ARITH_TAC]]);;


(* ARM_OP i l z cf d v z' cf': in a state with the values l and the flags    *)
(* z, cf instruction i writes v to register d and sets the flags to z', cf'  *)

let ARM_OP = new_definition
 `ARM_OP i l z cf d v z' cf' <=>
    !R m b size pc. (!i v. MEM (i,v) l ==> R i = v /\
                                           v < 18446744073709551616)
      ==> v < 18446744073709551616 /\
          ARM_RUN i b size (ARM_STATE pc R z cf m) =
          SOME (ARM_NEXTPC (ARM_WRITE_X d v (ARM_STATE pc R z' cf' m)))`;;

let SIM_OP = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf i k'
    d v z' cf'.
     ARM_PLACE code size c b
     ==> ARM_INSTR code k i
     ==> ARM_OP i l z cf d v z' cf'
     ==> k + 1 = k'
     ==> (~(d = 31) ==> MEM d fr)
     ==> ARM_SIM code c b size fr X W (k',SETR d v l,A) z' cf'
     ==> ARM_SIM code c b size fr X W (k,l,A) z cf`,
  REWRITE_TAC[ARM_OP] THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC SIM_WRITE THEN
  MAP_EVERY EXISTS_TAC [`i:ainstr`; `k':num`; `d:num`; `v:num`; `z':bool`;
                        `cf':bool`] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]);;

let OP_TAC defs =
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN REWRITE_TAC[ARM_OP] THEN
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun h -> RULE_ASSUM_TAC(fun th ->
    if can (term_match [] `LOOK n v l`) (concl th)
    then GENL [`cf:bool`; `z:bool`; `m:num->num`; `pc:num`]
           (MATCH_MP AT_LOOK (CONJ h th)) else th)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[FORALL_AND_THM]) THEN
  REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[arm_def "ARM_RUN"; arm_def "ARM_C"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_SIMP_TAC([AWC_ADD; AWC_SUB; WORD_LT; FST; SND; ARITH_EQ;
                arm_def "ARM_FLAGS"; arm_def "ARM_C"] @ defs);;

let OP_ADDI = prove
 (`!n x l imm d z cf. LOOK n x l ==>
     ARM_OP (AddSubImm F F imm n d) l z cf d (WADD x imm) z cf`,
  OP_TAC[]);;
let OP_SUBI = prove
 (`!n x l imm d z cf. LOOK n x l ==> imm < 18446744073709551616 ==>
     ARM_OP (AddSubImm T F imm n d) l z cf d (WSUB x imm) z cf`,
  OP_TAC[]);;
let OP_SUBSI = prove
 (`!n x l imm d z cf. LOOK n x l ==> imm < 18446744073709551616 ==>
     ARM_OP (AddSubImm T T imm n d) l z cf d (WSUB x imm)
            (x = imm) (imm <= x)`,
  OP_TAC[]);;
let OP_ADD = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (AddSubReg F F m n d) l z cf d (WADD x y) z cf`,
  OP_TAC[]);;
let OP_SUB = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (AddSubReg T F m n d) l z cf d (WSUB x y) z cf`,
  OP_TAC[]);;
let OP_SUBS = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (AddSubReg T T m n d) l z cf d (WSUB x y) (x = y) (y <= x)`,
  OP_TAC[]);;
let OP_MOVZ = prove
 (`!hw imm d l z cf. imm * 2 EXP (16 * hw) < 18446744073709551616 ==>
     ARM_OP (MoveWide 2 hw imm d) l z cf d (imm * 2 EXP (16 * hw)) z cf`,
  OP_TAC[]);;
let OP_MOVK = prove
 (`!hw imm d x l z cf. LOOK d x l ==>
     x - ((x DIV 2 EXP (16 * hw)) MOD 65536) * 2 EXP (16 * hw) +
     imm * 2 EXP (16 * hw) < 18446744073709551616 ==>
     ARM_OP (MoveWide 3 hw imm d) l z cf d
       (x - ((x DIV 2 EXP (16 * hw)) MOD 65536) * 2 EXP (16 * hw) +
        imm * 2 EXP (16 * hw)) z cf`,
  OP_TAC[]);;
let OP_MOV = prove
 (`!m x d l z cf. LOOK m x l ==>
     ARM_OP (LogicReg 1 m 31 d) l z cf d x z cf`,
  OP_TAC[arm_def "ARM_X"; LOGIC_MOV]);;
let LOGIC_OPS = prove
 (`ARM_LOGIC 0 x y = WAND x y /\ ARM_LOGIC 1 x y = WOR x y /\
   ARM_LOGIC 2 x y = WXOR x y /\ ARM_LOGIC 3 x y = WAND x y`,
  REWRITE_TAC[arm_def "ARM_LOGIC"; ARITH_EQ; WAND; WOR; WXOR]);;
let logic_defs = [LOGIC_OPS];;
let OP_AND = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (LogicReg 0 m n d) l z cf d (WAND x y) z cf`,
  OP_TAC logic_defs);;
let OP_OR = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (LogicReg 1 m n d) l z cf d (WOR x y) z cf`,
  OP_TAC logic_defs);;
let OP_XOR = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (LogicReg 2 m n d) l z cf d (WXOR x y) z cf`,
  OP_TAC logic_defs);;
let OP_ANDS = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (LogicReg 3 m n d) l z cf d (WAND x y) (WAND x y = 0) F`,
  OP_TAC logic_defs);;
let OP_ANDI = prove
 (`!n x y l d z cf. LOOK n x l ==>
     ARM_OP (LogicImm 0 y n d) l z cf d (WAND x y) z cf`,
  OP_TAC logic_defs);;
let OP_ORI = prove
 (`!n x y l d z cf. LOOK n x l ==>
     ARM_OP (LogicImm 1 y n d) l z cf d (WOR x y) z cf`,
  OP_TAC logic_defs);;
let OP_XORI = prove
 (`!n x y l d z cf. LOOK n x l ==>
     ARM_OP (LogicImm 2 y n d) l z cf d (WXOR x y) z cf`,
  OP_TAC logic_defs);;
let OP_ANDSI = prove
 (`!n x y l d z cf. LOOK n x l ==>
     ARM_OP (LogicImm 3 y n d) l z cf d (WAND x y) (WAND x y = 0) F`,
  OP_TAC logic_defs);;
let OP_SHL = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (ShiftReg 0 m n d) l z cf d (WSHL x y) z cf`,
  OP_TAC[GSYM WSHL]);;
let OP_SHR = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (ShiftReg 1 m n d) l z cf d (WSHR x y) z cf`,
  OP_TAC[GSYM WSHR]);;
let OP_MUL = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (Multiply m n d) l z cf d (WMUL x y) z cf`,
  OP_TAC[GSYM WMUL]);;
let OP_DIV = prove
 (`!n x m y l d z cf. LOOK n x l ==> LOOK m y l ==>
     ARM_OP (Division m n d) l z cf d (if y = 0 then 0 else x DIV y) z cf`,
  OP_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[ARITH] THEN
  ASM_MESON_TAC[DIV_LE'; LET_TRANS]);;
let OP_LSL = prove
 (`!n x l d r s wm tm z cf. LOOK n x l ==> r + s = 64 ==>
     wm = 2 EXP 64 - 2 EXP s ==> tm = 2 EXP 64 - 1 ==>
     ARM_OP (Bitfield wm tm r n d) l z cf d (WMUL x (2 EXP s)) z cf`,
  OP_TAC[UBFM_LSL]);;
let OP_LSR = prove
 (`!n x l d r s wm tm z cf. LOOK n x l ==> r + s = 64 ==>
     wm = 2 EXP 64 - 1 ==> tm = 2 EXP s - 1 ==>
     ARM_OP (Bitfield wm tm r n d) l z cf d (x DIV 2 EXP r) z cf`,
  OP_TAC[UBFM_LSR] THEN ASM_MESON_TAC[DIV_LE'; LET_TRANS]);;

(* branches: k' is the target, off the (sign-extended) offset *)

let BRANCH_PC = prove
 (`!code size c b k k' off. ARM_PLACE code size c b /\
     k < LENGTH(code:num list) /\ k' <= LENGTH code /\
     off < 18446744073709551616 /\
     (4 * k + off = 4 * k' \/ 4 * k + off = 4 * k' + 18446744073709551616)
     ==> ARM_ADD (c + 4 * k) off = c + 4 * k'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arm_def "ARM_PLACE"; arm_def "ARM_ADD"] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC STRIP_ASSUME_TAC) THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let SIM_B = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf k' off.
     ARM_PLACE code size c b
     ==> ARM_INSTR code k (BranchImm off)
     ==> k' < LENGTH code
     ==> off < 18446744073709551616 /\
         (4 * k + off = 4 * k' \/
          4 * k + off = 4 * k' + 18446744073709551616)
     ==> ARM_SIM code c b size fr X W (k',l,A) z cf
     ==> ARM_SIM code c b size fr X W (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC SIM_STEP THEN
  MAP_EVERY EXISTS_TAC [`BranchImm off`; `k':num`; `l:(num#num)list`;
                        `A:num->num`; `z:bool`; `cf:bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`R:num->num`; `m:num->num`] THEN
  REWRITE_TAC[arm_def "ARM_RUN"; arm_def "ARM_PC"; arm_def "ARM_GOTO"] THEN
  MP_TAC(SPECL [`code:num list`; `size:num`; `c:num`; `b:num`; `k:num`;
                `k':num`; `off:num`] BRANCH_PC) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARM_INSTR; LT_IMP_LE]; DISCH_THEN SUBST1_TAC] THEN
  ASM_MESON_TAC[]);;

(* the same to the end of the code: the machine halts there *)

let SIM_BEND = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf k' off.
     ARM_PLACE code size c b
     ==> ARM_INSTR code k (BranchImm off)
     ==> k' <= LENGTH code
     ==> off < 18446744073709551616 /\
         (4 * k + off = 4 * k' \/
          4 * k + off = 4 * k' + 18446744073709551616)
     ==> ARM_SIM code c b size fr X W (k',l,A) z cf
     ==> ARM_SIM code c b size fr X W (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC SIM_STEP THEN
  MAP_EVERY EXISTS_TAC [`BranchImm off`; `k':num`; `l:(num#num)list`;
                        `A:num->num`; `z:bool`; `cf:bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`R:num->num`; `m:num->num`] THEN
  REWRITE_TAC[arm_def "ARM_RUN"; arm_def "ARM_PC"; arm_def "ARM_GOTO"] THEN
  MP_TAC(SPECL [`code:num list`; `size:num`; `c:num`; `b:num`; `k:num`;
                `k':num`; `off:num`] BRANCH_PC) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[ARM_INSTR; LT_IMP_LE]; DISCH_THEN SUBST1_TAC] THEN
  ASM_MESON_TAC[]);;

(* the condition g of a conditional branch, from the flags *)

let ARM_CONDF = new_definition
 `ARM_CONDF cond z cf g <=>
    ((if ODD cond then ~(if cond DIV 2 = 0 then z else cf)
      else if cond DIV 2 = 0 then z else cf) <=> g)`;;

let SIM_BCOND = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W1 W2 k l A z cf k'
    k'' off cond g.
     ARM_PLACE code size c b
     ==> ARM_INSTR code k (BranchCond off cond)
     ==> k' < LENGTH code
     ==> off < 18446744073709551616 /\
         (4 * k + off = 4 * k' \/
          4 * k + off = 4 * k' + 18446744073709551616)
     ==> k + 1 = k''
     ==> ARM_CONDF cond z cf g
     ==> ARM_SIM code c b size fr X W1 (k',l,A) z cf
     ==> ARM_SIM code c b size fr X W2 (k'',l,A) z cf
     ==> ARM_SIM code c b size fr X (if g then W1 else W2) (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC SIM_STEP THEN
  MAP_EVERY EXISTS_TAC [`BranchCond off cond`; `if g then k' else k'':num`;
     `l:(num#num)list`; `A:num->num`; `z:bool`; `cf:bool`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; COND_CASES_TAC THEN ASM_REWRITE_TAC[]] THEN
  REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`R:num->num`; `m:num->num`] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]] THEN
  REWRITE_TAC[arm_def "ARM_RUN"; arm_def "ARM_PC"; arm_def "ARM_GOTO";
              arm_def "ARM_NEXTPC"; arm_def "ARM_COND"; arm_def "ARM_Z";
              arm_def "ARM_C"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_X_ASSUM(SUBST1_TAC o GEN_REWRITE_RULE I [ARM_CONDF]) THEN
  AP_TERM_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_THM_TAC THEN
  AP_TERM_TAC THENL
   [MATCH_MP_TAC BRANCH_PC; MATCH_MP_TAC PC_NEXT] THEN
  ASM_MESON_TAC[ARM_INSTR; LT_IMP_LE]);;


(* writing v to register d in a state with the values l *)

let SETR_HOLDS = prove
 (`!R l d v fr.
     (!i v. MEM (i,v) l ==> R i = v /\ v < 18446744073709551616) /\
     v < 18446744073709551616 /\ (~(d = 31) ==> MEM d fr)
     ==> (!i w. MEM (i,w) (SETR d v l)
                ==> (if i = d /\ ~(d = 31) then v else (R:num->num) i) = w /\
                    w < 18446744073709551616) /\
         (!i. ~MEM i fr ==> (if i = d /\ ~(d = 31) then v else R i) = R i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[MEM_SETR] THEN
  ASM_CASES_TAC `d = 31` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let NEXT_WRITE = prove
 (`!d v pc R z cf m. ARM_NEXTPC (ARM_WRITE_X d v (ARM_STATE pc R z cf m)) =
     ARM_STATE (ARM_ADD pc 4)
       (\i. if i = d /\ ~(d = 31) then v else R i) z cf m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[arm_def "ARM_WRITE_X"] THEN
  ASM_CASES_TAC `d = 31` THEN
  ASM_REWRITE_TAC[arm_def "ARM_NEXTPC"; arm_def "ARM_PC"; arm_def "ARM_GOTO";
                  ETA_AX]);;

(* loads and stores: the address a is that of the word with index i;         *)
(* ARM_ADDR i l x says that instruction operands give the address x          *)

let SIM_LOAD_GEN = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf k' ins
    i a d.
     ARM_PLACE code size c b
     ==> ARM_INSTR code k ins
     ==> (!R m pc. (!i v. MEM (i,v) l ==> R i = v /\
                                          v < 18446744073709551616)
            ==> ARM_RUN ins b size (ARM_STATE pc R z cf m) =
                if a MOD 8 = 0 /\ b <= a /\ a + 8 <= b + 8 * size
                then SOME (ARM_NEXTPC (ARM_WRITE_X d (m a)
                             (ARM_STATE pc R z cf m))) else NONE)
     ==> a = (b + 8 * i) MOD 18446744073709551616
     ==> k + 1 = k'
     ==> (~(d = 31) ==> MEM d fr)
     ==> ARM_SIM code c b size fr X W (k',SETR d (A i) l,A) z cf
     ==> ARM_SIM code c b size fr X (if i < size then W else NONE)
                 (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `i:num < size` THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[ARM_SIM; distinctness "option"]] THEN
  MP_TAC(SPECL [`code:num list`; `size:num`; `c:num`; `b:num`; `i:num`;
                `a:num`] PLACE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_THEN `a = (b + 8 * i) MOD 18446744073709551616` (K ALL_TAC) THEN
  MATCH_MP_TAC SIM_STEP THEN
  MAP_EVERY EXISTS_TAC [`ins:ainstr`; `k':num`; `SETR d (A(i:num)) l`;
                        `A:num->num`; `z:bool`; `cf:bool`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(MATCH_MP th (ASSUME `i:num < size`))) THEN
  STRIP_TAC THEN
  EXISTS_TAC `\j. if j = d /\ ~(d = 31) then A(i:num) else (R:num->num) j` THEN
  EXISTS_TAC `m:num->num` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:num->num`; `m:num->num`; `c + 4 * k`] o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`code:num list`; `size:num`; `c:num`; `b:num`; `k:num`;
                `k':num`] PC_NEXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARM_INSTR]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `a MOD 8 = 0 /\ b <= a /\ a + 8 <= b + 8 * size`
     (fun th -> REWRITE_TAC[th; NEXT_WRITE]) THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`R:num->num`; `l:(num#num)list`; `d:num`; `A(i:num):num`;
                 `fr:num list`] SETR_HOLDS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

let SIM_STORE_GEN = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf k' ins
    i a n v.
     ARM_PLACE code size c b
     ==> ARM_INSTR code k ins
     ==> (!R m pc. (!i v. MEM (i,v) l ==> R i = v /\
                                          v < 18446744073709551616)
            ==> ARM_RUN ins b size (ARM_STATE pc R z cf m) =
                if a MOD 8 = 0 /\ b <= a /\ a + 8 <= b + 8 * size
                then SOME (ARM_NEXTPC (ARM_STORE a v
                             (ARM_STATE pc R z cf m))) else NONE)
     ==> a = (b + 8 * i) MOD 18446744073709551616
     ==> k + 1 = k'
     ==> LOOK n v l
     ==> ARM_SIM code c b size fr X W (k',l,UPD A i v) z cf
     ==> ARM_SIM code c b size fr X (if i < size then W else NONE)
                 (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  ASM_CASES_TAC `i:num < size` THENL
   [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[ARM_SIM; distinctness "option"]] THEN
  MP_TAC(SPECL [`code:num list`; `size:num`; `c:num`; `b:num`; `i:num`;
                `a:num`] PLACE_INDEX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  UNDISCH_THEN `a = (b + 8 * i) MOD 18446744073709551616` (K ALL_TAC) THEN
  MATCH_MP_TAC SIM_STEP THEN
  MAP_EVERY EXISTS_TAC [`ins:ainstr`; `k':num`; `l:(num#num)list`;
                        `UPD A i v`; `z:bool`; `cf:bool`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN
    MP_TAC(MATCH_MP th (ASSUME `i:num < size`))) THEN
  STRIP_TAC THEN
  EXISTS_TAC `R:num->num` THEN
  EXISTS_TAC `\j. if j = b + 8 * i then v else (m:num->num) j` THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:num->num`; `m:num->num`; `c + 4 * k`] o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`code:num list`; `size:num`; `c:num`; `b:num`; `k:num`;
                `k':num`] PC_NEXT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARM_INSTR]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `a MOD 8 = 0 /\ b <= a /\ a + 8 <= b + 8 * size`
     (fun th -> REWRITE_TAC[th; arm_def "ARM_STORE";
                    arm_def "ARM_NEXTPC"; arm_def "ARM_PC";
                    arm_def "ARM_GOTO"]) THENL
     [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REWRITE_TAC[UPD; EQ_ADD_LCANCEL; EQ_MULT_LCANCEL; ARITH_EQ] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`l:(num#num)list`; `n:num`; `v:num`; `R:num->num`; `z:bool`;
                `cf:bool`; `m:num->num`; `c:num`] AT_LOOK) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]]);;

let MEM_RULE gen ins addr prem1 prem2 =
  let th = INST [ins,`ins:ainstr`; addr,`a:num`] (SPEC_ALL gen) in
  let th = UNDISCH_ALL th in
  let hs = filter is_forall (hyp th) in
  let sem = hd hs in
  let sem_th = TAC_PROOF((map (fun p -> "",ASSUME p) (prem1 @ prem2),sem),
    REPEAT GEN_TAC THEN
    DISCH_THEN(fun h -> RULE_ASSUM_TAC(fun th ->
      if can (term_match [] `LOOK n v l`) (concl th)
      then GENL [`cf:bool`; `z:bool`; `m:num->num`; `pc:num`]
             (MATCH_MP AT_LOOK (CONJ h th)) else th)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FORALL_AND_THM]) THEN
    REPEAT(FIRST_X_ASSUM(CONJUNCTS_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[arm_def "ARM_RUN"; arm_def "ARM_C"] THEN
    CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    ASM_SIMP_TAC[ARM_ADD_MOD; MOD_WORD; arm_def "ARM_MEM"] THEN
    CONV_TAC MOD_DOWN_CONV THEN REWRITE_TAC[]) in
  let th = PROVE_HYP sem_th th in
  let order = [`ARM_PLACE code size c b`] @
    filter (can (term_match [] `ARM_INSTR code k i`)) (hyp th) @
    prem1 @ prem2 @
    [mk_eq(addr,`(b + 8 * i) MOD 18446744073709551616`)] in
  let rest = [`k + 1 = k'`] @
    filter (can (term_match [] `~(d = 31) ==> MEM d fr`)) (hyp th) @
    filter (fun t -> can (term_match [] `ARM_SIM code c b size fr
      (X:E->num#(num#num)list#(num->num)) W d z cf`) t) (hyp th) in
  GEN_ALL (itlist DISCH (order @ rest) th);;

let SIM_LDR = MEM_RULE SIM_LOAD_GEN `LoadStore T off n d`
  `(x + off) MOD 18446744073709551616`
  [`LOOK n x l`] [`off < 18446744073709551616`];;
let SIM_LDRX = MEM_RULE SIM_LOAD_GEN `LoadStoreReg T m n d`
  `(x + y * 8) MOD 18446744073709551616` [`LOOK n x l`; `LOOK m y l`] [];;
let SIM_STR = MEM_RULE
  (INST [`t:num`,`n:num`] (SPEC_ALL SIM_STORE_GEN)) `LoadStore F off n t`
  `(x + off) MOD 18446744073709551616`
  [`LOOK n x l`; `LOOK t v l`] [`off < 18446744073709551616`];;
let SIM_STRX = MEM_RULE
  (INST [`t:num`,`n:num`] (SPEC_ALL SIM_STORE_GEN)) `LoadStoreReg F m n t`
  `(x + y * 8) MOD 18446744073709551616`
  [`LOOK n x l`; `LOOK m y l`; `LOOK t v l`] [];;

(* ------------------------------------------------------------------------- *)
(* The end of a path, forgetting registers, calling a loop or the rest of    *)
(* the code at a label (or another function), and loops.                     *)
(* ------------------------------------------------------------------------- *)

let SIM_WEAKEN = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l l' A z cf.
     (!p. MEM p l' ==> MEM p l)
     ==> ARM_SIM code c b size fr X W (k,l',A) z cf
     ==> ARM_SIM code c b size fr X W (k,l,A) z cf`,
  REWRITE_TAC[ARM_SIM; ARM_AT] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`R:num->num`; `m:num->num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let SIM_DONE = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) e k l l' A z cf.
     X e = (k,l',A)
     ==> (!p. MEM p l' ==> MEM p l)
     ==> ARM_SIM code c b size fr X (SOME e) (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ARM_SIM; injectivity "option"] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`s:astate`; `z:bool`; `cf:bool`] THEN
  REWRITE_TAC[ARM_STEPS_RULES] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ARM_AT]) THEN
  REWRITE_TAC[ARM_AT] THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`R:num->num`; `m:num->num`] THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let ARM_STEPS_TRANS = prove
 (`!code c b size s t u. ARM_STEPS code c b size s t ==>
     ARM_STEPS code c b size t u ==> ARM_STEPS code c b size s u`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN
  SUBGOAL_THEN `!code c b size s t. ARM_STEPS code c b size s t ==>
     !u. ARM_STEPS code c b size t u ==> ARM_STEPS code c b size s u`
   (fun th -> REPEAT GEN_TAC THEN DISCH_THEN(MATCH_ACCEPT_TAC o
                MATCH_MP th)) THEN
  MATCH_MP_TAC ARM_STEPS_INDUCT THEN SIMP_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT2 ARM_STEPS_RULES) THEN
  ASM_MESON_TAC[]);;

let OBIND = define
 `(OBIND (NONE:(A)option) (g:A->(B)option) = NONE) /\
  (OBIND (SOME x) g = g x)`;;

let OBIND_SOME = prove
 (`!w (g:A->(B)option) e. OBIND w g = SOME e <=>
     ?x. w = SOME x /\ g x = SOME e`,
  MATCH_MP_TAC option_INDUCT THEN
  REWRITE_TAC[OBIND; distinctness "option"; injectivity "option"] THEN
  MESON_TAC[]);;

let CUT_HOLDS = prove
 (`!R R1 l l1 fr.
     (!i v. MEM (i,v) l ==> R i = v /\ v < 18446744073709551616) /\
     (!i v. MEM (i,v) l1 ==> R1 i = v /\ v < 18446744073709551616) /\
     (!i. ~MEM i fr ==> R1 i = (R:num->num) i)
     ==> !i v. MEM (i,v) (APPEND l1 (FILTER (\p. ~MEM (FST p) fr) l))
               ==> R1 i = v /\ v < 18446744073709551616`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "l")
              (CONJUNCTS_THEN2 (LABEL_TAC "l1") (LABEL_TAC "fr"))) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_APPEND; MEM_FILTER] THEN
  DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC STRIP_ASSUME_TAC) THENL
   [REMOVE_THEN "l1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(R1:num->num) i = R i` SUBST1_TAC THENL
     [REMOVE_THEN "fr" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REMOVE_THEN "l" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let SIM_CUT = prove
 (`!code c b size fr fr' (X:E->num#(num#num)list#(num->num))
    (Y:F->num#(num#num)list#(num->num)) W g k l l' A z cf.
     ARM_SIM code c b size fr' Y W (k,l',A) z cf
     ==> (!p. MEM p l' ==> MEM p l)
     ==> (!i. MEM i fr' ==> MEM i fr)
     ==> (!e z cf. ARM_SIM code c b size fr X (g e)
            (FST(Y e),
             APPEND (FST(SND(Y e))) (FILTER (\p. ~MEM (FST p) fr') l),
             SND(SND(Y e))) z cf)
     ==> ARM_SIM code c b size fr X (OBIND W g) (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ARM_SIM; OBIND_SOME] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `x:F` STRIP_ASSUME_TAC) MP_TAC) THEN
  GEN_REWRITE_TAC LAND_CONV [ARM_AT] THEN STRIP_TAC THEN
  UNDISCH_TAC `ARM_SIM code c b size fr' (Y:F->num#(num#num)list#(num->num))
                 W (k,l',A) z cf` THEN
  GEN_REWRITE_TAC LAND_CONV [ARM_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`R:num->num`; `s:astate`; `x:F`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ARM_AT] THEN
    MAP_EVERY EXISTS_TAC [`R:num->num`; `m:num->num`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:astate` (X_CHOOSE_THEN `z1:bool`
    (X_CHOOSE_THEN `cf1:bool` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:F`; `z1:bool`; `cf1:bool`]) THEN
  GEN_REWRITE_TAC LAND_CONV [ARM_SIM] THEN
  DISCH_THEN(MP_TAC o SPECL [`r:num->num`; `t:astate`; `e:E`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC
     `ARM_AT c b size R fr' ((Y:F->num#(num#num)list#(num->num)) x) z1 cf1 t`
    THEN SPEC_TAC(`(Y:F->num#(num#num)list#(num->num)) x`,
                  `d:num#(num#num)list#(num->num)`) THEN
    REWRITE_TAC[FORALL_PAIR_THM; FST; SND; ARM_AT] THEN
    MAP_EVERY X_GEN_TAC [`k1:num`; `l1:(num#num)list`; `A1:num->num`] THEN
    DISCH_THEN(X_CHOOSE_THEN `R1:num->num` (X_CHOOSE_THEN `m1:num->num`
      STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`R1:num->num`; `m1:num->num`] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CUT_HOLDS THEN EXISTS_TAC `R:num->num` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      X_GEN_TAC `i:num` THEN DISCH_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `(R:num->num) i` THEN CONJ_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  STRIP_TAC THEN CONJ_TAC THENL [ALL_TAC; FIRST_ASSUM ACCEPT_TAC] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP ARM_STEPS_TRANS o
    check (fun th -> rand(rator(concl th)) = `s:astate`)) THEN
  FIRST_ASSUM ACCEPT_TAC);;

(* loops: f gives the next values (INL) or an exit (INR); RERUN f v is NONE  *)
(* if the body fails somewhere or the loop does not stop                     *)

let SUMCASE = new_recursive_definition sum_RECURSION
 `(SUMCASE g h (INL (x:A)) = g x) /\ (SUMCASE g h (INR (y:B)) = (h y:C))`;;

let LOOPS_RULES,LOOPS_INDUCT,LOOPS_CASES = new_inductive_definition
 `(!v e. f v = SOME (INR e) ==> LOOPS (f:V->(V+E)option) v e) /\
  (!v w e. f v = SOME (INL w) /\ LOOPS f w e ==> LOOPS f v e)`;;

let RERUN = new_definition
 `RERUN (f:V->(V+E)option) v =
    if ?e. LOOPS f v e then SOME (@e. LOOPS f v e) else NONE`;;

let LOOPS_FUN = prove
 (`!f v e. LOOPS (f:V->(V+E)option) v e ==> !e'. LOOPS f v e' ==> e' = e`,
  GEN_TAC THEN MATCH_MP_TAC LOOPS_INDUCT THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LOOPS_CASES]) THEN
  ASM_REWRITE_TAC[injectivity "option"; injectivity "sum";
                  distinctness "sum"] THEN ASM_MESON_TAC[]);;

let ITER_SOME = prove
 (`!f v e. RERUN (f:V->(V+E)option) v = SOME e <=> LOOPS f v e`,
  REPEAT GEN_TAC THEN REWRITE_TAC[RERUN] THEN COND_CASES_TAC THEN
  REWRITE_TAC[injectivity "option"; distinctness "option"] THENL
   [FIRST_X_ASSUM(MP_TAC o SELECT_RULE) THEN MESON_TAC[LOOPS_FUN];
    ASM_MESON_TAC[]]);;

let ITER_STEP = prove
 (`(!f:V->(V+E)option. !v e. f v = SOME (INR e) ==> RERUN f v = SOME e) /\
   (!f:V->(V+E)option. !v w. f v = SOME (INL w) ==> RERUN f v = RERUN f w)`,
  CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[ITER_SOME] THEN ASM_MESON_TAC[LOOPS_RULES]; ALL_TAC] THEN
  REWRITE_TAC[RERUN] THEN
  SUBGOAL_THEN `!e. LOOPS (f:V->(V+E)option) v e <=> LOOPS f w e`
   (fun th -> REWRITE_TAC[th]) THEN GEN_TAC THEN
  GEN_REWRITE_TAC LAND_CONV [LOOPS_CASES] THEN
  ASM_REWRITE_TAC[injectivity "option"; injectivity "sum";
                  distinctness "sum"] THEN MESON_TAC[]);;

(* total correctness of a loop: an invariant, a measure, and what holds at   *)
(* the exits                                                                 *)

let ITER_RULE = prove
 (`!f:V->(V+E)option (J:V->bool) meas (q:E->bool).
     (!v. J v ==> (?w. f v = SOME (INL w) /\ J w /\ meas w < meas v) \/
                    (?e. f v = SOME (INR e) /\ q e))
     ==> !v. J v ==> ?e. RERUN f v = SOME e /\ q e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n v. (meas(v:V):num) = n /\ J v ==>
                  ?e. RERUN (f:V->(V+E)option) v = SOME e /\ q e`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:V`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `meas(w:V):num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:V`) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(SUBST1_TAC o MATCH_MP (CONJUNCT2 ITER_STEP)) THEN
    REWRITE_TAC[];
    EXISTS_TAC `e:E` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(CONJUNCT1 ITER_STEP) THEN ASM_REWRITE_TAC[]]);;

let SIM_ITER = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) H
    (f:V->(V+E)option).
     (!v z cf. ARM_SIM code c b size fr (SUMCASE H X) (f v) (H v) z cf)
     ==> !v z cf. ARM_SIM code c b size fr X (RERUN f v) (H v) z cf`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!v e. LOOPS (f:V->(V+E)option) v e
          ==> !r z cf s. ARM_AT c b size r fr (H v) z cf s
               ==> ?s' z' cf'. ARM_STEPS code c b size s s' /\
                     ARM_AT c b size r fr
                       ((X:E->num#(num#num)list#(num->num)) e) z' cf' s'`
   (fun th -> REPEAT GEN_TAC THEN REWRITE_TAC[ARM_SIM; ITER_SOME] THEN
      REPEAT GEN_TAC THEN
      DISCH_THEN(CONJUNCTS_THEN2 (ASSUME_TAC o MATCH_MP th) MP_TAC) THEN
      FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  MATCH_MP_TAC LOOPS_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ARM_SIM] o SPEC `v:V`) THEN
    DISCH_THEN(MP_TAC o SPECL [`z:bool`; `cf:bool`; `r:num->num`;
      `s:astate`; `INR e:V+E`]) THEN ASM_REWRITE_TAC[SUMCASE];
    MAP_EVERY X_GEN_TAC [`v:V`; `w:V`; `e:E`] THEN STRIP_TAC THEN
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ARM_SIM] o SPEC `v:V`) THEN
    DISCH_THEN(MP_TAC o SPECL [`z:bool`; `cf:bool`; `r:num->num`;
      `s:astate`; `INL w:V+E`]) THEN ASM_REWRITE_TAC[SUMCASE] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:astate` (X_CHOOSE_THEN `z1:bool`
      (X_CHOOSE_THEN `cf1:bool` STRIP_ASSUME_TAC))) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`r:num->num`; `z1:bool`; `cf1:bool`;
                                  `t:astate`]) THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP ARM_STEPS_TRANS o
      check (fun th -> rand(rator(concl th)) = `s:astate`)) THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Facts for the tool: code in memory, membership, word arithmetic.          *)
(* ------------------------------------------------------------------------- *)

(* the words ws are in the code from instruction k on *)

let ARM_CODE = define
 `(ARM_CODE code k [] <=> T) /\
  (ARM_CODE code k (CONS w ws) <=>
     k < LENGTH code /\ EL k code = w /\ ARM_CODE code (k + 1) ws)`;;

let INSTR_RULE = prove
 (`!code k w i. k < LENGTH code ==> EL k code = w ==> ARM_DECODE w = SOME i
                ==> ARM_INSTR code k i`,
  SIMP_TAC[ARM_INSTR]);;

let LOOK_REG = prove
 (`!n v l. ~(n = 31) ==> MEM (n,v) l ==> LOOK n v l`,
  SIMP_TAC[LOOK]);;

let LOOK_ZERO = prove(`!l. LOOK 31 0 l`,REWRITE_TAC[LOOK]);;

let MEM_HEAD = prove
 (`!x:A t. MEM x (CONS x t)`,REWRITE_TAC[MEM]);;

let MEM_TAIL = prove
 (`!x:A y t. MEM x t ==> MEM x (CONS y t)`,SIMP_TAC[MEM]);;

let SUBL_NIL = prove
 (`!l:A list. !p. MEM p [] ==> MEM p l`,REWRITE_TAC[MEM]);;

let SUBL_CONS = prove
 (`!l:A list x t. MEM x l ==> (!p. MEM p t ==> MEM p l)
                  ==> !p. MEM p (CONS x t) ==> MEM p l`,
  REWRITE_TAC[MEM] THEN MESON_TAC[]);;

let WADD_NUM = prove
 (`(!x m n. WADD (WADD x m) n = WADD x ((m + n) MOD 18446744073709551616))`,
  REWRITE_TAC[WADD] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[ADD_ASSOC]);;

let WADD_SYM = prove
 (`!x y. WADD x y = WADD y x`,REWRITE_TAC[WADD; ADD_SYM]);;

(* words as integers modulo 2 EXP 64 *)

let W_CONG = prove
 (`(!x y. (&(WADD x y):int == &x + &y) (mod &18446744073709551616)) /\
   (!x y. (&(WSUB x y):int == &x - &y) (mod &18446744073709551616)) /\
   (!x y. (&(WMUL x y):int == &x * &y) (mod &18446744073709551616))`,
  REWRITE_TAC[WADD; WSUB; WMUL; GSYM INT_OF_NUM_REM] THEN
  REWRITE_TAC[INT_CONG_LREM; GSYM INT_OF_NUM_ADD; GSYM INT_OF_NUM_MUL] THEN
  REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`] THEN
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `y MOD 18446744073709551616 <= 18446744073709551616`
   (fun th -> REWRITE_TAC[GSYM(MATCH_MP INT_OF_NUM_SUB th)]) THENL
   [MESON_TAC[MOD_WORD; LT_IMP_LE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM INT_OF_NUM_REM] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(r:int == y) (mod n) ==> (x + n - r == x - y) (mod n)`) THEN
  REWRITE_TAC[INT_CONG_LREM] THEN CONV_TAC INTEGER_RULE);;

let CONG_NUM = prove
 (`!m n p q. (&m:int == p) (mod &18446744073709551616) ==>
             (&n:int == q) (mod &18446744073709551616) ==>
             (p == q) (mod &18446744073709551616) ==>
             m MOD 18446744073709551616 = n MOD 18446744073709551616`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM CONG; num_congruent] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`&18446744073709551616:int`,`w:int`) THEN
  CONV_TAC INTEGER_RULE);;

(* ------------------------------------------------------------------------- *)
(* Calls.  The address of instruction k' is c + 4 * k'; adr puts it in a     *)
(* register and br goes to it.  A register that is loaded back from the      *)
(* stack is known to have its old value v if the memory still has it; the    *)
(* function then has a test for that.                                        *)
(* ------------------------------------------------------------------------- *)

let SIM_ADR = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf off d
    k' k''.
     ARM_PLACE code size c b
     ==> ARM_INSTR code k (Address off d)
     ==> k' < LENGTH code
     ==> off < 18446744073709551616 /\
         (4 * k + off = 4 * k' \/
          4 * k + off = 4 * k' + 18446744073709551616)
     ==> k + 1 = k''
     ==> (~(d = 31) ==> MEM d fr)
     ==> ARM_SIM code c b size fr X W (k'',SETR d (c + 4 * k') l,A) z cf
     ==> ARM_SIM code c b size fr X W (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC SIM_WRITE THEN
  MAP_EVERY EXISTS_TAC [`Address off d`; `k'':num`; `d:num`; `c + 4 * k'`;
                        `z:bool`; `cf:bool`] THEN
  REPLICATE_TAC 4 (CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(K ALL_TAC) THEN
  MP_TAC(SPECL [`code:num list`; `size:num`; `c:num`; `b:num`; `k:num`;
                `k':num`; `off:num`] BRANCH_PC) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ARM_INSTR; LT_IMP_LE]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `ARM_PLACE code size c b` THEN
    UNDISCH_TAC `k' < LENGTH(code:num list)` THEN
    REWRITE_TAC[arm_def "ARM_PLACE"] THEN ARITH_TAC;
    ASM_REWRITE_TAC[arm_def "ARM_RUN"; arm_def "ARM_PC"]]);;

let SIM_RET = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W k l A z cf n k'.
     ARM_INSTR code k (BranchReg n)
     ==> LOOK n (c + 4 * k') l
     ==> ARM_SIM code c b size fr X W (k',l,A) z cf
     ==> ARM_SIM code c b size fr X W (k,l,A) z cf`,
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN MATCH_MP_TAC SIM_STEP THEN
  MAP_EVERY EXISTS_TAC [`BranchReg n`; `k':num`; `l:(num#num)list`;
                        `A:num->num`; `z:bool`; `cf:bool`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`R:num->num`; `m:num->num`] THEN
  REWRITE_TAC[arm_def "ARM_RUN"; arm_def "ARM_GOTO"] THEN
  MP_TAC(SPECL [`l:(num#num)list`; `n:num`; `c + 4 * k'`; `R:num->num`;
                `z:bool`; `cf:bool`; `m:num->num`; `c + 4 * k`] AT_LOOK) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN ASM_MESON_TAC[]);;

let SIM_TEST = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) W d z cf g.
     (g ==> ARM_SIM code c b size fr X W d z cf)
     ==> ARM_SIM code c b size fr X (if g then W else NONE) d z cf`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARM_SIM; distinctness "option"]);;

(* the check for stack overflow: addresses in the memory *)

let PLACE_LE = prove
 (`!code size c b m n. ARM_PLACE code size c b
     ==> m <= 8 * size /\ n <= 8 * size
     ==> (WADD b m <= WADD b n <=> m <= n)`,
  REWRITE_TAC[arm_def "ARM_PLACE"] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `WADD b m = b + m /\ WADD b n = b + n`
   (fun th -> REWRITE_TAC[th; LE_ADD_LCANCEL]) THEN
  REWRITE_TAC[WADD] THEN CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN
  ASM_ARITH_TAC);;
