(* ========================================================================= *)
(* The definitions and theorems that activate ARM_COMPUTE: an ordinary,      *)
(* untrusted file, loaded late (it needs the types num, list and option and  *)
(* the usual tools).  The rule itself and the statements it wants to see     *)
(* are in arm_rule.ml (loaded early in a HOL Light built by tools/holarm.sh, *)
(* otherwise here).  The machine constants are defined by `define` from the  *)
(* specified equations themselves, ARM_STEPS inductively; the logical        *)
(* constants are those of bool.ml (their definitions are part of the         *)
(* specification), the other standard facts are proved by any means.         *)
(* ========================================================================= *)

if not (can get_const_type "ARM_COMPUTATION") then loadt "arm_rule.ml";;

(* ------------------------------------------------------------------------- *)
(* The types of the signature.                                               *)
(* ------------------------------------------------------------------------- *)

let ainstr_INDUCT,ainstr_RECURSION = define_type
  "ainstr = MoveWide num num num num
          | AddSubImm bool bool num num num
          | AddSubReg bool bool num num num
          | AddCarry bool num num num
          | LogicReg num num num num
          | LogicImm num num num num
          | ShiftReg num num num num
          | Multiply num num num
          | MultiplyHigh num num num
          | Division num num num
          | Bitfield num num num num num
          | Address num num
          | BranchCond num num
          | BranchImm num
          | BranchReg num
          | LoadStore bool num num num
          | LoadStoreReg bool num num num";;

let astate_INDUCT,astate_RECURSION = define_type
  "astate = ARM_STATE num (num->num) bool bool (num->num)";;

(* ------------------------------------------------------------------------- *)
(* The machine constants, from the specification.                            *)
(* ------------------------------------------------------------------------- *)

(* ARM_RUN by primitive recursion over ainstr: define takes minutes on it *)

let machine_defs =
  map (fun s ->
         let t = parse_term s in
         if fst (dest_var (fst (strip_comb (lhs (snd (strip_forall
              (hd (conjuncts t)))))))) = "ARM_RUN"
         then new_recursive_definition ainstr_RECURSION t
         else define t) arm_spec_defs;;

let arm_def name =
  let head th = fst (dest_const (fst (strip_comb
                  (lhs (snd (strip_forall (hd (conjuncts (concl th))))))))) in
  find (fun th -> head th = name) machine_defs;;

let ARM_STEPS_RULES,ARM_STEPS_INDUCT,ARM_STEPS_CASES = new_inductive_definition
 `(!code c b size s. ARM_STEPS code c b size s s) /\
  (!code c b size s s' s''. ARM_STEP code c b size s s' /\
     ARM_STEPS code c b size s' s'' ==> ARM_STEPS code c b size s s'')`;;

(* ------------------------------------------------------------------------- *)
(* The theorems for the activation (in the order of arm_spec), and the       *)
(* activation itself.                                                        *)
(* ------------------------------------------------------------------------- *)

let machine_thms =
  let known = [T_DEF; AND_DEF; IMP_DEF; FORALL_DEF; EXISTS_DEF; OR_DEF; F_DEF;
               NOT_DEF; LET_DEF; LET_END_DEF; FST; SND] @
              CONJUNCTS ARM_STEPS_RULES in
  let div_mod = prove
   (`!m n. ~(n = 0) ==>
       m DIV n = (if m < n then 0 else SUC ((m - n) DIV n)) /\
       m MOD n = (if m < n then m else (m - n) MOD n)`,
    REPEAT GEN_TAC THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[DIV_LT; MOD_LT] THEN ABBREV_TAC `k = m - n` THEN
    SUBGOAL_THEN `m = k + 1 * n` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[DIV_MULT_ADD; MOD_MULT_ADD] THEN ARITH_TAC])
  in
  let tac = FIRST (map (fun tac -> tac THEN NO_TAC)
    [REWRITE_TAC[NUMERAL];
     REWRITE_TAC[REWRITE_RULE[NUMERAL] BIT0_THM];
     REWRITE_TAC[REWRITE_RULE[NUMERAL] BIT1_THM];
     REWRITE_TAC[LENGTH; EL; HD; TL; ODD; EXP];
     ARITH_TAC]) in
  let thm t =
    try find (fun th -> aconv (concl th) t) known with Failure _ ->
    try prove(t, tac) with Failure _ ->
    try PURE_REWRITE_RULE[NUMERAL] (prove(subst [`0`,`_0`] t, tac))
    with Failure _ ->
    prove(t, MESON_TAC[PURE_REWRITE_RULE[NUMERAL] div_mod]) in
  map (thm o parse_term) (arm_spec_logic @ arm_spec_num) @
  flat (map CONJUNCTS machine_defs) @
  map (thm o parse_term) arm_spec_steps;;

(* ARM_COMPUTATION, defined in arm_rule.ml with the primitives only, is F    *)

let ARM_COMPUTATION_F = prove
 (`ARM_COMPUTATION <=> F`,
  PURE_REWRITE_TAC[ARM_COMPUTATION; F_DEF; FORALL_DEF; T_DEF] THEN
  BETA_TAC THEN REFL_TAC);;

arm_activate machine_thms;;

(* help "ARM_COMPUTE" etc.: the files in Help/ next to this one              *)

let () =
  let dir = Filename.concat (Sys.getcwd ()) "Help" in
  if Sys.file_exists (Filename.concat dir "ARM_COMPUTE.hlp") &&
     not (mem dir (!help_path))
  then help_path := !help_path @ [dir];;
