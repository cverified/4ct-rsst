(* ========================================================================= *)
(* The definitions and theorems that activate ARM_COMPUTE: an ordinary,      *)
(* untrusted file, loaded late (it needs the types num, list and option and  *)
(* the usual tools).  The rule itself and the statements it wants to see     *)
(* are in arm_rule.ml (loaded early in a HOL Light built by tools/holarm.sh, *)
(* otherwise here).  The machine constants are defined by `define` from the  *)
(* specified equations themselves; the logical constants are those of       *)
(* bool.ml (their definitions are part of the specification), the standard  *)
(* facts about conditionals, numbers and lists are proved by any means.     *)
(* ========================================================================= *)

if not (can get_const_type "ARM_COMPUTATION") then loadt "arm_rule.ml";;

(* ------------------------------------------------------------------------- *)
(* The types of the signature.                                               *)
(* ------------------------------------------------------------------------- *)

let marg_INDUCT,marg_RECURSION = define_type
  "marg = Reg num | Imm num";;

let mcmp_INDUCT,mcmp_RECURSION = define_type
  "mcmp = Equal | NotEqual | Lower | NotLower | Test | NotTest";;

let minstr_INDUCT,minstr_RECURSION = define_type
  "minstr = Const num num | Mov num num
          | Add num marg | Sub num marg | And num marg | Or num marg
          | Xor num marg | Lsl num marg | Lsr num marg
          | Load num num num | Store num num num
          | Jump num | JumpCmp mcmp num marg num
          | Loc num num | JumpReg num";;

(* ------------------------------------------------------------------------- *)
(* Definitions of the machine constants, from the specification.             *)
(* ------------------------------------------------------------------------- *)

let machine_defs = map (fun s -> define (parse_term s)) arm_spec_defs;;

let ARG_DEF,WADD_DEF,WSUB_DEF,HALF_DEF,BITS_DEF,SHL_DEF,SHR_DEF,CMP_DEF,
    VALID_DEF,INIT_DEF,READ_DEF,EXEC_DEF,STEP_DEF,RUN_DEF =
  match machine_defs with
    [a;b;c;d;e;f;g;h;i;j;k;l;m;n] -> a,b,c,d,e,f,g,h,i,j,k,l,m,n
  | _ -> failwith "machine_defs";;

(* ------------------------------------------------------------------------- *)
(* The theorems for the activation (in the order of arm_spec), and the       *)
(* activation itself.                                                        *)
(* ------------------------------------------------------------------------- *)

let machine_thms =
  let defs = [T_DEF; AND_DEF; IMP_DEF; FORALL_DEF; EXISTS_DEF; OR_DEF; F_DEF;
              NOT_DEF] in
  let tac = FIRST (map (fun tac -> tac THEN NO_TAC)
    [REWRITE_TAC[NUMERAL];
     REWRITE_TAC[REWRITE_RULE[NUMERAL] BIT0_THM];
     REWRITE_TAC[REWRITE_RULE[NUMERAL] BIT1_THM];
     REWRITE_TAC[LENGTH; EL; HD; TL; ODD];
     ARITH_TAC]) in
  let thm t =
    try find (fun th -> aconv (concl th) t) defs with Failure _ ->
    try prove(t, tac) with Failure _ ->
    PURE_REWRITE_RULE[NUMERAL] (prove(subst [`0`,`_0`] t, tac)) in
  map (thm o parse_term) (arm_spec_logic @ arm_spec_num) @
  flat (map CONJUNCTS machine_defs);;

(* ARM_COMPUTATION, defined in arm_rule.ml with the primitives only, is F *)

let ARM_COMPUTATION_F = prove
 (`ARM_COMPUTATION <=> F`,
  PURE_REWRITE_TAC[ARM_COMPUTATION; F_DEF; FORALL_DEF; T_DEF] THEN
  BETA_TAC THEN REFL_TAC);;

arm_activate machine_thms;;
