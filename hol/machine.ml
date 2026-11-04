(* ========================================================================= *)
(* Semantics of the machine-code subset, for a low-level compute rule.       *)
(*                                                                           *)
(* A program is a list of instructions; the pc is an index in that list and  *)
(* pc = LENGTH P means halted.  Registers and memory are functions from      *)
(* num to num (words are numbers below 2^64); memory is in bytes, only the   *)
(* aligned words in [base, base + 8 * size) may be accessed.  STEP gives     *)
(* NONE (fault) on an access outside that range, a shift by 64 or more, and  *)
(* a pc beyond the end; a halted state steps to itself.  INIT a d l is the   *)
(* function with the values l at a, a + d, ... and 0 elsewhere; READ f a d   *)
(* n is the list of the n values of f at a, a + d, ...                       *)
(*                                                                           *)
(* The rule (hol/arm.ml) is                                                  *)
(*                                                                           *)
(*   ARM_COMPUTE : thm -> term -> term -> thm                                *)
(*                                                                           *)
(*   A |- !n. ~(RUN P base size n s = NONE)                                  *)
(*   ------------------------------------------------- ARM_COMPUTE lo len    *)
(*   A, ARM_COMPUTATION |- ?n r m.                                           *)
(*     RUN P base size n s = SOME (LENGTH P,r,m) /\                          *)
(*     READ r 0 1 k = [v0; ...] /\ READ m lo 8 len = [w1; ...]               *)
(*                                                                           *)
(* where s = SOME (0,INIT 0 1 regs,INIT base 8 data) and k = LENGTH regs.    *)
(* It is only available after machine_activate has been given theorems       *)
(* with exactly the conclusions in machine_spec: from those (and the logic)  *)
(* the result can in principle be proved by unfolding the run.               *)
(* ========================================================================= *)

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
(* The specification: what must hold for the rule to be meaningful.          *)
(* The machine part is also used as the definition of the constants.         *)
(* ------------------------------------------------------------------------- *)

let machine_spec_num =
 ["!n. NUMERAL n = n";
  "!n. BIT0 n = n + n";
  "!n. BIT1 n = SUC (n + n)";
  "!n. _0 + n = n";
  "!m n. SUC m + n = SUC (m + n)";
  "!n. _0 - n = _0";
  "!m. m - _0 = m";
  "!m n. SUC m - SUC n = m - n";
  "!n. _0 * n = _0";
  "!m n. SUC m * n = n + m * n";
  "!m. m < _0 <=> F";
  "!n. _0 < SUC n <=> T";
  "!m n. SUC m < SUC n <=> m < n";
  "!n. _0 = SUC n <=> F";
  "!m. SUC m = _0 <=> F";
  "!m n. SUC m = SUC n <=> m = n";
  "ODD _0 <=> F";
  "!n. ODD (SUC n) <=> ~ODD n";
  "LENGTH ([]:A list) = _0";
  "!h:A t. LENGTH (CONS h t) = SUC (LENGTH t)";
  "!h:A t. EL _0 (CONS h t) = h";
  "!n h:A t. EL (SUC n) (CONS h t) = EL n t"];;

let machine_spec_defs =
 [{|(!s r. ARG (Reg s) r = r s) /\
   (!i r. ARG (Imm i) r = i)|};
  {|!x y. WADD x y =
     if x + y < 18446744073709551616 then x + y
     else (x + y) - 18446744073709551616|};
  {|!x y. WSUB x y =
     if x < y then (x + 18446744073709551616) - y else x - y|};
  {|HALF 0 = 0 /\
   (!n. HALF (SUC n) = HALF n + (if ODD n then 1 else 0))|};
  {|(!f x y. BITS f 0 x y = 0) /\
   (!f k x y. BITS f (SUC k) x y =
      2 * BITS f k (HALF x) (HALF y) +
      (if f (ODD x) (ODD y) then 1 else 0))|};
  {|(!x. SHL 0 x = x) /\
   (!n x. SHL (SUC n) x = SHL n (WADD x x))|};
  {|(!x. SHR 0 x = x) /\
   (!n x. SHR (SUC n) x = SHR n (HALF x))|};
  {|(!x y. CMP Equal x y <=> x = y) /\
   (!x y. CMP NotEqual x y <=> ~(x = y)) /\
   (!x y. CMP Lower x y <=> x < y) /\
   (!x y. CMP NotLower x y <=> ~(x < y)) /\
   (!x y. CMP Test x y <=> BITS (/\) 64 x y = 0) /\
   (!x y. CMP NotTest x y <=> ~(BITS (/\) 64 x y = 0))|};
  {|!base size a. VALID base size a <=>
     ~(a < base) /\ ~(base + 8 * size < a + 8) /\
     BITS (\p q. p) 3 a 0 = 0|};
  {|(!a d x. INIT a d [] x = 0) /\
   (!a d w l x. INIT a d (CONS w l) x =
      if x = a then w else INIT (a + d) d l x)|};
  {|(!f:num->num a d. READ f a d 0 = []) /\
   (!f:num->num a d n. READ f a d (SUC n) =
      CONS (f a) (READ f (a + d) d n))|};
  {|(!base size d w pc r m. EXEC base size (Const d w) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then w else r x),m)) /\
   (!base size d s pc r m. EXEC base size (Mov d s) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then r s else r x),m)) /\
   (!base size d a pc r m. EXEC base size (Add d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then WADD (r d) (ARG a r) else r x),
            m)) /\
   (!base size d a pc r m. EXEC base size (Sub d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then WSUB (r d) (ARG a r) else r x),
            m)) /\
   (!base size d a pc r m. EXEC base size (And d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then BITS (/\) 64 (r d) (ARG a r)
                         else r x),m)) /\
   (!base size d a pc r m. EXEC base size (Or d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then BITS (\/) 64 (r d) (ARG a r)
                         else r x),m)) /\
   (!base size d a pc r m. EXEC base size (Xor d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then BITS (\p q. ~(p <=> q)) 64
                                         (r d) (ARG a r)
                         else r x),m)) /\
   (!base size d a pc r m. EXEC base size (Lsl d a) (pc,r,m) =
      if ARG a r < 64
      then SOME (SUC pc,(\x. if x = d then SHL (ARG a r) (r d)
                              else r x),m)
      else NONE) /\
   (!base size d a pc r m. EXEC base size (Lsr d a) (pc,r,m) =
      if ARG a r < 64
      then SOME (SUC pc,(\x. if x = d then SHR (ARG a r) (r d)
                              else r x),m)
      else NONE) /\
   (!base size d b k pc r m. EXEC base size (Load d b k) (pc,r,m) =
      if VALID base size (WADD (r b) k)
      then SOME (SUC pc,(\x. if x = d then m (WADD (r b) k) else r x),m)
      else NONE) /\
   (!base size s b k pc r m. EXEC base size (Store s b k) (pc,r,m) =
      if VALID base size (WADD (r b) k)
      then SOME (SUC pc,r,(\x. if x = WADD (r b) k then r s else m x))
      else NONE) /\
   (!base size t pc r m. EXEC base size (Jump t) (pc,r,m) = SOME (t,r,m)) /\
   (!base size c s a t pc r m. EXEC base size (JumpCmp c s a t) (pc,r,m) =
      SOME ((if CMP c (r s) (ARG a r) then t else SUC pc),r,m)) /\
   (!base size d t pc r m. EXEC base size (Loc d t) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then t else r x),m)) /\
   (!base size s pc r m. EXEC base size (JumpReg s) (pc,r,m) =
      SOME (r s,r,m))|};
  {|(!P base size. STEP P base size NONE = NONE) /\
   (!P base size pc r m. STEP P base size (SOME (pc,r,m)) =
      if pc < LENGTH P then EXEC base size (EL pc P) (pc,r,m)
      else if pc = LENGTH P then SOME (pc,r,m) else NONE)|};
  {|(!P base size s. RUN P base size 0 s = s) /\
   (!P base size n s.
      RUN P base size (SUC n) s = STEP P base size (RUN P base size n s))|}];;

(* ------------------------------------------------------------------------- *)
(* Definitions of the machine constants, from the specification.             *)
(* ------------------------------------------------------------------------- *)

let machine_defs = map (fun s -> define (parse_term s)) machine_spec_defs;;

let ARG_DEF,WADD_DEF,WSUB_DEF,HALF_DEF,BITS_DEF,SHL_DEF,SHR_DEF,CMP_DEF,
    VALID_DEF,INIT_DEF,READ_DEF,EXEC_DEF,STEP_DEF,RUN_DEF =
  match machine_defs with
    [a;b;c;d;e;f;g;h;i;j;k;l;m;n] -> a,b,c,d,e,f,g,h,i,j,k,l,m,n
  | _ -> failwith "machine_defs";;

let ARM_COMPUTATION = new_definition `ARM_COMPUTATION <=> F`;;

(* ------------------------------------------------------------------------- *)
(* The theorems for the activation, and the activation itself.               *)
(* ------------------------------------------------------------------------- *)

let machine_spec () =
  map parse_term machine_spec_num @
  flat (map (conjuncts o parse_term) machine_spec_defs);;

let machine_thms =
  let tac = FIRST (map (fun tac -> tac THEN NO_TAC)
    [REWRITE_TAC[NUMERAL];
     REWRITE_TAC[REWRITE_RULE[NUMERAL] BIT0_THM];
     REWRITE_TAC[REWRITE_RULE[NUMERAL] BIT1_THM];
     REWRITE_TAC[LENGTH; EL; HD; TL; ODD];
     ARITH_TAC]) in
  let num_thm t =
    try prove(t, tac) with Failure _ ->
    PURE_REWRITE_RULE[NUMERAL] (prove(subst [`0`,`_0`] t, tac)) in
  map (num_thm o parse_term) machine_spec_num @
  flat (map CONJUNCTS machine_defs);;

let machine_active = ref false;;

let machine_activate ths =
  let spec = machine_spec () in
  if length ths = length spec &&
     forall2 (fun th t -> hyp th = [] && aconv (concl th) t) ths spec
  then machine_active := true
  else failwith "machine_activate: not the specified theorems";;
