(* ========================================================================= *)
(* Semantics of the machine-code subset, for a low-level compute rule.      *)
(*                                                                           *)
(* A program is a list of instructions; the pc is an index in that list and *)
(* pc = LENGTH P means halted.  Registers and memory are functions from     *)
(* num to num (words are numbers below 2^64); memory is in bytes, only the  *)
(* aligned words in [lo, hi) may be accessed.  STEP gives NONE (fault) on   *)
(* an access outside that range, a shift by 64 or more, and a pc beyond the *)
(* end; a halted state steps to itself.                                     *)
(*                                                                           *)
(* The rule (not in this file) would be                                     *)
(*                                                                           *)
(*   MACHINE_RUN : thm -> term list -> thm                                  *)
(*                                                                           *)
(*   |- !n. ~(RUN P lo hi n (SOME (0,(\x. 0),INITMEM lo data)) = NONE)       *)
(*   ---------------------------------------------------------------------- *)
(*   ARM_COMPUTATION |- ?n r m.                                             *)
(*     RUN P lo hi n (SOME (0,(\x. 0),INITMEM lo data)) =                   *)
(*     SOME (LENGTH P,r,m) /\ r k1 = v1 /\ ... /\ m a1 = w1 /\ ...           *)
(*                                                                           *)
(* where the term list gives the observed registers and addresses.  It is   *)
(* only available after machine_activate has been given theorems with      *)
(* exactly the conclusions in machine_spec: from those (and the logic) the *)
(* result can in principle be proved by unfolding the run.                 *)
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
(* The specification: what must hold for the rule to be meaningful.         *)
(* The machine part is also used as the definition of the constants.        *)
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
  {|!lo hi a. VALID lo hi a <=>
     ~(a < lo) /\ ~(hi < a + 8) /\ BITS (\p q. p) 3 a 0 = 0|};
  {|(!a x. INITMEM a [] x = 0) /\
   (!a w l x. INITMEM a (CONS w l) x =
      if x = a then w else INITMEM (a + 8) l x)|};
  {|(!lo hi d w pc r m. EXEC lo hi (Const d w) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then w else r x),m)) /\
   (!lo hi d s pc r m. EXEC lo hi (Mov d s) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then r s else r x),m)) /\
   (!lo hi d a pc r m. EXEC lo hi (Add d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then WADD (r d) (ARG a r) else r x),
            m)) /\
   (!lo hi d a pc r m. EXEC lo hi (Sub d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then WSUB (r d) (ARG a r) else r x),
            m)) /\
   (!lo hi d a pc r m. EXEC lo hi (And d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then BITS (/\) 64 (r d) (ARG a r)
                         else r x),m)) /\
   (!lo hi d a pc r m. EXEC lo hi (Or d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then BITS (\/) 64 (r d) (ARG a r)
                         else r x),m)) /\
   (!lo hi d a pc r m. EXEC lo hi (Xor d a) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then BITS (\p q. ~(p <=> q)) 64
                                         (r d) (ARG a r)
                         else r x),m)) /\
   (!lo hi d a pc r m. EXEC lo hi (Lsl d a) (pc,r,m) =
      if ARG a r < 64
      then SOME (SUC pc,(\x. if x = d then SHL (ARG a r) (r d)
                              else r x),m)
      else NONE) /\
   (!lo hi d a pc r m. EXEC lo hi (Lsr d a) (pc,r,m) =
      if ARG a r < 64
      then SOME (SUC pc,(\x. if x = d then SHR (ARG a r) (r d)
                              else r x),m)
      else NONE) /\
   (!lo hi d b k pc r m. EXEC lo hi (Load d b k) (pc,r,m) =
      if VALID lo hi (WADD (r b) k)
      then SOME (SUC pc,(\x. if x = d then m (WADD (r b) k) else r x),m)
      else NONE) /\
   (!lo hi s b k pc r m. EXEC lo hi (Store s b k) (pc,r,m) =
      if VALID lo hi (WADD (r b) k)
      then SOME (SUC pc,r,(\x. if x = WADD (r b) k then r s else m x))
      else NONE) /\
   (!lo hi t pc r m. EXEC lo hi (Jump t) (pc,r,m) = SOME (t,r,m)) /\
   (!lo hi c s a t pc r m. EXEC lo hi (JumpCmp c s a t) (pc,r,m) =
      SOME ((if CMP c (r s) (ARG a r) then t else SUC pc),r,m)) /\
   (!lo hi d t pc r m. EXEC lo hi (Loc d t) (pc,r,m) =
      SOME (SUC pc,(\x. if x = d then t else r x),m)) /\
   (!lo hi s pc r m. EXEC lo hi (JumpReg s) (pc,r,m) =
      SOME (r s,r,m))|};
  {|(!P lo hi. STEP P lo hi NONE = NONE) /\
   (!P lo hi pc r m. STEP P lo hi (SOME (pc,r,m)) =
      if pc < LENGTH P then EXEC lo hi (EL pc P) (pc,r,m)
      else if pc = LENGTH P then SOME (pc,r,m) else NONE)|};
  {|(!P lo hi s. RUN P lo hi 0 s = s) /\
   (!P lo hi n s. RUN P lo hi (SUC n) s = STEP P lo hi (RUN P lo hi n s))|}];;

(* ------------------------------------------------------------------------- *)
(* Definitions of the machine constants, from the specification.            *)
(* ------------------------------------------------------------------------- *)

let machine_defs = map (fun s -> define (parse_term s)) machine_spec_defs;;

let ARG_DEF,WADD_DEF,WSUB_DEF,HALF_DEF,BITS_DEF,SHL_DEF,SHR_DEF,CMP_DEF,
    VALID_DEF,INITMEM_DEF,EXEC_DEF,STEP_DEF,RUN_DEF =
  match machine_defs with
    [a;b;c;d;e;f;g;h;i;j;k;l;m] -> a,b,c,d,e,f,g,h,i,j,k,l,m
  | _ -> failwith "machine_defs";;

let ARM_COMPUTATION = new_definition `ARM_COMPUTATION <=> F`;;

(* ------------------------------------------------------------------------- *)
(* The theorems for the activation, and the activation itself.              *)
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
