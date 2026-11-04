(* ========================================================================= *)
(* The low-level compute rule ARM_COMPUTE: the trusted part, to be loaded    *)
(* early (right after parser.ml in hol_lib.ml; tools/holarm.sh builds such a *)
(* HOL Light; it can also be loaded later).  In Candle this would be part of *)
(* the kernel.  Everything the rule means is fixed here: the signature       *)
(* (types and constants with their types) and the statements of the          *)
(* theorems that must have been proved before arm_activate enables the       *)
(* rule.  The constants are not defined here: that is done much later, by    *)
(* any file that proves exactly these statements (hol/arm_machine.ml).       *)
(* Until then the statements are only strings; arm_activate parses them,     *)
(* when the constants exist.                                                 *)
(*                                                                           *)
(* The semantics: a program is a list of instructions; the pc is an index    *)
(* in that list and pc = LENGTH P means halted.  Registers and memory are    *)
(* functions from num to num (words are numbers below 2^64); memory is in    *)
(* bytes, only the aligned words in [base, base + 8 * size) may be           *)
(* accessed.  STEP gives NONE (fault) on an access outside that range, a     *)
(* shift by 64 or more, and a pc beyond the end; a halted state steps to     *)
(* itself.  INIT a d l is the function with the values l at a, a + d, ...    *)
(* and 0 elsewhere; READ f a d n is the list of the n values of f at a,      *)
(* a + d, ...                                                                *)
(*                                                                           *)
(* The rule:                                                                 *)
(*                                                                           *)
(*   A |- !n. ~(RUN P base size n s = NONE)                                  *)
(*   ------------------------------------------------- ARM_COMPUTE lo len    *)
(*   A, ARM_COMPUTATION |- ?n r m.                                           *)
(*     RUN P base size n s = SOME (LENGTH P,r,m) /\                          *)
(*     READ r 0 1 k = [v0; ...] /\ READ m lo 8 len = [w1; ...]               *)
(*                                                                           *)
(* where s = SOME (0,INIT 0 1 regs,INIT base 8 data) and k = LENGTH regs.    *)
(* ARM_COMPUTATION is defined as F, so the rule is trivially sound in HOL    *)
(* Light (no kernel change); activation is about meaning: from the           *)
(* specified theorems (and the logic) the result can in principle be         *)
(* proved by unfolding the run.  This file uses only fusion.ml and the       *)
(* syntax functions up to parser.ml (basics, printer, parser); it parses     *)
(* only when the rule is activated or used.                                  *)
(*                                                                           *)
(* The implementation (prototype): the program is assembled for AArch64      *)
(* Linux, run natively in a separate process, and the registers and the      *)
(* requested memory are read back.  No run-time checks: the safety theorem   *)
(* says that the program does not fault, so the native code only has to      *)
(* agree with EXEC on non-faults.  Register i of the semantics is xi         *)
(* (0 <= i <= 30), memory is at the address base (the same addresses as in   *)
(* the semantics), the code after the memory.  Immediates that AArch64       *)
(* cannot encode, and the jump table of JumpReg, use a scratch register:     *)
(* one that the program does not mention (its initial value is restored at   *)
(* the end), or if there is none, one saved on the native stack, which the   *)
(* program cannot reach.  Values of Loc are instruction indices, JumpReg     *)
(* goes through a table of branches.  The rule rejects (fails on) words      *)
(* >= 2^64, register numbers > 30, more than 31 initial registers, more      *)
(* data than memory, a base that is not a multiple of 4096 or below 65536,   *)
(* memory beyond 2^40, and a requested part of memory that is not aligned    *)
(* or not inside the memory.                                                 *)
(* ========================================================================= *)

#load "unix.cma";;

module type Arm_rule = sig
  val arm_types : (string * int) list
  val arm_constants : (string * string) list
  val arm_spec_logic : string list
  val arm_spec_num : string list
  val arm_spec_defs : string list
  val arm_spec : unit -> term list
  val ARM_COMPUTATION : thm
  val arm_activate : thm list -> unit
  val arm_active : unit -> bool
  val ARM_COMPUTE : thm -> term -> term -> thm
  val arm_times : unit -> float * float * float
end;;

module Arm_rule : Arm_rule = struct

let arm_fail s = failwith ("ARM_COMPUTE: " ^ s)

(* ------------------------------------------------------------------------- *)
(* The signature: types with their arities, constants with their types.      *)
(* Only bool, fun, = and @ exist when this file is loaded (fusion.ml);       *)
(* everything else, the logical constants included, is checked when the      *)
(* rule is activated.                                                        *)
(* ------------------------------------------------------------------------- *)

let arm_types =
  ["bool",0; "fun",2; "num",0; "prod",2; "list",1; "option",1;
   "marg",0; "mcmp",0; "minstr",0]

let arm_constants =
  ["=","A->A->bool"; "T","bool"; "F","bool"; "~","bool->bool";
   "/\\","bool->bool->bool"; "\\/","bool->bool->bool";
   "==>","bool->bool->bool"; "!","(A->bool)->bool"; "?","(A->bool)->bool";
   "COND","bool->A->A->A";
   "NUMERAL","num->num"; "BIT0","num->num"; "BIT1","num->num";
   "_0","num"; "SUC","num->num"; "+","num->num->num";
   "-","num->num->num"; "*","num->num->num"; "<","num->num->bool";
   "ODD","num->bool";
   ",","A->B->A#B"; "SOME","A->A option"; "NONE","A option";
   "CONS","A->A list->A list"; "NIL","A list";
   "LENGTH","A list->num"; "EL","num->A list->A";
   "Reg","num->marg"; "Imm","num->marg";
   "Equal","mcmp"; "NotEqual","mcmp"; "Lower","mcmp";
   "NotLower","mcmp"; "Test","mcmp"; "NotTest","mcmp";
   "Const","num->num->minstr"; "Mov","num->num->minstr";
   "Add","num->marg->minstr"; "Sub","num->marg->minstr";
   "And","num->marg->minstr"; "Or","num->marg->minstr";
   "Xor","num->marg->minstr"; "Lsl","num->marg->minstr";
   "Lsr","num->marg->minstr"; "Load","num->num->num->minstr";
   "Store","num->num->num->minstr"; "Jump","num->minstr";
   "JumpCmp","mcmp->num->marg->num->minstr";
   "Loc","num->num->minstr"; "JumpReg","num->minstr";
   "ARG","marg->(num->num)->num"; "WADD","num->num->num";
   "WSUB","num->num->num"; "HALF","num->num";
   "BITS","(bool->bool->bool)->num->num->num->num";
   "SHL","num->num->num"; "SHR","num->num->num";
   "CMP","mcmp->num->num->bool"; "VALID","num->num->num->bool";
   "INIT","num->num->num list->num->num";
   "READ","(num->num)->num->num->num->num list";
   "EXEC","num->num->minstr->num#(num->num)#(num->num)->" ^
          "(num#(num->num)#(num->num))option";
   "STEP","minstr list->num->num->(num#(num->num)#(num->num))option->" ^
          "(num#(num->num)#(num->num))option";
   "RUN","minstr list->num->num->num->" ^
         "(num#(num->num)#(num->num))option->" ^
         "(num#(num->num)#(num->num))option"]

(* ------------------------------------------------------------------------- *)
(* The theorems: the definitions of the logical constants (as in bool.ml)    *)
(* and the clauses of the conditional, standard facts about numbers and      *)
(* lists (phrased with _0), and the equations of the machine constants.      *)
(* ------------------------------------------------------------------------- *)

let arm_spec_logic =
 ["T = ((\\p:bool. p) = (\\p:bool. p))";
  "(/\\) = \\p q. (\\f:bool->bool->bool. f p q) = (\\f. f T T)";
  "(==>) = \\p q. p /\\ q <=> p";
  "(!) = \\P:A->bool. P = \\x. T";
  "(?) = \\P:A->bool. !q. (!x. P x ==> q) ==> q";
  "(\\/) = \\p q. !r. (p ==> r) ==> (q ==> r) ==> r";
  "F = !p:bool. p";
  "(~) = \\p. p ==> F";
  "!a:A b. (if T then a else b) = a";
  "!a:A b. (if F then a else b) = b"]

let arm_spec_num =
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
  "!n h:A t. EL (SUC n) (CONS h t) = EL n t"]

let arm_spec_defs =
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
      RUN P base size (SUC n) s = STEP P base size (RUN P base size n s))|}]

let arm_spec () =
  map parse_term (arm_spec_logic @ arm_spec_num) @
  flat (map (conjuncts o parse_term) arm_spec_defs)

(* ------------------------------------------------------------------------- *)
(* The constant ARM_COMPUTATION and the activation.                          *)
(* ------------------------------------------------------------------------- *)

(* ARM_COMPUTATION = ((\p. p) = (\p. (\x. x) = (\x. x))), that is F          *)
(* (!p. p) with ! and T unfolded, built from the primitives                  *)

let ARM_COMPUTATION =
  let b = mk_type("bool",[]) in
  let p = mk_var("p",b) and x = mk_var("x",b) in
  let t = mk_eq(mk_abs(x,x),mk_abs(x,x)) in
  new_basic_definition
    (mk_eq(mk_var("ARM_COMPUTATION",b),mk_eq(mk_abs(p,p),mk_abs(p,t))))

(* ARM_COMPUTATION |- tm, with only the primitive rules *)

let arm_contr =
  let sym th =
    let l,_ = dest_eq (concl th) in
    let e = rator (rator (concl th)) in
    EQ_MP (MK_COMB(MK_COMB(REFL e,th),REFL l)) (REFL l) in
  let th1 = EQ_MP ARM_COMPUTATION
              (ASSUME (fst (dest_eq (concl ARM_COMPUTATION)))) in
  let l,r = dest_eq (concl th1) in
  let p,t = dest_abs r in
  let th2 = TRANS (sym (BETA (mk_comb(l,p))))
              (TRANS (MK_COMB(th1,REFL p)) (BETA (mk_comb(r,p)))) in
  let x = rand t in
  fun tm -> EQ_MP (sym (INST [tm,p] th2)) (REFL x)

let active = ref false

let arm_active () = !active

let template = ref (mk_var("template",mk_type("bool",[])))

let arm_activate ths =
  let same_type c ty =
    let ty' = get_const_type c in
    can (type_match ty ty') [] && can (type_match ty' ty) [] in
  if not (forall (fun (s,n) -> can get_type_arity s && get_type_arity s = n)
            arm_types)
  then failwith "arm_activate: types";
  if not (forall (fun (c,ty) ->
            can get_const_type c && same_type c (parse_type ty))
            arm_constants)
  then failwith "arm_activate: constants";
  let spec = arm_spec () in
  if not (forall (fun t -> frees t = []) spec)
  then failwith "arm_activate: free variables in the specification";
  if length ths = length spec &&
     forall2 (fun th t -> hyp th = [] && aconv (concl th) t) ths spec
  then begin
    template := parse_term
     "?n r m. RUN P base size n s = SOME (LENGTH P,r,m) /\\
              READ r 0 1 k = vs /\\ READ m lo 8 len = ws";
    active := true
  end
  else failwith "arm_activate: not the specified theorems"

let arm_bound = power_num (num 2) (num 64)

let arm_num tm =
  try dest_numeral tm with Failure _ -> arm_fail "not a numeral"

let arm_int64 n =
  let k = power_num (num 2) (num 32) in
  let hi = Num.int_of_num (quo_num n k)
  and lo = Num.int_of_num (mod_num n k) in
  Int64.logor (Int64.shift_left (Int64.of_int hi) 32) (Int64.of_int lo)

let arm_of_int64 v =
  let k = power_num (num 2) (num 32) in
  let hi = Int64.to_int (Int64.shift_right_logical v 32)
  and lo = Int64.to_int (Int64.logand v 0xFFFFFFFFL) in
  Num.num_of_int hi */ k +/ Num.num_of_int lo

let arm_word tm =
  let n = arm_num tm in
  if n </ arm_bound then arm_int64 n else arm_fail "not a word"

let arm_reg tm =
  let n = arm_num tm in
  if n </ num 31 then Num.int_of_num n else arm_fail "not a register"

let arm_list tm =
  let rec go acc tm =
    match tm with
      Comb(Comb(Const("CONS",_),h),t) -> go (h::acc) t
    | Const("NIL",_) -> List.rev acc
    | _ -> arm_fail "not a list" in
  go [] tm

(* numerals and lists of numerals, built from the constants (nums.ml and     *)
(* lists.ml are not loaded yet when this file is)                            *)

let arm_mk_num n =
  let c s = mk_const(s,[]) in
  let rec go n =
    if n =/ num 0 then c "_0"
    else mk_comb(c (if mod_num n (num 2) =/ num 0 then "BIT0" else "BIT1"),
                 go (quo_num n (num 2))) in
  mk_comb(c "NUMERAL",go n)

let arm_mk_list ns =
  let num_ty = mk_type("num",[]) in
  let list_ty = mk_type("list",[num_ty]) in
  let cons = mk_const("CONS",
    type_match (get_const_type "CONS") (mk_fun_ty num_ty
      (mk_fun_ty list_ty list_ty)) [])
  and nil = mk_const("NIL",type_match (get_const_type "NIL") list_ty []) in
  List.fold_left (fun t h -> mk_comb(mk_comb(cons,arm_mk_num h),t)) nil
    (List.rev ns)

let arm_dest_pair tm =
  match tm with
    Comb(Comb(Const(",",_),a),b) -> a,b
  | _ -> arm_fail "not a pair"

type arm_arg = A_reg of int | A_imm of int64

type arm_instr =
    I_const of int * int64
  | I_mov of int * int
  | I_op of string * int * arm_arg
  | I_load of int * int * int64
  | I_store of int * int * int64
  | I_jump of num
  | I_jumpcmp of string * int * arm_arg * num
  | I_loc of int * int64
  | I_jumpreg of int

let arm_arg tm =
  match tm with
    Comb(Const("Reg",_),x) -> A_reg (arm_reg x)
  | Comb(Const("Imm",_),x) -> A_imm (arm_word x)
  | _ -> arm_fail "not an argument"

let arm_instr tm =
  let f,args = strip_comb tm in
  let name = match f with Const(n,_) -> n | _ -> arm_fail "instruction" in
  match name,args with
    "Const",[d;w] -> I_const(arm_reg d,arm_word w)
  | "Mov",[d;s] -> I_mov(arm_reg d,arm_reg s)
  | ("Add"|"Sub"|"And"|"Or"|"Xor"|"Lsl"|"Lsr"),[d;a] ->
      I_op(name,arm_reg d,arm_arg a)
  | "Load",[d;b;k] -> I_load(arm_reg d,arm_reg b,arm_word k)
  | "Store",[s;b;k] -> I_store(arm_reg s,arm_reg b,arm_word k)
  | "Jump",[t] -> I_jump(arm_num t)
  | "JumpCmp",[Const(c,_);s;a;t] ->
      if mem c ["Equal";"NotEqual";"Lower";"NotLower";"Test";"NotTest"]
      then I_jumpcmp(c,arm_reg s,arm_arg a,arm_num t)
      else arm_fail "not a comparison"
  | "Loc",[d;t] -> I_loc(arm_reg d,arm_word t)
  | "JumpReg",[s] -> I_jumpreg(arm_reg s)
  | _ -> arm_fail "not an instruction"

(* ------------------------------------------------------------------------- *)
(* Immediates.                                                               *)
(* ------------------------------------------------------------------------- *)

let arm_ule a b = Int64.unsigned_compare a b <= 0

let arm_imm12 v = arm_ule v 4095L

let arm_imm12s v =
  Int64.logand v 4095L = 0L && arm_ule (Int64.shift_right_logical v 12) 4095L

(* AArch64 logical immediate: a replicated rotated run of ones *)

let arm_bitmask v =
  let bit x i = Int64.logand (Int64.shift_right_logical x i) 1L in
  let rep e =
    let mask =
      if e = 64 then (-1L) else Int64.sub (Int64.shift_left 1L e) 1L in
    let p = Int64.logand v mask in
    let rec same i = i >= 64 ||
      (Int64.logand (Int64.shift_right_logical v i) mask = p &&
       same (i + e)) in
    let rec changes i n =
      if i >= e then n
      else changes (i + 1)
             (if bit p i = bit p ((i + 1) mod e) then n else n + 1) in
    (e = 64 || same e) && changes 0 0 = 2 in
  v <> 0L && v <> (-1L) && exists rep [2;4;8;16;32;64]

(* ------------------------------------------------------------------------- *)
(* Assembly.                                                                 *)
(* ------------------------------------------------------------------------- *)

let arm_asm regs code ndata size lo len =
  let b = Buffer.create 65536 in
  let emit s = Buffer.add_string b s; Buffer.add_char b '\n' in
  let n = Array.length code in
  let label t =
    if t <=/ num n then "L" ^ string_of_num t else "fault" in
  let const r v =
    let chunk k =
      Int64.logand (Int64.shift_right_logical v (16 * k)) 0xFFFFL in
    emit (Printf.sprintf "  movz x%d, #0x%Lx" r (chunk 0));
    List.iter (fun k -> if chunk k <> 0L then
      emit (Printf.sprintf "  movk x%d, #0x%Lx, lsl #%d" r (chunk k) (16 * k)))
      [1;2;3] in
  (* the scratch register: one that P does not mention (restored at the      *)
  (* end), otherwise one saved on the native stack around its use            *)
  let used = Array.make 31 false in
  Array.iter (fun ins ->
    let arg a = match a with A_reg s -> [s] | A_imm _ -> [] in
    List.iter (fun r -> used.(r) <- true)
      (match ins with
         I_const(d,_) | I_loc(d,_) | I_jumpreg d -> [d]
       | I_mov(d,s) | I_load(d,s,_) | I_store(d,s,_) -> [d; s]
       | I_op(_,d,a) | I_jumpcmp(_,d,a,_) -> d :: arg a
       | I_jump _ -> [])) code;
  let free =
    let rec go i = if i > 30 then None
                   else if used.(i) then go (i + 1) else Some i in go 0 in
  let tmp avoid =
    let rec go i = if mem i avoid then go (i + 1) else i in go 0 in
  let push t = emit (Printf.sprintf "  str x%d, [sp, #-16]!" t)
  and pop t = emit (Printf.sprintf "  ldr x%d, [sp], #16" t) in
  (* instruction f with operand v in a scratch register *)
  let via avoid v f =
    match free with
      Some t -> const t v; f (Printf.sprintf "x%d" t)
    | None ->
        let t = tmp avoid in
        push t; const t v; f (Printf.sprintf "x%d" t); pop t in
  let arith op d a =
    let neg = if op = "add" then "sub" else "add" in
    let ins op2 = emit (Printf.sprintf "  %s x%d, x%d, %s" op d d op2) in
    match a with
      A_reg s -> ins (Printf.sprintf "x%d" s)
    | A_imm v ->
        let w = Int64.neg v in
        if arm_imm12 v then ins (Printf.sprintf "#%Ld" v)
        else if arm_imm12s v then
          ins (Printf.sprintf "#%Ld, lsl #12" (Int64.shift_right_logical v 12))
        else if arm_imm12 w then
          emit (Printf.sprintf "  %s x%d, x%d, #%Ld" neg d d w)
        else if arm_imm12s w then
          emit (Printf.sprintf "  %s x%d, x%d, #%Ld, lsl #12" neg d d
                  (Int64.shift_right_logical w 12))
        else via [d] v ins in
  let logic op d a =
    let ins op2 = emit (Printf.sprintf "  %s x%d, x%d, %s" op d d op2) in
    match a with
      A_reg s -> ins (Printf.sprintf "x%d" s)
    | A_imm v -> if arm_bitmask v then ins (Printf.sprintf "#0x%Lx" v)
                 else via [d] v ins in
  let shift op d a =
    match a with
      A_reg s -> emit (Printf.sprintf "  %s x%d, x%d, x%d" op d d s)
    | A_imm v ->
        if arm_ule v 63L then
          emit (Printf.sprintf "  %s x%d, x%d, #%Ld" op d d v)
        else emit "  b fault" in
  let memop op r base k =
    let signed = Int64.compare k (-256L) >= 0 && Int64.compare k 255L <= 0 in
    if Int64.logand k 7L = 0L && arm_ule k 32760L then
      emit (Printf.sprintf "  %s x%d, [x%d, #%Ld]" op r base k)
    else if signed then
      emit (Printf.sprintf "  %s x%d, [x%d, #%Ld]"
              (if op = "ldr" then "ldur" else "stur") r base k)
    else via [r; base] k
      (fun op2 ->
         emit (Printf.sprintf "  %s x%d, [x%d, %s]" op r base op2)) in
  let compare c s a =
    let test = c = "Test" || c = "NotTest" in
    let ins op2 =
      let name = if test then "tst" else "cmp" in
      emit (Printf.sprintf "  %s x%d, %s" name s op2) in
    match a with
      A_reg x -> ins (Printf.sprintf "x%d" x)
    | A_imm v ->
        let w = Int64.neg v in
        if test then
          if arm_bitmask v then ins (Printf.sprintf "#0x%Lx" v)
          else via [s] v ins
        else if arm_imm12 v then ins (Printf.sprintf "#%Ld" v)
        else if arm_imm12s v then
          ins (Printf.sprintf "#%Ld, lsl #12" (Int64.shift_right_logical v 12))
        else if arm_imm12 w then emit (Printf.sprintf "  cmn x%d, #%Ld" s w)
        else via [s] v ins in
  let tables = Array.make 3 false in
  emit "  .text";
  emit "  .global _start";
  emit "_start:";
  for i = 0 to 30 do
    const i (if i < Array.length regs then regs.(i) else 0L)
  done;
  Array.iteri (fun i ins ->
    emit (Printf.sprintf "L%d:" i);
    match ins with
      I_const(d,w) -> const d w
    | I_mov(d,s) -> emit (Printf.sprintf "  mov x%d, x%d" d s)
    | I_op("Add",d,a) -> arith "add" d a
    | I_op("Sub",d,a) -> arith "sub" d a
    | I_op("And",d,a) -> logic "and" d a
    | I_op("Or",d,a) -> logic "orr" d a
    | I_op("Xor",d,a) -> logic "eor" d a
    | I_op("Lsl",d,a) -> shift "lsl" d a
    | I_op("Lsr",d,a) -> shift "lsr" d a
    | I_op(_,_,_) -> arm_fail "operation"
    | I_load(d,b,k) -> memop "ldr" d b k
    | I_store(s,b,k) -> memop "str" s b k
    | I_jump t -> emit ("  b " ^ label t)
    | I_jumpcmp(c,s,a,t) ->
        compare c s a;
        let cc = assoc c ["Equal","eq"; "NotEqual","ne"; "Lower","lo";
                          "NotLower","hs"; "Test","eq"; "NotTest","ne"] in
        emit (Printf.sprintf "  b.%s %s" cc (label t))
    | I_loc(d,t) -> const d t
    | I_jumpreg s ->
        let t,k,sh =
          match free with
            Some t -> t,2,2
          | None -> let t = if s = 0 then 1 else 0 in push t; t,t,3 in
        tables.(k) <- true;
        emit (Printf.sprintf "  adrp x%d, jtab%d" t k);
        emit (Printf.sprintf "  add x%d, x%d, :lo12:jtab%d" t t k);
        emit (Printf.sprintf "  add x%d, x%d, x%d, lsl #%d" t t s sh);
        emit (Printf.sprintf "  br x%d" t)) code;
  (* halt: write the registers and the memory part to stdout, exit 0         *)
  emit (Printf.sprintf "L%d:" n);
  (match free with
     Some t -> const t (if t < Array.length regs then regs.(t) else 0L)
   | None -> ());
  emit "  sub sp, sp, #256";
  for i = 0 to 14 do
    emit (Printf.sprintf "  stp x%d, x%d, [sp, #%d]" (2 * i) (2 * i + 1)
            (16 * i))
  done;
  emit "  str x30, [sp, #240]";
  emit "  mov x1, sp";
  const 2 (Int64.of_int (8 * Array.length regs));
  emit "  bl writeall";
  const 1 lo;
  const 2 (Int64.mul 8L len);
  emit "  bl writeall";
  emit "  mov x0, #0";
  emit "  mov x8, #93";
  emit "  svc #0";
  emit "writeall:";
  emit "  cbz x2, 2f";
  emit "1:";
  emit "  mov x0, #1";
  emit "  mov x8, #64";
  emit "  svc #0";
  emit "  cmp x0, #0";
  emit "  b.le fault";
  emit "  add x1, x1, x0";
  emit "  sub x2, x2, x0";
  emit "  cbnz x2, 1b";
  emit "2:";
  emit "  ret";
  emit "fault:";
  emit "  mov x0, #3";
  emit "  mov x8, #93";
  emit "  svc #0";
  for k = 0 to 2 do
    if tables.(k) then begin
      emit (Printf.sprintf "jtab%d:" k);
      for i = 0 to n do
        if k < 2 then pop k;
        emit (Printf.sprintf "  b L%d" i)
      done
    end
  done;
  emit "  .data";
  emit "  .global mem";
  emit "mem:";
  Array.iter (fun v -> emit (Printf.sprintf "  .quad 0x%Lx" v)) ndata;
  emit "  .bss";
  emit "  .global rest";
  emit "rest:";
  let r = Int64.mul 8L (Int64.sub size (Int64.of_int (Array.length ndata))) in
  if r <> 0L then emit (Printf.sprintf "  .zero %Ld" r);
  Buffer.contents b

let arm_script base ndata code =
  String.concat "\n"
   ["ENTRY(_start)"; "SECTIONS"; "{";
    Printf.sprintf "  . = 0x%Lx;" base;
    "  .data : { *(.data) }";
    "  .bss : { *(.bss) }";
    Printf.sprintf "  . = 0x%Lx;" code;
    "  .text : { *(.text) }";
    Printf.sprintf "  ASSERT(mem == 0x%Lx, \"memory not at base\")" base;
    Printf.sprintf "  ASSERT(rest == mem + %d, \"memory not contiguous\")"
      (8 * ndata);
    "}"; ""]

(* ------------------------------------------------------------------------- *)
(* Running: assemble, link, run, read the words written to stdout.           *)
(* ------------------------------------------------------------------------- *)

let arm_write file s =
  let c = open_out_bin file in output_string c s; close_out c

(* wall-clock times of the last run: writing the files, assembling and       *)
(* linking, running                                                          *)

let times = ref (0.0,0.0,0.0)

let arm_run regs code data base size lo len =
  let t0 = Unix.gettimeofday () in
  let p = Filename.temp_file "arm" "" in
  let q = Filename.quote in
  let files = [p; p ^ ".s"; p ^ ".ld"; p ^ ".o"; p ^ ".x"; p ^ ".out"] in
  let clean () = List.iter (fun f -> try Sys.remove f with Sys_error _ -> ())
                   files in
  try
    let top = Int64.add base (Int64.mul 8L size) in
    let code_at =
      Int64.add (Int64.logand (Int64.add top 0xFFFFL) (Int64.lognot 0xFFFFL))
        0x10000L in
    arm_write (p ^ ".s") (arm_asm regs code data size lo len);
    arm_write (p ^ ".ld") (arm_script base (Array.length data) code_at);
    let build = Printf.sprintf "as -o %s %s && ld -static -T %s -o %s %s"
      (q (p ^ ".o")) (q (p ^ ".s")) (q (p ^ ".ld")) (q (p ^ ".x"))
      (q (p ^ ".o")) in
    let t1 = Unix.gettimeofday () in
    if Sys.command build <> 0 then arm_fail "assembling failed";
    let t2 = Unix.gettimeofday () in
    if Sys.command (q (p ^ ".x") ^ " > " ^ q (p ^ ".out")) <> 0 then
      arm_fail "running failed";
    let t3 = Unix.gettimeofday () in
    times := (t1 -. t0,t2 -. t1,t3 -. t2);
    let c = open_in_bin (p ^ ".out") in
    let s = really_input_string c (in_channel_length c) in
    close_in c;
    let k = Array.length regs in
    if String.length s <> 8 * (k + Int64.to_int len) then
      arm_fail "wrong output size";
    let words = Array.init (k + Int64.to_int len) (fun i ->
      arm_of_int64 (String.get_int64_le s (8 * i))) in
    clean ();
    Array.to_list (Array.sub words 0 k),
    Array.to_list (Array.sub words k (Int64.to_int len))
  with e -> clean (); raise e

(* ------------------------------------------------------------------------- *)
(* The rule.                                                                 *)
(* ------------------------------------------------------------------------- *)

let ARM_COMPUTE =
  let num_value tm v =
    if arm_num tm =/ num v then () else arm_fail "unexpected number" in
  fun th lo_tm len_tm ->
    if not !active then arm_fail "not activated";
    let state_ty = parse_type "(num#(num->num)#(num->num))option" in
    let vars = map parse_term
      ["P:minstr list"; "base:num"; "size:num";
       "s:(num#(num->num)#(num->num))option"; "k:num"; "lo:num";
       "len:num"; "vs:num list"; "ws:num list"] in
    let nv,body = try dest_forall (concl th)
                  with Failure _ -> arm_fail "not a forall" in
    let l,r = try dest_eq (dest_neg body)
              with Failure _ -> arm_fail "not a negated equation" in
    (match r with
       Const("NONE",ty) when ty = state_ty -> ()
     | _ -> arm_fail "not NONE");
    let f,args = strip_comb l in
    let p_tm,base_tm,size_tm,s_tm =
      match f,args with
        Const("RUN",_),[p;b;sz;n;s] when n = nv -> p,b,sz,s
      | _ -> arm_fail "not RUN" in
    let regs_tm,base2_tm,data_tm =
      match s_tm with
        Comb(Const("SOME",_),pair) ->
          let pc,rm = arm_dest_pair pair in
          let r0,m0 = arm_dest_pair rm in
          num_value pc 0;
          (match strip_comb r0,strip_comb m0 with
             (Const("INIT",_),[a;d;regs]),(Const("INIT",_),[b;e;data]) ->
               num_value a 0; num_value d 1; num_value e 8; regs,b,data
           | _ -> arm_fail "not INIT")
      | _ -> arm_fail "not SOME" in
    let code = Array.map arm_instr (Array.of_list (arm_list p_tm)) in
    let regs = Array.map arm_word (Array.of_list (arm_list regs_tm)) in
    let data = Array.map arm_word (Array.of_list (arm_list data_tm)) in
    let base = arm_num base_tm and size = arm_num size_tm in
    let lo = arm_num lo_tm and len = arm_num len_tm in
    if not (arm_num base2_tm =/ base) then arm_fail "two bases";
    if Array.length regs > 31 then arm_fail "too many registers";
    if num (Array.length data) >/ size then arm_fail "data too large";
    if base </ num 65536 || not (mod_num base (num 4096) =/ num 0) then
      arm_fail "base";
    let top = base +/ num 8 */ size in
    if top >/ power_num (num 2) (num 40) then arm_fail "memory too large";
    if lo </ base || lo +/ num 8 */ len >/ top ||
       not (mod_num lo (num 8) =/ num 0) then arm_fail "requested part";
    let vs,ws = arm_run regs code data (arm_int64 base) (arm_int64 size)
                  (arm_int64 lo) (arm_int64 len) in
    let tm = vsubst (zip
      [p_tm; base_tm; size_tm; s_tm; arm_mk_num (num (Array.length regs));
       lo_tm; len_tm; arm_mk_list vs; arm_mk_list ws] vars) !template in
    EQ_MP (arm_contr (mk_eq(concl th,tm))) th

let arm_times () = !times

end;;

include Arm_rule;;
