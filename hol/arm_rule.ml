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
(* when the constants exist.  This file uses only fusion.ml and the syntax   *)
(* functions up to parser.ml.                                                *)
(*                                                                           *)
(* The semantics (the simple layer: everything is a num): a program is a     *)
(* list of AArch64 instruction words of a subset, instruction k at address   *)
(* c + 4k; any other pc is a fault.  The subset is what tools/cc.py emits:   *)
(* movz/movk, add/sub (also setting the flags, as in cmp) with a 12-bit      *)
(* immediate or a register, adc/adcs, and/orr/eor/ands (tst) with a bitmask  *)
(* immediate or a register (mov), lslv/lsrv, mul, umulh, udiv, ubfm (lsl/lsr *)
(* immediate), adr, b, b.eq/ne/hs/lo, br, ldr/str with an unsigned offset,   *)
(* ldur/stur and ldr/str [xn, xm, lsl #3], all 64-bit; register 31 is the    *)
(* zero register, and the encodings where it would be the stack pointer are  *)
(* not in the subset.  The state (ARM_STATE pc reg z c mem) has the pc, the  *)
(* registers X0-X30 (reg i), the flags Z and C (N and V are never read) and  *)
(* the data memory (mem a is the 64-bit word at the aligned address a).     *)
(* Loads and stores must be aligned and inside the data region               *)
(* [b, b + 8 * size).  ARM_DECODE gives the instruction of a word of the     *)
(* subset (with the fields of the L3 arm8 model), ARM_RUN executes it,       *)
(* ARM_STEP is the step relation, ARM_STEPS its reflexive transitive closure *)
(* (only its two introduction rules are specified).  A state is halted when  *)
(* the pc is just after the code.                                            *)
(*                                                                           *)
(* The rule:                                                                 *)
(*                                                                           *)
(*   A |- !c b. ARM_PLACE code size c b ==>                                  *)
(*              !s s'. ARM_INITIAL code c regs data b size s /\              *)
(*                     ARM_STEPS code c b size s s'                          *)
(*                     ==> ARM_HALTED code c s' \/                           *)
(*                         ?s''. ARM_STEP code c b size s' s''               *)
(*   ---------------------------------------------- ARM_COMPUTE outs lo len  *)
(*   A, ARM_COMPUTATION |- ?s s'.                                            *)
(*     ARM_INITIAL code c0 regs' data b0 size s /\                           *)
(*     ARM_STEPS code c0 b0 size s s' /\ ARM_HALTED code c0 s' /\            *)
(*     ARM_REGS s' [i1,v1; ...] /\ ARM_WORDS s' lo' [w1; ...]                *)
(*                                                                           *)
(* The safety theorem is relocatable: it holds for every placement of the    *)
(* code at c and the data at b allowed by ARM_PLACE (aligned, inside         *)
(* [65536, 2^40], not overlapping); the rule chooses c0 and b0 itself.       *)
(* regs is a list of (register, value) pairs and lo an address, both may     *)
(* be given in terms of c and b (numerals, + and *, for instance x9 = b),    *)
(* regs' and lo' are their instances; data are the initial words at b (the   *)
(* rest of the data region is 0), outs the registers to report and len the   *)
(* number of words at lo.  ARM_COMPUTE_PREFIXED outs lo is the same rule     *)
(* for output of a length not known in advance: the word at lo (in the       *)
(* halted state) is a count n, and the result has the n + 1 words            *)
(* [n; w1; ...; wn] at lo (the rule fails if they are not inside the data    *)
(* region).  ARM_COMPUTATION is defined as F, so the rule is trivially sound *)
(* in HOL Light (no kernel change); activation is about meaning: from the    *)
(* specified theorems (and the logic) the result can in principle be proved. *)
(*                                                                           *)
(* The implementation (prototype): the data are put at b0 = 4 MB, the code   *)
(* words at c0 above them, a prologue at c0 - 4096 sets the registers and    *)
(* jumps to c0, and an epilogue at c0 + 4 * LENGTH code writes the           *)
(* registers and the requested memory to stdout; this runs natively in a     *)
(* separate process.  No run-time checks: the safety theorem says that       *)
(* every reachable state is halted or can step, so only instructions of the  *)
(* subset are executed, with aligned accesses inside the data region.  The   *)
(* rule rejects (fails on) words >= 2^64 (code words >= 2^32), registers     *)
(* > 30, contradicting initial registers, more data than memory, memory      *)
(* beyond 2^40, and a requested part of memory that is not aligned or not    *)
(* inside the data region.                                                   *)
(* ========================================================================= *)

#load "unix.cma";;

module type Arm_rule = sig
  val arm_types : (string * int) list
  val arm_constants : (string * string) list
  val arm_spec_logic : string list
  val arm_spec_num : string list
  val arm_spec_defs : string list
  val arm_spec_steps : string list
  val arm_spec : unit -> term list
  val ARM_COMPUTATION : thm
  val arm_activate : thm list -> unit
  val arm_active : unit -> bool
  val ARM_COMPUTE : thm -> term -> term -> term -> thm
  val ARM_COMPUTE_PREFIXED : thm -> term -> term -> thm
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
   "ainstr",0; "astate",0]

let arm_constants =
  ["=","A->A->bool"; "T","bool"; "F","bool"; "~","bool->bool";
   "/\\","bool->bool->bool"; "\\/","bool->bool->bool";
   "==>","bool->bool->bool"; "!","(A->bool)->bool"; "?","(A->bool)->bool";
   "COND","bool->A->A->A"; "LET","(A->B)->A->B"; "LET_END","A->A";
   "NUMERAL","num->num"; "BIT0","num->num"; "BIT1","num->num";
   "_0","num"; "SUC","num->num"; "+","num->num->num";
   "-","num->num->num"; "*","num->num->num"; "<","num->num->bool";
   "<=","num->num->bool"; "DIV","num->num->num"; "MOD","num->num->num";
   "EXP","num->num->num"; "ODD","num->bool";
   ",","A->B->A#B"; "FST","A#B->A"; "SND","A#B->B";
   "SOME","A->A option"; "NONE","A option";
   "CONS","A->A list->A list"; "NIL","A list";
   "LENGTH","A list->num"; "EL","num->A list->A";
   "MoveWide","num->num->num->num->ainstr";
   "AddSubImm","bool->bool->num->num->num->ainstr";
   "AddSubReg","bool->bool->num->num->num->ainstr";
   "AddCarry","bool->num->num->num->ainstr";
   "LogicReg","num->num->num->num->ainstr";
   "LogicImm","num->num->num->num->ainstr";
   "ShiftReg","num->num->num->num->ainstr";
   "Multiply","num->num->num->ainstr";
   "MultiplyHigh","num->num->num->ainstr";
   "Division","num->num->num->ainstr";
   "Bitfield","num->num->num->num->num->ainstr";
   "Address","num->num->ainstr";
   "BranchCond","num->num->ainstr"; "BranchImm","num->ainstr";
   "BranchReg","num->ainstr";
   "LoadStore","bool->num->num->num->ainstr";
   "LoadStoreReg","bool->num->num->num->ainstr";
   "ARM_STATE","num->(num->num)->bool->bool->(num->num)->astate";
   "ARM_PC","astate->num"; "ARM_REG","astate->num->num";
   "ARM_Z","astate->bool"; "ARM_C","astate->bool";
   "ARM_MEM","astate->num->num";
   "ARM_ADD","num->num->num"; "ARM_NOT","num->num";
   "ARM_BITS","(bool->bool->bool)->num->num->num->num";
   "ARM_SX","num->num->num"; "ARM_ROR","num->num->num->num";
   "ARM_REP","num->num->num->num";
   "ARM_HSB","num->num";
   "ARM_BITMASKS","num->num->num->bool->(num#num)option";
   "ARM_FIELD","num->num->num->num"; "ARM_BIT","num->num->bool";
   "ARM_X","astate->num->num";
   "ARM_WRITE_X","num->num->astate->astate";
   "ARM_FLAGS","bool#bool->astate->astate";
   "ARM_GOTO","num->astate->astate";
   "ARM_STORE","num->num->astate->astate";
   "ARM_AWC","num->num->bool->num#bool#bool";
   "ARM_LOGIC","num->num->num->num"; "ARM_COND","num->astate->bool";
   "ARM_LOGIMM","num->num->num->(num#num)option->ainstr option";
   "ARM_BFM","num->num->num->(num#num)option->ainstr option";
   "ARM_DECODE","num->ainstr option"; "ARM_NEXTPC","astate->astate";
   "ARM_RUN","ainstr->num->num->astate->astate option";
   "ARM_FETCH","num list->num->num->num option";
   "ARM_EXEC1","num->num->ainstr option->astate->astate option";
   "ARM_EXEC","num->num->num option->astate->astate option";
   "ARM_STEP","num list->num->num->num->astate->astate->bool";
   "ARM_STEPS","num list->num->num->num->astate->astate->bool";
   "ARM_REGS","astate->(num#num)list->bool";
   "ARM_WORDS","astate->num->num list->bool";
   "ARM_INITIAL",
   "num list->num->(num#num)list->num list->num->num->astate->bool";
   "ARM_HALTED","num list->num->astate->bool";
   "ARM_PLACE","num list->num->num->num->bool"]

(* ------------------------------------------------------------------------- *)
(* The theorems: the definitions of the logical constants (as in bool.ml),   *)
(* the clauses of the conditional and of let, pairs, standard facts about    *)
(* numbers and lists (phrased with _0), the equations of the machine         *)
(* constants, and the introduction rules of ARM_STEPS.                       *)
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
  "!a:A b. (if F then a else b) = b";
  "!f:A->B x. LET f x = f x";
  "!t:A. LET_END t = t";
  "!x:A y:B. FST (x,y) = x";
  "!x:A y:B. SND (x,y) = y"]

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
  "!n. _0 <= n <=> T";
  "!m. SUC m <= _0 <=> F";
  "!m n. SUC m <= SUC n <=> m <= n";
  "!n. _0 = SUC n <=> F";
  "!m. SUC m = _0 <=> F";
  "!m n. SUC m = SUC n <=> m = n";
  "!m. m EXP _0 = SUC _0";
  "!m n. m EXP SUC n = m * m EXP n";
  "!m n. ~(n = _0) ==> m DIV n = (if m < n then _0 else SUC ((m - n) DIV n))";
  "!m n. ~(n = _0) ==> m MOD n = (if m < n then m else (m - n) MOD n)";
  "ODD _0 <=> F";
  "!n. ODD (SUC n) <=> ~ODD n";
  "LENGTH ([]:A list) = _0";
  "!h:A t. LENGTH (CONS h t) = SUC (LENGTH t)";
  "!h:A t. EL _0 (CONS h t) = h";
  "!n h:A t. EL (SUC n) (CONS h t) = EL n t"]

let arm_spec_defs =
 [{|!pc r z c m. ARM_PC (ARM_STATE pc r z c m) = pc|};
  {|!pc r z c m. ARM_REG (ARM_STATE pc r z c m) = r|};
  {|!pc r z c m. ARM_Z (ARM_STATE pc r z c m) = z|};
  {|!pc r z c m. ARM_C (ARM_STATE pc r z c m) = c|};
  {|!pc r z c m. ARM_MEM (ARM_STATE pc r z c m) = m|};
  {|!x y. ARM_ADD x y =
     if x + y < 18446744073709551616 then x + y
     else (x + y) - 18446744073709551616|};
  {|!x. ARM_NOT x = 18446744073709551615 - x|};
  {|(!f x y. ARM_BITS f 0 x y = 0) /\
   (!f k x y. ARM_BITS f (SUC k) x y =
      2 * ARM_BITS f k (x DIV 2) (y DIV 2) +
      (if f (ODD x) (ODD y) then 1 else 0))|};
  {|!l x. ARM_SX l x =
     if x < 2 EXP (l - 1) then x else x + 18446744073709551616 - 2 EXP l|};
  {|!e x r. ARM_ROR e x r = x DIV 2 EXP r + (x MOD 2 EXP r) * 2 EXP (e - r)|};
  {|(!e x. ARM_REP e x 0 = 0) /\
   (!e x k. ARM_REP e x (SUC k) = x + 2 EXP e * ARM_REP e x k)|};
  {|!x. ARM_HSB x =
     if x < 2 then 0 else if x < 4 then 1 else if x < 8 then 2
     else if x < 16 then 3 else if x < 32 then 4 else if x < 64 then 5
     else 6|};
  {|!n imms immr imm. ARM_BITMASKS n imms immr imm =
     if n * 64 + (63 - imms) < 2 then NONE else
     let len = ARM_HSB (n * 64 + (63 - imms)) in
     let s = imms MOD 2 EXP len and r = immr MOD 2 EXP len in
     if imm /\ s = 2 EXP len - 1 then NONE else
     SOME (ARM_REP (2 EXP len)
             (ARM_ROR (2 EXP len) (2 EXP (s + 1) - 1) r)
             (64 DIV 2 EXP len),
           ARM_REP (2 EXP len)
             (2 EXP ((s + 2 EXP len - r) MOD 2 EXP len + 1) - 1)
             (64 DIV 2 EXP len))|};
  {|!w lo len. ARM_FIELD w lo len = (w DIV 2 EXP lo) MOD 2 EXP len|};
  {|!w k. ARM_BIT w k <=> ODD (w DIV 2 EXP k)|};
  {|!s n. ARM_X s n = if n = 31 then 0 else ARM_REG s n|};
  {|!pc r z c m d x. ARM_WRITE_X d x (ARM_STATE pc r z c m) =
     if d = 31 then ARM_STATE pc r z c m
     else ARM_STATE pc (\i. if i = d then x else r i) z c m|};
  {|!pc r z c m z' c'.
     ARM_FLAGS (z',c') (ARM_STATE pc r z c m) = ARM_STATE pc r z' c' m|};
  {|!pc r z c m pc'.
     ARM_GOTO pc' (ARM_STATE pc r z c m) = ARM_STATE pc' r z c m|};
  {|!pc r z c m a x.
     ARM_STORE a x (ARM_STATE pc r z c m) =
     ARM_STATE pc r z c (\i. if i = a then x else m i)|};
  {|!x y c. ARM_AWC x y c =
     let u = x + y + (if c then 1 else 0) in
     let r = u MOD 18446744073709551616 in
     (r,(r = 0),~(r = u))|};
  {|!opc x y. ARM_LOGIC opc x y =
     if opc = 1 then ARM_BITS (\/) 64 x y
     else if opc = 2 then ARM_BITS (\p q. ~(p <=> q)) 64 x y
     else ARM_BITS (/\) 64 x y|};
  {|!cond s. ARM_COND cond s <=>
     let r = (if cond DIV 2 = 0 then ARM_Z s else ARM_C s) in
     if ODD cond then ~r else r|};
  {|(!opc n d. ARM_LOGIMM opc n d (NONE:(num#num)option) = NONE) /\
   (!opc n d x y. ARM_LOGIMM opc n d (SOME (x,y:num)) =
      SOME (LogicImm opc x n d))|};
  {|(!r n d. ARM_BFM r n d (NONE:(num#num)option) = NONE) /\
   (!r n d x y. ARM_BFM r n d (SOME (x,y)) = SOME (Bitfield x y r n d))|};
  {|!w. ARM_DECODE w =
     if ARM_BIT w 31 /\ ARM_BIT w 30 /\ ARM_FIELD w 23 6 = 37
     then SOME (MoveWide (ARM_FIELD w 29 2) (ARM_FIELD w 21 2)
                         (ARM_FIELD w 5 16) (ARM_FIELD w 0 5))
     else if ARM_BIT w 31 /\ ARM_FIELD w 23 6 = 34 /\ ~ARM_BIT w 22 /\
             ~(ARM_FIELD w 5 5 = 31) /\
             (ARM_BIT w 29 \/ ~(ARM_FIELD w 0 5 = 31))
     then SOME (AddSubImm (ARM_BIT w 30) (ARM_BIT w 29) (ARM_FIELD w 10 12)
                  (ARM_FIELD w 5 5) (ARM_FIELD w 0 5))
     else if ARM_BIT w 31 /\ ARM_FIELD w 24 5 = 11 /\
             ARM_FIELD w 21 3 = 0 /\ ARM_FIELD w 10 6 = 0
     then SOME (AddSubReg (ARM_BIT w 30) (ARM_BIT w 29) (ARM_FIELD w 16 5)
                  (ARM_FIELD w 5 5) (ARM_FIELD w 0 5))
     else if ARM_BIT w 31 /\ ~ARM_BIT w 30 /\ ARM_FIELD w 21 8 = 208 /\
             ARM_FIELD w 10 6 = 0
     then SOME (AddCarry (ARM_BIT w 29) (ARM_FIELD w 16 5) (ARM_FIELD w 5 5)
                  (ARM_FIELD w 0 5))
     else if ARM_BIT w 31 /\ ARM_FIELD w 24 5 = 10 /\
             ARM_FIELD w 21 3 = 0 /\ ARM_FIELD w 10 6 = 0
     then SOME (LogicReg (ARM_FIELD w 29 2) (ARM_FIELD w 16 5)
                  (ARM_FIELD w 5 5) (ARM_FIELD w 0 5))
     else if ARM_BIT w 31 /\ ARM_FIELD w 23 6 = 36 /\
             (ARM_FIELD w 29 2 = 3 \/ ~(ARM_FIELD w 0 5 = 31))
     then ARM_LOGIMM (ARM_FIELD w 29 2) (ARM_FIELD w 5 5) (ARM_FIELD w 0 5)
            (ARM_BITMASKS (ARM_FIELD w 22 1) (ARM_FIELD w 10 6)
                          (ARM_FIELD w 16 6) T)
     else if ARM_FIELD w 21 11 = 1238 /\ ARM_FIELD w 11 5 = 4
     then SOME (ShiftReg (ARM_FIELD w 10 1) (ARM_FIELD w 16 5)
                  (ARM_FIELD w 5 5) (ARM_FIELD w 0 5))
     else if ARM_FIELD w 21 11 = 1240 /\ ARM_FIELD w 10 6 = 31
     then SOME (Multiply (ARM_FIELD w 16 5) (ARM_FIELD w 5 5)
                  (ARM_FIELD w 0 5))
     else if ARM_FIELD w 21 11 = 1246 /\ ARM_FIELD w 10 6 = 31
     then SOME (MultiplyHigh (ARM_FIELD w 16 5) (ARM_FIELD w 5 5)
                  (ARM_FIELD w 0 5))
     else if ARM_FIELD w 21 11 = 1238 /\ ARM_FIELD w 10 6 = 2
     then SOME (Division (ARM_FIELD w 16 5) (ARM_FIELD w 5 5)
                  (ARM_FIELD w 0 5))
     else if ARM_BIT w 31 /\ ARM_FIELD w 29 2 = 2 /\
             ARM_FIELD w 23 6 = 38 /\ ARM_BIT w 22
     then ARM_BFM (ARM_FIELD w 16 6) (ARM_FIELD w 5 5) (ARM_FIELD w 0 5)
            (ARM_BITMASKS 1 (ARM_FIELD w 10 6) (ARM_FIELD w 16 6) F)
     else if ~ARM_BIT w 31 /\ ARM_FIELD w 24 5 = 16
     then SOME (Address (ARM_SX 21 (ARM_FIELD w 5 19 * 4 + ARM_FIELD w 29 2))
                  (ARM_FIELD w 0 5))
     else if ARM_FIELD w 24 8 = 84 /\ ~ARM_BIT w 4 /\ ARM_FIELD w 0 4 < 4
     then SOME (BranchCond (ARM_SX 21 (ARM_FIELD w 5 19 * 4))
                  (ARM_FIELD w 0 4))
     else if ARM_FIELD w 26 6 = 5
     then SOME (BranchImm (ARM_SX 28 (ARM_FIELD w 0 26 * 4)))
     else if ARM_FIELD w 21 11 = 1712 /\ ARM_FIELD w 16 5 = 31 /\
             ARM_FIELD w 10 6 = 0 /\ ARM_FIELD w 0 5 = 0
     then SOME (BranchReg (ARM_FIELD w 5 5))
     else if ARM_FIELD w 24 8 = 249 /\ ARM_FIELD w 22 2 < 2 /\
             ~(ARM_FIELD w 5 5 = 31)
     then SOME (LoadStore (ARM_BIT w 22) (ARM_FIELD w 10 12 * 8)
                  (ARM_FIELD w 5 5) (ARM_FIELD w 0 5))
     else if ARM_FIELD w 24 8 = 248 /\ ARM_FIELD w 22 2 < 2 /\
             ~ARM_BIT w 21 /\ ARM_FIELD w 10 2 = 0 /\
             ~(ARM_FIELD w 5 5 = 31)
     then SOME (LoadStore (ARM_BIT w 22) (ARM_SX 9 (ARM_FIELD w 12 9))
                  (ARM_FIELD w 5 5) (ARM_FIELD w 0 5))
     else if ARM_FIELD w 24 8 = 248 /\ ARM_FIELD w 22 2 < 2 /\
             ARM_BIT w 21 /\ ARM_FIELD w 10 6 = 30 /\
             ~(ARM_FIELD w 5 5 = 31)
     then SOME (LoadStoreReg (ARM_BIT w 22) (ARM_FIELD w 16 5)
                  (ARM_FIELD w 5 5) (ARM_FIELD w 0 5))
     else NONE|};
  {|!s. ARM_NEXTPC s = ARM_GOTO (ARM_ADD (ARM_PC s) 4) s|};
  {|(!opc hw imm d b size s. ARM_RUN (MoveWide opc hw imm d) b size s =
      SOME (ARM_NEXTPC (ARM_WRITE_X d
        (if opc = 2 then imm * 2 EXP (16 * hw)
         else ARM_X s d -
              ((ARM_X s d DIV 2 EXP (16 * hw)) MOD 65536) * 2 EXP (16 * hw) +
              imm * 2 EXP (16 * hw)) s))) /\
   (!sub sf imm n d b size s. ARM_RUN (AddSubImm sub sf imm n d) b size s =
      let r = ARM_AWC (ARM_X s n) (if sub then ARM_NOT imm else imm) sub in
      SOME (ARM_NEXTPC (ARM_WRITE_X d (FST r)
                          (if sf then ARM_FLAGS (SND r) s else s)))) /\
   (!sub sf m n d b size s. ARM_RUN (AddSubReg sub sf m n d) b size s =
      let x = ARM_X s m in
      let r = ARM_AWC (ARM_X s n) (if sub then ARM_NOT x else x) sub in
      SOME (ARM_NEXTPC (ARM_WRITE_X d (FST r)
                          (if sf then ARM_FLAGS (SND r) s else s)))) /\
   (!sf m n d b size s. ARM_RUN (AddCarry sf m n d) b size s =
      let r = ARM_AWC (ARM_X s n) (ARM_X s m) (ARM_C s) in
      SOME (ARM_NEXTPC (ARM_WRITE_X d (FST r)
                          (if sf then ARM_FLAGS (SND r) s else s)))) /\
   (!opc m n d b size s. ARM_RUN (LogicReg opc m n d) b size s =
      let r = ARM_LOGIC opc (ARM_X s n) (ARM_X s m) in
      SOME (ARM_NEXTPC (ARM_WRITE_X d r
                          (if opc = 3 then ARM_FLAGS ((r = 0),F) s
                           else s)))) /\
   (!opc imm n d b size s. ARM_RUN (LogicImm opc imm n d) b size s =
      let r = ARM_LOGIC opc (ARM_X s n) imm in
      SOME (ARM_NEXTPC (ARM_WRITE_X d r
                          (if opc = 3 then ARM_FLAGS ((r = 0),F) s
                           else s)))) /\
   (!t m n d b size s. ARM_RUN (ShiftReg t m n d) b size s =
      let k = ARM_X s m MOD 64 in
      SOME (ARM_NEXTPC (ARM_WRITE_X d
        (if t = 0 then (ARM_X s n * 2 EXP k) MOD 18446744073709551616
         else ARM_X s n DIV 2 EXP k) s))) /\
   (!m n d b size s. ARM_RUN (Multiply m n d) b size s =
      SOME (ARM_NEXTPC (ARM_WRITE_X d
        ((ARM_X s n * ARM_X s m) MOD 18446744073709551616) s))) /\
   (!m n d b size s. ARM_RUN (MultiplyHigh m n d) b size s =
      SOME (ARM_NEXTPC (ARM_WRITE_X d
        ((ARM_X s n * ARM_X s m) DIV 18446744073709551616) s))) /\
   (!m n d b size s. ARM_RUN (Division m n d) b size s =
      SOME (ARM_NEXTPC (ARM_WRITE_X d
        (if ARM_X s m = 0 then 0 else ARM_X s n DIV ARM_X s m) s))) /\
   (!wm tm r n d b size s. ARM_RUN (Bitfield wm tm r n d) b size s =
      SOME (ARM_NEXTPC (ARM_WRITE_X d
        (ARM_LOGIC 0 (ARM_LOGIC 0 (ARM_ROR 64 (ARM_X s n) r) wm) tm) s))) /\
   (!imm d b size s. ARM_RUN (Address imm d) b size s =
      SOME (ARM_NEXTPC (ARM_WRITE_X d (ARM_ADD (ARM_PC s) imm) s))) /\
   (!off cond b size s. ARM_RUN (BranchCond off cond) b size s =
      SOME (if ARM_COND cond s then ARM_GOTO (ARM_ADD (ARM_PC s) off) s
            else ARM_NEXTPC s)) /\
   (!off b size s. ARM_RUN (BranchImm off) b size s =
      SOME (ARM_GOTO (ARM_ADD (ARM_PC s) off) s)) /\
   (!n b size s. ARM_RUN (BranchReg n) b size s =
      SOME (ARM_GOTO (ARM_X s n) s)) /\
   (!load off n t b size s. ARM_RUN (LoadStore load off n t) b size s =
      let a = ARM_ADD (ARM_X s n) off in
      if a MOD 8 = 0 /\ b <= a /\ a + 8 <= b + 8 * size
      then SOME (ARM_NEXTPC (if load then ARM_WRITE_X t (ARM_MEM s a) s
                             else ARM_STORE a (ARM_X s t) s))
      else NONE) /\
   (!load m n t b size s. ARM_RUN (LoadStoreReg load m n t) b size s =
      let a = ARM_ADD (ARM_X s n)
                ((ARM_X s m * 8) MOD 18446744073709551616) in
      if a MOD 8 = 0 /\ b <= a /\ a + 8 <= b + 8 * size
      then SOME (ARM_NEXTPC (if load then ARM_WRITE_X t (ARM_MEM s a) s
                             else ARM_STORE a (ARM_X s t) s))
      else NONE)|};
  {|!code:num list c pc. ARM_FETCH code c pc =
     if c <= pc /\ pc < c + 4 * LENGTH code /\ (pc - c) MOD 4 = 0
     then SOME (EL ((pc - c) DIV 4) code) else NONE|};
  {|(!b size s. ARM_EXEC1 b size NONE s = NONE) /\
   (!b size i s. ARM_EXEC1 b size (SOME i) s = ARM_RUN i b size s)|};
  {|(!b size s. ARM_EXEC b size NONE s = NONE) /\
   (!b size w s. ARM_EXEC b size (SOME w) s =
      ARM_EXEC1 b size (ARM_DECODE w) s)|};
  {|!code c b size s s'. ARM_STEP code c b size s s' <=>
     ARM_EXEC b size (ARM_FETCH code c (ARM_PC s)) s = SOME s'|};
  {|(!s. ARM_REGS s [] <=> T) /\
   (!s i v l. ARM_REGS s (CONS (i,v) l) <=>
      ARM_REG s i = v /\ ARM_REGS s l)|};
  {|(!s a. ARM_WORDS s a [] <=> T) /\
   (!s a w l. ARM_WORDS s a (CONS w l) <=>
      ARM_MEM s a = w /\ ARM_WORDS s (a + 8) l)|};
  {|!code:num list c regs data b size s.
     ARM_INITIAL code c regs data b size s <=>
     ARM_PC s = c /\ ARM_REGS s regs /\ ARM_WORDS s b data /\
     (!a. b + 8 * LENGTH data <= a /\ a < b + 8 * size ==> ARM_MEM s a = 0)|};
  {|!code:num list c s.
     ARM_HALTED code c s <=> ARM_PC s = c + 4 * LENGTH code|};
  {|!code:num list size c b. ARM_PLACE code size c b <=>
     c MOD 4 = 0 /\ b MOD 8 = 0 /\ 65536 <= c /\ 65536 <= b /\
     c + 4 * LENGTH code <= 1099511627776 /\
     b + 8 * size <= 1099511627776 /\
     (b + 8 * size <= c \/ c + 4 * LENGTH code <= b)|}]

let arm_spec_steps =
 ["!code c b size s. ARM_STEPS code c b size s s";
  "!code c b size s s' s''.\n     ARM_STEP code c b size s s' /\\ " ^
  "ARM_STEPS code c b size s' s''\n     ==> ARM_STEPS code c b size s s''"]

let arm_spec () =
  map parse_term (arm_spec_logic @ arm_spec_num) @
  flat (map (conjuncts o parse_term) arm_spec_defs) @
  map parse_term arm_spec_steps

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
     ("?s s'. ARM_INITIAL code c regs data b size s /\\ " ^
      "ARM_STEPS code c b size s s' /\\ ARM_HALTED code c s' /\\ " ^
      "ARM_REGS s' outs /\\ ARM_WORDS s' lo ws");
    active := true
  end
  else failwith "arm_activate: not the specified theorems"

(* ------------------------------------------------------------------------- *)
(* Reading the terms (numerals, words as Int64, lists without recursion),    *)
(* building numerals and lists of numerals and of pairs.                     *)
(* ------------------------------------------------------------------------- *)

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

let arm_mk_list ty tms =
  let list_ty = mk_type("list",[ty]) in
  let cons = mk_const("CONS",
    type_match (get_const_type "CONS") (mk_fun_ty ty
      (mk_fun_ty list_ty list_ty)) [])
  and nil = mk_const("NIL",type_match (get_const_type "NIL") list_ty []) in
  List.fold_left (fun t h -> mk_comb(mk_comb(cons,h),t)) nil (List.rev tms)

let arm_mk_pair a b =
  let ty = mk_type("prod",[type_of a; type_of b]) in
  let pair = mk_const(",",type_match (get_const_type ",")
               (mk_fun_ty (type_of a) (mk_fun_ty (type_of b) ty)) []) in
  mk_comb(mk_comb(pair,a),b)

let arm_dest_pair tm =
  match tm with
    Comb(Comb(Const(",",_),a),b) -> a,b
  | _ -> arm_fail "not a pair"

(* ------------------------------------------------------------------------- *)
(* Running natively: assembly with the prologue, the code words and the      *)
(* epilogue, a linker script, as + ld, the binary writes the 31 registers    *)
(* and the requested words to stdout.                                        *)
(* ------------------------------------------------------------------------- *)

(* len: Some n for n words at lo, None for a count at lo followed by that   *)
(* many words (at most maxn; otherwise the binary exits with 4)            *)

let arm_asm regs code data size lo len maxn =
  let b = Buffer.create 65536 in
  let emit s = Buffer.add_string b s; Buffer.add_char b '\n' in
  let const r v =
    let chunk k =
      Int64.logand (Int64.shift_right_logical v (16 * k)) 0xFFFFL in
    emit (Printf.sprintf "  movz x%d, #0x%Lx" r (chunk 0));
    List.iter (fun k -> if chunk k <> 0L then
      emit (Printf.sprintf "  movk x%d, #0x%Lx, lsl #%d" r (chunk k) (16 * k)))
      [1;2;3] in
  emit "  .section .save,\"aw\",%nobits";
  emit "  .balign 16";
  emit "save:";
  emit "  .zero 256";
  emit "  .section .glue,\"ax\"";
  emit "  .global _start";
  emit "_start:";
  for i = 0 to 30 do const i regs.(i) done;
  emit "  b code";
  emit "  .section .code,\"ax\"";
  emit "  .global code";
  emit "code:";
  Array.iter (fun w -> emit (Printf.sprintf "  .word 0x%x" w)) code;
  emit "  .global halt";
  emit "halt:";
  emit "  msr tpidr_el0, x0";
  emit "  adrp x0, save";
  emit "  add x0, x0, :lo12:save";
  for i = 1 to 30 do
    emit (Printf.sprintf "  str x%d, [x0, #%d]" i (8 * i))
  done;
  emit "  mrs x1, tpidr_el0";
  emit "  str x1, [x0]";
  emit "  mov x1, x0";
  emit "  mov x2, #248";
  emit "  bl writeall";
  const 1 lo;
  (match len with
     Some n -> const 2 (Int64.mul 8L n)
   | None ->
       emit "  ldr x2, [x1]";
       const 3 maxn;
       emit "  cmp x2, x3";
       emit "  b.hi toolong";
       emit "  add x2, x2, #1";
       emit "  lsl x2, x2, #3");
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
  emit "toolong:";
  emit "  mov x0, #4";
  emit "  mov x8, #93";
  emit "  svc #0";
  emit "fault:";
  emit "  mov x0, #3";
  emit "  mov x8, #93";
  emit "  svc #0";
  emit "  .data";
  emit "  .global mem";
  emit "mem:";
  Array.iter (fun v -> emit (Printf.sprintf "  .quad 0x%Lx" v)) data;
  emit "  .bss";
  emit "  .global rest";
  emit "rest:";
  let r = Int64.mul 8L (Int64.sub size (Int64.of_int (Array.length data))) in
  if r <> 0L then emit (Printf.sprintf "  .zero %Ld" r);
  Buffer.contents b

let arm_script base c ndata ncode =
  String.concat "\n"
   ["ENTRY(_start)";
    "PHDRS { data PT_LOAD FLAGS(6); save PT_LOAD FLAGS(6);";
    "        text PT_LOAD FLAGS(5); }";
    "SECTIONS"; "{";
    Printf.sprintf "  . = 0x%Lx;" base;
    "  .data : { *(.data) } :data";
    "  .bss : { *(.bss) } :data";
    Printf.sprintf "  . = 0x%Lx;" (Int64.sub c 8192L);
    "  .save (NOLOAD) : { *(.save) } :save";
    Printf.sprintf "  . = 0x%Lx;" (Int64.sub c 4096L);
    "  .glue : { *(.glue) } :text";
    Printf.sprintf "  . = 0x%Lx;" c;
    "  .code : { *(.code) } :text";
    "  /DISCARD/ : { *(.text) *(.note*) }";
    Printf.sprintf "  ASSERT(mem == 0x%Lx, \"data not at b\")" base;
    Printf.sprintf "  ASSERT(rest == mem + %d, \"data not contiguous\")"
      (8 * ndata);
    Printf.sprintf "  ASSERT(code == 0x%Lx, \"code not at c\")" c;
    Printf.sprintf "  ASSERT(halt == code + %d, \"code not contiguous\")"
      (4 * ncode);
    "}"; ""]

let arm_write file s =
  let c = open_out_bin file in output_string c s; close_out c

(* wall-clock times of the last run: writing the files, assembling and       *)
(* linking, running                                                          *)

let times = ref (0.0,0.0,0.0)

let arm_run regs code data base size c lo len maxn =
  let t0 = Unix.gettimeofday () in
  let p = Filename.temp_file "arm" "" in
  let q = Filename.quote in
  let files = [p; p ^ ".s"; p ^ ".ld"; p ^ ".o"; p ^ ".x"; p ^ ".out"] in
  let clean () = List.iter (fun f -> try Sys.remove f with Sys_error _ -> ())
                   files in
  try
    arm_write (p ^ ".s") (arm_asm regs code data size lo len maxn);
    arm_write (p ^ ".ld")
      (arm_script base c (Array.length data) (Array.length code));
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
    let ch = open_in_bin (p ^ ".out") in
    let s = really_input_string ch (in_channel_length ch) in
    close_in ch;
    let k = match len with
        Some n -> Int64.to_int n
      | None ->
          if String.length s < 8 * 32 then arm_fail "wrong output size";
          let n = String.get_int64_le s (8 * 31) in
          if n < 0L || n > maxn then arm_fail "wrong output size";
          Int64.to_int n + 1 in
    let n = 31 + k in
    if String.length s <> 8 * n then arm_fail "wrong output size";
    let words = Array.init n (fun i ->
      arm_of_int64 (String.get_int64_le s (8 * i))) in
    clean ();
    Array.sub words 0 31,
    Array.to_list (Array.sub words 31 k)
  with e -> clean (); raise e

(* ------------------------------------------------------------------------- *)
(* The rule.                                                                 *)
(* ------------------------------------------------------------------------- *)

(* value of a closed term built from numerals with + and * *)

let rec arm_value tm =
  match tm with
    Comb(Comb(Const("+",_),x),y) -> arm_value x +/ arm_value y
  | Comb(Comb(Const("*",_),x),y) -> arm_value x */ arm_value y
  | _ -> arm_num tm

let arm_compute th outs_tm lo_tm len_tm =
  if not !active then arm_fail "not activated";
  let fail_if b s = if b then arm_fail s in
  let app name n tm =
    match strip_comb tm with
      Const(c,_),args when c = name && length args = n -> args
    | _ -> arm_fail ("not " ^ name) in
  let dest f s tm = try f tm with Failure _ -> arm_fail s in
  let cv,body = dest dest_forall "not a forall" (concl th) in
  let bv,body = dest dest_forall "not a forall" body in
  let place,body = dest dest_imp "not an implication" body in
  let s,body = dest dest_forall "not a forall" body in
  let s',body = dest dest_forall "not a forall" body in
  let ante,cons = dest dest_imp "not an implication" body in
  let ini,steps = dest dest_conj "not a conjunction" ante in
  let halted,ex = dest dest_disj "not a disjunction" cons in
  let s'',step = dest dest_exists "not an existential" ex in
  let vars = [cv; bv; s; s'; s''] in
  fail_if (length (setify vars) <> 5) "bound variables not distinct";
  let code_tm,regs_tm,data_tm,size_tm =
    match app "ARM_INITIAL" 7 ini with
      [code;c;regs;data;b;size;s0] when c = cv && b = bv && s0 = s ->
        code,regs,data,size
    | _ -> arm_fail "ARM_INITIAL" in
  fail_if (app "ARM_PLACE" 4 place <> [code_tm;size_tm;cv;bv]) "ARM_PLACE";
  fail_if (app "ARM_STEPS" 6 steps <> [code_tm;cv;bv;size_tm;s;s'])
    "ARM_STEPS";
  fail_if (app "ARM_HALTED" 3 halted <> [code_tm;cv;s']) "ARM_HALTED";
  fail_if (app "ARM_STEP" 6 step <> [code_tm;cv;bv;size_tm;s';s''])
    "ARM_STEP";
  fail_if (not (subset (frees regs_tm) [cv; bv]) ||
           not (subset (frees lo_tm) [cv; bv]))
    "registers or requested part not in terms of c and b";
  let num_lt bound n = if n </ bound then n else arm_fail "number too large" in
  let w32 = power_num (num 2) (num 32) and w64 = power_num (num 2) (num 64) in
  let code = Array.map (fun t -> Num.int_of_num (num_lt w32 (arm_num t)))
               (Array.of_list (arm_list code_tm)) in
  let data = Array.map arm_word (Array.of_list (arm_list data_tm)) in
  let size = arm_num size_tm in
  let len = match len_tm with Some t -> arm_num t | None -> num 1 in
  let outs = map (fun t -> Num.int_of_num (num_lt (num 31) (arm_num t)))
               (arm_list outs_tm) in
  (* the placement: data at 4 MB, the code above it (with room for the       *)
  (* save area and the prologue just below the code)                         *)
  let b = power_num (num 2) (num 22) in
  let top = b +/ num 8 */ size in
  let c = quo_num (top +/ num 8192 +/ num 65535) (num 65536) */ num 65536 in
  let limit = power_num (num 2) (num 40) in
  let ncode = num (4 * Array.length code) in
  fail_if (num (Array.length data) >/ size) "data too large";
  fail_if (c +/ ncode +/ num 65536 >/ limit) "memory too large";
  (* ARM_PLACE code size c b holds for this choice *)
  fail_if (not (mod_num c (num 4) =/ num 0 && mod_num b (num 8) =/ num 0 &&
                num 65536 <=/ c && num 65536 <=/ b && c +/ ncode <=/ limit &&
                top <=/ limit && (top <=/ c || c +/ ncode <=/ b)))
    "placement";
  let c_tm = arm_mk_num c and b_tm = arm_mk_num b in
  let inst = vsubst [c_tm,cv; b_tm,bv] in
  let regs_tm = inst regs_tm and lo_tm = inst lo_tm in
  let regs = Array.make 31 0L and set = Array.make 31 false in
  List.iter (fun t ->
    let i,v = arm_dest_pair t in
    let i = Num.int_of_num (num_lt (num 31) (arm_num i))
    and v = arm_int64 (num_lt w64 (arm_value v)) in
    fail_if (set.(i) && regs.(i) <> v) "contradicting registers";
    regs.(i) <- v; set.(i) <- true) (arm_list regs_tm);
  let lo = arm_value lo_tm in
  fail_if (lo </ b || lo +/ num 8 */ len >/ top ||
           not (mod_num lo (num 8) =/ num 0)) "requested part";
  let maxn = quo_num (top -/ lo) (num 8) -/ num 1 in
  let rs,ws = arm_run regs code data (arm_int64 b) (arm_int64 size)
                (arm_int64 c) (arm_int64 lo)
                (match len_tm with Some _ -> Some (arm_int64 len)
                                 | None -> None)
                (arm_int64 maxn) in
  let num_ty = mk_type("num",[]) in
  let outs_list = arm_mk_list (mk_type("prod",[num_ty;num_ty]))
    (map (fun i -> arm_mk_pair (arm_mk_num (num i)) (arm_mk_num rs.(i)))
       outs) in
  let ws_list = arm_mk_list num_ty (map arm_mk_num ws) in
  let var n ty = mk_var(n,ty) in
  let pairs = mk_type("list",[mk_type("prod",[num_ty;num_ty])])
  and nums = mk_type("list",[num_ty]) in
  let tm = vsubst
    [code_tm,var "code" nums; c_tm,var "c" num_ty;
     regs_tm,var "regs" pairs; data_tm,var "data" nums;
     b_tm,var "b" num_ty; size_tm,var "size" num_ty;
     outs_list,var "outs" pairs; lo_tm,var "lo" num_ty;
     ws_list,var "ws" nums] !template in
  EQ_MP (arm_contr (mk_eq(concl th,tm))) th

let ARM_COMPUTE th outs_tm lo_tm len_tm =
  arm_compute th outs_tm lo_tm (Some len_tm)

let ARM_COMPUTE_PREFIXED th outs_tm lo_tm =
  arm_compute th outs_tm lo_tm None

let arm_times () = !times

end;;

include Arm_rule;;
