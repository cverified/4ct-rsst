(* ========================================================================= *)
(* Decompilation of ARM code into logic: from the machine code of a function *)
(* to HOL functions that say what it computes, with a proof (the approach of *)
(* Myreen's decompiler in HOL4).  Nothing here is trusted.                   *)
(*                                                                           *)
(* The memory is an array A of words, registers are num variables x0, x1,    *)
(* ..., and the results are options: NONE is where the code would fault (a   *)
(* load or store outside the memory) or not terminate.  A loop at            *)
(* instruction k of function f becomes                                       *)
(*                                                                           *)
(*   f_k_body p (v) = ... SOME (INL (new v)) ... SOME (INR (exit)) ...       *)
(*   f_k p = RERUN (f_k_body p)                                              *)
(*                                                                           *)
(* with p the registers (and memory) it only reads and v those it changes,   *)
(* and code after a join of paths that is not small becomes f_k as well.     *)
(* Only live registers occur, and registers that hold constants (also       *)
(* relative to the base b of the memory in x9) are filled in.               *)
(*                                                                           *)
(* decompile gives for a function f with arguments x.. and result x0         *)
(*                                                                           *)
(*   ARM_PLACE code size c b, code = the program                             *)
(*   |- ARM_SIM code c b size regs (\(A,x0). (kr,[0,x0],A))                  *)
(*              (f A x..) (k0,[...; 9,b],A) z cf                             *)
(*                                                                           *)
(* that is, if f A x.. = SOME (A',x0') then the code runs from its entry to  *)
(* the instruction kr that x30 points to (or to the end of the code), with   *)
(* memory A' and x0' in x0, and it changes no registers except regs.         *)
(* Functions with a frame on the stack (at x10) and calls of functions that  *)
(* were decompiled before are supported; adds/adcs, umulh, recursion are not.*)
(*                                                                           *)
(* With dc_pointers registers can hold byte addresses in the memory that     *)
(* change in a loop (code written by hand).  The variable for such a         *)
(* register is the index of the word that it points to, and a comparison of  *)
(* two pointers is one of their indices, after a test that both are at most  *)
(* size (NONE otherwise, like for a load outside the memory).                *)
(* ========================================================================= *)

needs "decomp_thms.ml";;

let dc_trace = ref false;;  (* print the instructions *)
let dc_size = ref 12;;    (* joins with at most this many instructions to go
                             are copied instead of made into a function *)
let dc_pointers = ref false;;   (* byte pointers in registers, see below *)

(* ------------------------------------------------------------------------- *)
(* Decoded instructions: the constructor and its arguments.                  *)
(* ------------------------------------------------------------------------- *)

let dc_int t = dest_small_numeral t;;
let dc_two64 = Num.power_num (Num.num_of_int 2) (Num.num_of_int 64);;
let dc_mod x = Num.mod_num x dc_two64;;

(* functions that can be called: the entry, the theorem of decompile, the    *)
(* argument registers and the registers that change                          *)

let dc_callees = ref ([]:(int * (thm * int list * int list)) list);;

let dc_uses (c,a) = filter ((<>) 31) (match c,a with
    "MoveWide",[opc;_;_;d] -> if dc_int opc = 3 then [dc_int d] else []
  | "AddSubImm",[_;_;_;n;_] -> [dc_int n]
  | "AddSubReg",[_;_;m;n;_] -> [dc_int m; dc_int n]
  | "LogicReg",[_;m;n;_] -> [dc_int m; dc_int n]
  | "LogicImm",[_;_;n;_] -> [dc_int n]
  | "ShiftReg",[_;m;n;_] -> [dc_int m; dc_int n]
  | ("Multiply" | "Division"),[m;n;_] -> [dc_int m; dc_int n]
  | "Bitfield",[_;_;_;n;_] -> [dc_int n]
  | "BranchReg",[n] -> [dc_int n]
  | "Call",[k] -> let _,args,fr = assoc (dc_int k) !dc_callees in
      9 :: 30 :: args @ (if mem 10 fr then [10] else [])
  | ("BranchCond" | "BranchImm" | "Never" | "Halt" | "Address"),_ -> []
  | "LoadStore",[ld;_;n;t] ->
      dc_int n :: (if ld = `T` then [] else [dc_int t])
  | "LoadStoreReg",[ld;m;n;t] ->
      dc_int m :: dc_int n :: (if ld = `T` then [] else [dc_int t])
  | _ -> failwith ("decompile: not supported: " ^ c));;

let dc_def (c,a) = match c,a with
    ("BranchCond" | "BranchImm" | "BranchReg" | "Never" | "Halt"),_ -> []
  | "Call",[k] -> let _,_,fr = assoc (dc_int k) !dc_callees in
      filter ((<>) 10) fr
  | ("LoadStore" | "LoadStoreReg"),ld::_ when ld = `F` -> []
  | _ -> filter ((<>) 31) [dc_int (last a)];;

let dc_store (c,a) =
  c = "Call" || mem c ["LoadStore"; "LoadStoreReg"] && hd a = `F`;;

(* a (sign-extended) branch offset in instructions *)

let dc_off t =
  let x = dest_numeral t in
  let half = Num.div_num dc_two64 (Num.num_of_int 2) in
  let y = if Num.lt_num x half then x else Num.sub_num x dc_two64 in
  Num.int_of_num (Num.div_num y (Num.num_of_int 4));;

let dc_succs i (c,a) = match c with
    "BranchReg" | "Halt" -> []
  | "BranchImm" -> [i + dc_off (hd a)]
  | "BranchCond" -> [i + dc_off (hd a); i + 1]
  | _ -> [i + 1];;

(* ------------------------------------------------------------------------- *)
(* The analysis: liveness, constants (a numeral or b plus a numeral), loops. *)
(* ------------------------------------------------------------------------- *)

(* Ptr: b plus an unknown multiple of 8, Off: an unknown multiple of 8       *)

type dc_val = Bot | Cst of Num.num | Base of Num.num | Ptr | Off | Top;;

let dc_mult8 n = Num.eq_num (Num.mod_num n (Num.num_of_int 8)) num_0;;

let dc_isptr = function
    Ptr -> true | Base n -> !dc_pointers && dc_mult8 n | _ -> false
and dc_isoff = function
    Off -> true | Cst n -> !dc_pointers && dc_mult8 n | _ -> false;;

let dc_meet x y =
  if x = Bot then y else if y = Bot || x = y then x else
  if dc_isptr x && dc_isptr y then Ptr else Top;;

(* the frame of a function is at a fixed place: the slots of the frame are   *)
(* numbered from 32 on, after the registers                                  *)

let dc_slots = 40;;

let dc_slot frame (c,a) =
  match c,a with
    "LoadStore",[_;off;n;_] when dc_int n = 10 && frame <> None ->
      let j = dc_int off / 8 in
      if j < dc_slots then Some (32 + j) else None
  | _ -> None;;

let dc_eval frame st (c,a) =
  let get t = let r = dc_int t in if r = 31 then Cst num_0 else st.(r) in
  let add x y = match x,y with
      Cst m,Cst n -> Cst (dc_mod (Num.add_num m n))
    | Base m,Cst n | Cst m,Base n -> Base (dc_mod (Num.add_num m n))
    | Bot,_ | _,Bot -> Bot
    | _ -> if dc_isptr x && dc_isoff y || dc_isoff x && dc_isptr y then Ptr
           else if dc_isoff x && dc_isoff y then Off else Top in
  let pow n = Num.power_num (Num.num_of_int 2) (Num.num_of_int n) in
  let v = match c,a with
      "MoveWide",[opc;hw;imm;d] ->
        let p = pow (16 * dc_int hw) in
        let new_part = Num.mult_num (dest_numeral imm) p in
        if dc_int opc = 2 then Cst new_part else
        (match get d with
           Cst x -> let old = Num.mod_num (Num.quo_num x p) (pow 16) in
             Cst (Num.add_num (Num.sub_num x (Num.mult_num old p)) new_part)
         | _ -> Top)
    | "AddSubImm",[sub;_;imm;n;_] when sub = `F` ->
        add (get n) (Cst (dest_numeral imm))
    | "AddSubImm",[sub;_;imm;n;_] ->
        (match get n with
           Base x when Num.ge_num x (dest_numeral imm) ->
             Base (Num.sub_num x (dest_numeral imm))
         | Bot -> Bot
         | x when dc_isptr x && dc_mult8 (dest_numeral imm) -> Ptr
         | _ -> Top)
    | "Bitfield",[wm;tm;r;_;_] when !dc_pointers && dc_int r <= 61 &&
        Num.eq_num (dest_numeral wm) (Num.sub_num dc_two64
          (pow (64 - dc_int r))) &&
        Num.eq_num (dest_numeral tm) (Num.sub_num dc_two64 num_1) -> Off
    | "AddSubReg",[sub;_;m;n;_] when sub = `F` -> add (get n) (get m)
    | "LogicReg",[opc;m;n;_] when dc_int opc = 1 && dc_int n = 31 -> get m
    | _ -> Top in
  let st' = Array.copy st in
  (match dc_slot frame (c,a) with
     Some j when dc_def (c,a) = [] -> st'.(j) <- get (last a)
   | Some j -> st'.(dc_int (last a)) <- st.(j)
   | None -> do_list (fun d -> st'.(d) <- v) (dc_def (c,a)));
  st';;

type dc_loop =
 {lhead : int; lregion : int list; lstubs : int list;
  lexits : (int * dc_val array) list};;

type dc_code =
 {name : string; k0 : int; ins : (string * term list) array;
  ith : thm array;                       (* ARM_INSTR code k i *)
  lth : thm array;                       (* k < LENGTH code *)
  preds : int list array; live : int list array;
  consts : dc_val array array; loops : (int * dc_loop) list};;

let dc_analyse ins frame results =
  let n = Array.length ins in
  let succs = Array.mapi dc_succs ins in
  Array.iter (do_list (fun j ->
    if j < 0 || j >= n then failwith "decompile: jump out of the function"))
    succs;
  let preds = Array.make n [] in
  Array.iteri (fun i -> do_list (fun j ->
    preds.(j) <- insert i preds.(j))) succs;
  let live = Array.make n [] in
  let changed = ref true in
  while !changed do
    changed := false;
    for i = n - 1 downto 0 do
      let out = if succs.(i) = [] then results
                else unions (map (fun j -> live.(j)) succs.(i)) in
      let l = sort (<) (union (setify (dc_uses ins.(i)))
                         (subtract out (dc_def ins.(i)))) in
      if l <> live.(i) then (live.(i) <- l; changed := true)
    done
  done;
  let nst = 32 + dc_slots in
  let consts = Array.make_matrix n nst Bot in
  for r = 0 to nst - 1 do consts.(0).(r) <- Top done;
  consts.(0).(9) <- Base num_0;
  (match frame with
     Some x -> consts.(0).(10) <- Base x | None -> ());
  changed := true;
  while !changed do
    changed := false;
    for i = 0 to n - 1 do
      if exists ((<>) Bot) (Array.to_list consts.(i)) then
      let st = dc_eval frame consts.(i) ins.(i) in
      do_list (fun j ->
        let m = Array.map2 dc_meet consts.(j) st in
        if m <> consts.(j) then (consts.(j) <- m; changed := true)) succs.(i)
    done
  done;
  (* loops: back edges to a node on the depth-first path *)
  let back = ref [] and seen = Array.make n false in
  let rec dfs path i =
    if mem i path then back := (hd path,i) :: !back
    else if not seen.(i) then
      (seen.(i) <- true; do_list (dfs (i::path)) succs.(i)) in
  dfs [] 0;
  let region h =
    let rec go acc = function
        [] -> acc
      | i::t -> if mem i acc then go acc t else go (i::acc) (preds.(i) @ t) in
    go [h] (map fst (filter (fun (_,h') -> h' = h) !back)) in
  (* a way out that only returns: up to 4 instructions without branches *)
  let rec stub m i =
    if succs.(i) = [] then Some ([],i) else
    if m = 0 || length succs.(i) <> 1 ||
       mem (fst ins.(i)) ["LoadStore"; "LoadStoreReg"; "Call"]
    then None else
    match stub (m - 1) (hd succs.(i)) with
      Some (l,e) -> Some (i::l,e) | None -> None in
  let loop h =
    let reg = region h in
    let outs = subtract (unions (map (fun i -> succs.(i)) reg)) reg in
    let ways = map (fun i -> match stub 4 i with
                               Some (l,e) -> l,e | None -> [],i) outs in
    let stubs = unions (map fst ways) in
    let inside = union reg stubs in
    let exits = setify (map snd ways) in
    let consts_at e = List.fold_left (fun st p ->
        Array.map2 dc_meet st (dc_eval frame consts.(p) ins.(p)))
      (Array.make nst Bot) (intersect preds.(e) inside) in
    {lhead = h; lregion = sort (<) reg; lstubs = sort (<) stubs;
     lexits = map (fun e -> e,consts_at e) exits} in
  let heads = setify (map snd !back) in
  preds,live,consts,map (fun h -> h,loop h) heads;;

(* ------------------------------------------------------------------------- *)
(* Terms and small proofs.                                                   *)
(* ------------------------------------------------------------------------- *)

let dc_n = mk_small_numeral;;
let dc_ltm l =
  mk_list (map (fun (r,v) -> mk_pair(dc_n r,v)) l,`:num#num`);;
let dc_unl t = map (fun p -> let r,v = dest_pair p in dc_int r,v)
  (dest_list t);;

let dc_numth tm = try EQT_ELIM (NUM_REDUCE_CONV tm) with Failure _ ->
  failwith ("decompile: not true: " ^ string_of_term tm);;
let NMP th =              (* discharge an antecedent about numerals *)
  let th = SPEC_ALL th in MP th (dc_numth (lhand (concl th)));;

let dc_neq =
  let tab = Hashtbl.create 200 in
  fun a b -> try Hashtbl.find tab (a,b) with Not_found ->
    let th = dc_numth (mk_neg (mk_eq (dc_n a,dc_n b))) in
    Hashtbl.add tab (a,b) th; th;;

(* MEM x l for a member of a literal list *)

let rec dc_mem x l =
  let h,t = dest_cons l in
  if h = x then ISPECL [x; t] MEM_HEAD
  else MP (ISPECL [x; h; t] MEM_TAIL) (dc_mem x t);;

let dc_look l r =
  if r = 31 then SPEC (dc_ltm l) LOOK_ZERO else
  let v = try assoc r l with Failure _ ->
    failwith ("decompile: unknown value of x" ^ string_of_int r) in
  let lt = dc_ltm l in
  MP (MP (SPECL [dc_n r; v; lt] LOOK_REG) (dc_neq r 31))
     (dc_mem (mk_pair(dc_n r,v)) lt);;

let dc_sub l' l =         (* !p. MEM p l' ==> MEM p l *)
  let nil = ISPEC l SUBL_NIL in
  itlist (fun x th ->
    let t = rand (lhand (snd (dest_forall (concl th)))) in
    MP (MP (ISPECL [l; x; t] SUBL_CONS) (dc_mem x l)) th)
    (dest_list l') nil;;

let dc_frame d fr =
  let p = mk_neg (mk_eq (dc_n d,`31`)) in
  if d = 31 then
    prove(mk_imp(p,list_mk_icomb "MEM" [dc_n d; fr]),REWRITE_TAC[])
  else DISCH p (dc_mem (dc_n d) fr);;

let DROPR_CLAUSES = prove
 (`(!d. DROPR d [] = []) /\
   (!d v t. DROPR d (CONS (d,v) t) = DROPR d t) /\
   (!d e v t. ~(e = d) ==> DROPR d (CONS (e,v) t) = CONS (e,v) (DROPR d t))`,
  SIMP_TAC[DROPR; FILTER; FST]);;

let SETR_REG = prove
 (`(!v l. SETR 31 v l = l) /\
   (!d v l. ~(d = 31) ==> SETR d v l = CONS (d,v) (DROPR d l))`,
  SIMP_TAC[SETR]);;

let dc_setr =
  let [nil;same;diff] = CONJUNCTS DROPR_CLAUSES in
  let [s31;sreg] = CONJUNCTS SETR_REG in
  let rec drop d = function
      [] -> SPEC (dc_n d) nil
    | (e,v)::t ->
        let th = drop d t in
        if e = d then TRANS (SPECL [dc_n d; v; dc_ltm t] same) th
        else let th1 = MP (SPECL [dc_n d; dc_n e; v; dc_ltm t] diff)
                          (dc_neq e d) in
             TRANS th1 (AP_TERM (rator (rand (concl th1))) th) in
  fun d v l ->
    if d = 31 then SPECL [v; dc_ltm l] s31 else
    let th = MP (SPECL [dc_n d; v; dc_ltm l] sreg) (dc_neq d 31) in
    TRANS th (AP_TERM (rator (rand (concl th))) (drop d l));;

(* simplify a new value: constants, and x + m + n *)

let dc_wadd = `WADD` and dc_wsub = `WSUB` and dc_wmul = `WMUL`;;

let WSUB_BASE = prove
 (`!b m n. n <= m /\ m < 18446744073709551616
           ==> WSUB (WADD b m) n = WADD b (m - n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WADD; WSUB] THEN
  SUBGOAL_THEN `n MOD 18446744073709551616 = n` SUBST1_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC MOD_DOWN_CONV THEN
  SUBGOAL_THEN `(b + m) + 18446744073709551616 - n =
                18446744073709551616 * 1 + b + m - n` SUBST1_TAC THENL
   [ASM_ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]]);;

let DC_VAL_CONV =
  let defs = [WADD; WSUB; WMUL; WSHL; WSHR] in
  let bits = [WAND; WOR; WXOR] in
  let ground names tm =
    let f,args = strip_comb tm in
    is_const f && mem (fst (dest_const f)) names &&
    forall is_numeral args in
  let numeral_first tm =
    match strip_comb tm with
      Const("WADD",_),[x;y] -> is_numeral x && not (is_numeral y)
    | _ -> false in
  let twice tm =
    match strip_comb tm with
      Const("WADD",_),[x;y] -> is_numeral y &&
        (match strip_comb x with
           Const("WADD",_),[_;z] -> is_numeral z | _ -> false)
    | _ -> false in
  let step tm =
    if ground ["WADD"; "WSUB"; "WMUL"; "WSHL"; "WSHR"] tm
    then (GEN_REWRITE_CONV I defs THENC NUM_REDUCE_CONV) tm
    else if ground ["WAND"; "WOR"; "WXOR"] tm
    then (GEN_REWRITE_CONV I bits THENC ARM_EVAL_CONV) tm
    else if numeral_first tm then REWR_CONV WADD_SYM tm
    else if is_binop dc_wsub tm && is_numeral (rand tm) then
      let bm,n = dest_binop dc_wsub tm in
      if is_binop dc_wadd bm && lhand bm = `b:num` && is_numeral (rand bm)
      then CONV_RULE (RAND_CONV (RAND_CONV NUM_SUB_CONV))
             (let th = SPECL [`b:num`; rand bm; n] WSUB_BASE in
              MP th (dc_numth (lhand (concl th))))
      else failwith "DC_VAL_CONV"
    else if twice tm
    then (REWR_CONV WADD_NUM THENC RAND_CONV NUM_REDUCE_CONV) tm
    else failwith "DC_VAL_CONV" in
  TRY_CONV NUM_REDUCE_CONV THENC REPEATC step;;

(* ------------------------------------------------------------------------- *)
(* Addresses: linear forms (a constant and coefficients of atoms) modulo     *)
(* 2^64, the index i with address = b + 8 * i, and the proof of that.        *)
(* ------------------------------------------------------------------------- *)

let rec dc_lin t =
  let combine f (c1,l1) (c2,l2) =
    let ats = union (map fst l1) (map fst l2) in
    let get a l = try assoc a l with Failure _ -> num_0 in
    f c1 c2,filter (fun (_,c) -> not (Num.eq_num c num_0))
              (map (fun a -> a,f (get a l1) (get a l2)) ats) in
  if is_numeral t then dest_numeral t,[] else
  match strip_comb t with
    Const("WADD",_),[x;y] -> combine Num.add_num (dc_lin x) (dc_lin y)
  | Const("WSUB",_),[x;y] -> combine Num.sub_num (dc_lin x) (dc_lin y)
  | Const("WMUL",_),[x;y] when is_numeral y ->
      let k = dest_numeral y and c,l = dc_lin x in
      Num.mult_num k c,map (fun (a,c) -> a,Num.mult_num k c) l
  | _ -> num_0,[t,num_1];;

let DC_ADD = INTEGER_RULE `!m x x' y y' z:int. (z == x + y) (mod m) ==>
    (x == x') (mod m) ==> (y == y') (mod m) ==> (z == x' + y') (mod m)`
and DC_SUB = INTEGER_RULE `!m x x' y y' z:int. (z == x - y) (mod m) ==>
    (x == x') (mod m) ==> (y == y') (mod m) ==> (z == x' - y') (mod m)`
and DC_MUL = INTEGER_RULE `!m x x' y y' z:int. (z == x * y) (mod m) ==>
    (x == x') (mod m) ==> (y == y') (mod m) ==> (z == x' * y') (mod m)`
and DC_REFL = INTEGER_RULE `!x n:int. (x == x) (mod n)`
and DC_MULT = INTEGER_RULE `!p q m k:int. p = q + m * k ==> (p == q) (mod m)`;;

let DC_ADDN = prove
 (`!m a b p q. (&a:int == p) (mod m) ==> (&b == q) (mod m)
               ==> (&(a + b) == p + q) (mod m)`,
  REWRITE_TAC[GSYM INT_OF_NUM_ADD] THEN CONV_TAC INTEGER_RULE)
and DC_MULN = prove
 (`!m a b p q. (&a:int == p) (mod m) ==> (&b == q) (mod m)
               ==> (&(a * b) == p * q) (mod m)`,
  REWRITE_TAC[GSYM INT_OF_NUM_MUL] THEN CONV_TAC INTEGER_RULE);;

let rec dc_cong t =       (* |- (&t == p) (mod &2^64), p over the atoms *)
  let [cadd;csub;cmul] = CONJUNCTS W_CONG in
  let two rule clause x y =
    MATCH_MP (MATCH_MP (MATCH_MP rule (SPECL [x; y] clause)) (dc_cong x))
             (dc_cong y) in
  match strip_comb t with
    Const("WADD",_),[x;y] -> two DC_ADD cadd x y
  | Const("WSUB",_),[x;y] -> two DC_SUB csub x y
  | Const("WMUL",_),[x;y] when is_numeral y -> two DC_MUL cmul x y
  | _ -> SPECL [mk_comb(`int_of_num`,t); `&18446744073709551616:int`]
           DC_REFL;;

let dc_index parts =     (* parts: values and the factors they get *)
  let b = `b:num` in
  let c,l = List.fold_left (fun (c,l) (t,k) ->
      let k = Num.num_of_int k in
      let c',l' = dc_lin t in
      Num.add_num c (Num.mult_num k c'),
      itlist (fun (a,x) acc ->
        let x = Num.mult_num k x in
        try let y = assoc a acc in
            (a,Num.add_num x y) :: filter (fun (a',_) -> a' <> a) acc
        with Failure _ -> (a,x)::acc) l' l) (num_0,[]) parts in
  let eight = Num.num_of_int 8 in
  let half = Num.div_num dc_two64 (Num.num_of_int 2) in
  let signed x = let y = dc_mod x in
    if Num.lt_num y half then y else Num.sub_num y dc_two64 in
  let div8 x =
    let y = signed x in
    if Num.eq_num (Num.mod_num y eight) num_0 then Num.div_num y eight
    else failwith "decompile: address not a multiple of 8" in
  let l = map (fun (a,x) -> a,signed x) l in
  if not (try Num.eq_num (assoc b l) num_1 with Failure _ -> false)
  then failwith "decompile: address not relative to x9";
  let l = map (fun (a,x) -> a,div8 x)
            (filter (fun (a,x) -> a <> b && not (Num.eq_num x num_0)) l) in
  let c = dc_mod (div8 c) in
  let times a x = if Num.eq_num x num_1 then a
                  else list_mk_comb(dc_wmul,[a; mk_numeral x]) in
  let pos,neg = partition (fun (_,x) -> Num.gt_num x num_0) l in
  let neg = map (fun (a,x) -> times a (Num.minus_num x)) neg in
  let add x y = list_mk_comb(dc_wadd,[x;y])
  and sub x y = list_mk_comb(dc_wsub,[x;y]) in
  match map (fun (a,x) -> times a x) pos with
    [] -> List.fold_left sub (mk_numeral c) neg
  | h::t -> let s = List.fold_left sub (List.fold_left add h t) neg in
            if Num.eq_num c num_0 then s else add s (mk_numeral c);;

let dc_addr sum i =      (* |- sum MOD 2^64 = (b + 8 * i) MOD 2^64 *)
  let m = `&18446744073709551616:int` in
  let rec cong t =
    match t with
      Comb(Comb(Const("+",_),x),y) ->
        MATCH_MP (MATCH_MP DC_ADDN (cong x)) (cong y)
    | Comb(Comb(Const("*",_),x),y) ->
        MATCH_MP (MATCH_MP DC_MULN (cong x)) (cong y)
    | _ -> dc_cong t in
  let th1 = cong sum and th2 = cong (vsubst [i,`i:num`] `b + 8 * i`) in
  let poly th = rand (rator (concl th)) in
  let p = poly th1 and q = poly th2 in
  let d = rhs (concl (INT_POLY_CONV (mk_binop `(-):int->int->int` p q))) in
  let k = Num.div_num (dest_intconst d) dc_two64 in
  let r = mk_binop `(+):int->int->int` q
            (mk_binop `( * ):int->int->int` m (mk_intconst k)) in
  let eq = TRANS (INT_POLY_CONV p) (SYM (INT_POLY_CONV r)) in
  let th3 = MATCH_MP DC_MULT eq in
  MATCH_MP (MATCH_MP (MATCH_MP CONG_NUM th1) th2) th3;;

(* pointers: the value with index i is WADD b (WMUL i 8)                     *)

let PLACE_BASE = prove
 (`!code size c b. ARM_PLACE code size c b ==> b < 18446744073709551616`,
  REWRITE_TAC[arm_def "ARM_PLACE"] THEN REPEAT STRIP_TAC THEN
  ASM_ARITH_TAC);;

let PTR_NORM = prove
 (`!t b i. t MOD 18446744073709551616 = (b + 8 * i) MOD 18446744073709551616
           ==> t < 18446744073709551616 ==> t = WADD b (WMUL i 8)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[WADD; WMUL] THEN
  CONV_TAC MOD_DOWN_CONV THEN ONCE_REWRITE_TAC[ARITH_RULE `i * 8 = 8 * i`] THEN
  ASM_MESON_TAC[MOD_LT]);;

let PTR_CMP = prove
 (`!code size c b. ARM_PLACE code size c b
     ==> !x y i j. x = WADD b (WMUL i 8) /\ y = WADD b (WMUL j 8)
         ==> i <= size /\ j <= size
             ==> (x = y <=> i = j) /\ (y <= x <=> j <= i)`,
  REWRITE_TAC[arm_def "ARM_PLACE"] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `x = b + 8 * i /\ y = b + 8 * j`
   (fun th -> REWRITE_TAC[th] THEN ARITH_TAC) THEN
  ASM_REWRITE_TAC[WADD; WMUL] THEN CONV_TAC MOD_DOWN_CONV THEN
  REWRITE_TAC[ARITH_RULE `i * 8 = 8 * i`] THEN
  CONJ_TAC THEN MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC);;

let dc_ptr i = vsubst [i,`i:num`] `WADD b (WMUL i 8)`;;

let dc_ptr_index t = rand (rator (rand t));;

(* |- t = WADD b (WMUL i 8), with the place for t = b                        *)

let dc_toptr place t =
  let i = dc_index [t,1] in
  if t = dc_ptr i then REFL t else
  let lt = if is_var t then MATCH_MP PLACE_BASE place
           else prove(mk_binop `(<):num->num->bool` t (mk_numeral dc_two64),
                      REWRITE_TAC[WORD_LT]) in
  MP (MATCH_MP PTR_NORM (dc_addr t i)) lt;;

(* |- l = l' where l' has the registers that ptr selects in this form        *)

let rec dc_canon place ptr l =
  match l with
    [] -> REFL (dc_ltm [])
  | (r,v)::t ->
      let th = dc_canon place ptr t in
      let e = mk_comb(`CONS:num#num->(num#num)list->(num#num)list`,
                      mk_pair(dc_n r,v)) in
      if ptr r then
        MK_COMB(AP_TERM (rator e) (AP_TERM (rator (rand e))
                                     (dc_toptr place v)),th)
      else AP_TERM e th;;

(* ------------------------------------------------------------------------- *)
(* Tuples and sums: the values that go around a loop or out of it.           *)
(* ------------------------------------------------------------------------- *)

let dc_tuple = function [] -> `one` | l -> end_itlist (curry mk_pair) l;;
let dc_varstruct = function [] -> `u:1` | l -> dc_tuple l;;

let dc_inl y ty = mk_icomb(inst [ty,`:B`] `INL:A->A+B`,y)
and dc_inr y ty = mk_icomb(inst [ty,`:A`] `INR:B->A+B`,y);;

let rec dc_inj tys j e =
  match tys with
    [_] -> e
  | _::t -> let rest = end_itlist (fun a b -> mk_type("sum",[a;b])) t in
      if j = 0 then dc_inl e rest else dc_inr (dc_inj t (j - 1) e) (hd tys)
  | [] -> failwith "dc_inj";;

let dc_sumcase = end_itlist (fun f g -> list_mk_icomb "SUMCASE" [f; g]);;

(* X e, for X made from SUMCASE and abstractions, e from INL, INR, tuples *)

let rec dc_apply tm =
  let f,e = dest_comb tm in
  if is_abs f then BETA_CONV tm else
  match f with
    Comb(Comb(Const("SUMCASE",_),_),_) ->
      (GEN_REWRITE_CONV I [SUMCASE] THENC dc_apply) tm
  | _ -> GEN_BETA_CONV tm;;

(* from |- P (x,y,z) to |- !p. P p, given P and the variables *)

let rec dc_gen_tuple q vs th =
  match vs with
    [] -> let one_ind = prove(`!P. P one ==> !x:1. P x`,
            REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[one] THEN
            ASM_REWRITE_TAC[]) in
          let v = genvar `:1` in
          CONV_RULE (BINDER_CONV BETA_CONV)
            (MP (SPEC q one_ind)
                (EQ_MP (SYM (BETA_CONV (mk_comb(q,`one`)))) th))
  | [v] -> GEN v th
  | v::t ->
      let p = genvar (type_of (dc_tuple t)) in
      let q' = mk_abs(p,rhs (concl (BETA_CONV (mk_comb(q,mk_pair(v,p)))))) in
      let th1 = GEN v (dc_gen_tuple q' t th) in
      let eq = ISPEC q FORALL_PAIR_THM in
      let eq = CONV_RULE (LAND_CONV (BINDER_CONV BETA_CONV) THENC
        RAND_CONV (BINDER_CONV (BINDER_CONV BETA_CONV))) eq in
      EQ_MP (SYM eq) th1;;

(* ------------------------------------------------------------------------- *)
(* The code and its instructions.                                            *)
(* ------------------------------------------------------------------------- *)

(* for a theorem |- code0 = [w0; w1; ...] with code0 a constant: the length  *)
(* and per instruction k < LENGTH code and ARM_INSTR code k i, all with the  *)
(* hypothesis code = code0                                                   *)

let ARM_CODE_ALL = prove
 (`!ws l:num list. ARM_CODE (APPEND l ws) (LENGTH l) ws`,
  LIST_INDUCT_TAC THEN GEN_TAC THEN REWRITE_TAC[ARM_CODE] THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; EL_APPEND; LT_REFL; SUB_REFL; EL; HD;
              ARITH_RULE `n < n + SUC m`] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l [h:num]`) THEN
  REWRITE_TAC[LENGTH_APPEND; LENGTH; ARITH; GSYM APPEND_ASSOC; APPEND]);;

let ARM_CODE_SELF = prove
 (`!code0 ws:num list.
     code0 = ws ==> !code. code = code0 ==> ARM_CODE code 0 ws`,
  REPEAT GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN GEN_TAC THEN
  DISCH_THEN SUBST1_TAC THEN
  ACCEPT_TAC(REWRITE_RULE[APPEND; LENGTH]
    (ISPECL [`ws:num list`; `[]:num list`] ARM_CODE_ALL)));;

let dc_program def =
  let hyp0 = UNDISCH (SPEC `code:num list` (MATCH_MP ARM_CODE_SELF def)) in
  let cons = CONJUNCT2 ARM_CODE in
  let rec go th =
    if is_const (rand (concl th)) then [] else
    let th = GEN_REWRITE_RULE I [cons] th in
    let lt,th = CONJ_PAIR th in
    let el,th = CONJ_PAIR th in
    let th = CONV_RULE (LAND_CONV NUM_ADD_CONV) th in
    let dec = ARM_EVAL_CONV (mk_comb(`ARM_DECODE`,rand (concl el))) in
    (lt,MATCH_MP (MATCH_MP (MATCH_MP INSTR_RULE lt) el) dec)::go th in
  Array.of_list (go hyp0);;

(* ------------------------------------------------------------------------- *)
(* Symbolic execution: theorems |- ARM_SIM code c b size fr X W d z cf where *)
(* d = (k0 + i,l,A) is given and W is the result.                            *)
(* ------------------------------------------------------------------------- *)

let dc_w th = rand (rator (rator (rator (concl th))));;
let dc_on_w conv =
  CONV_RULE (RATOR_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV conv))));;
let dc_on_d conv = CONV_RULE (RATOR_CONV (RATOR_CONV (RAND_CONV conv)));;
let dc_on_l conv = dc_on_d (RAND_CONV (LAND_CONV conv));;

let rec dc_count v tm =
  match tm with
    Comb(f,x) -> dc_count v f + dc_count v x
  | Abs(y,t) -> if y = v then 0 else dc_count v t
  | _ -> if tm = v then 1 else 0;;

(* the theorem for a variable v, used for the value x: a let if the result   *)
(* mentions it more than once                                                *)

let dc_bind v x th =
  if v = x then th else
  let w = dc_w th in
  let th' = INST [x,v] th in
  if dc_count v w <= 1 then th' else
  dc_on_w (fun _ -> SYM (let_CONV (mk_let([v,x],w)))) th';;

(* values that are filled in: at most one atom, or relative to b *)

let dc_cheap v = is_var v || length (snd (dc_lin v)) <= 1 &&
    not (exists (fun (a,_) -> not (is_var a)) (snd (dc_lin v))) ||
  mem `b:num` (frees v);;

let dc_reg r = mk_var("x" ^ string_of_int r,`:num`);;
let dc_A = `A:num->num`;;

let DC_CONDF = (CONJUNCTS o prove)
 (`(!z cf. ARM_CONDF 0 z cf z) /\ (!z cf. ARM_CONDF 1 z cf (~z)) /\
   (!z cf. ARM_CONDF 2 z cf cf) /\
   (!z x y. ARM_CONDF 3 z (y <= x) (x < y)) /\
   (!z cf. ARM_CONDF 3 z cf (~cf))`,
  REWRITE_TAC[ARM_CONDF] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NOT_LE]);;

let DC_COND_NOT = prove
 (`!p x y:A. (if ~p then x else y) = (if p then y else x)`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let DC_COND_CONV =        (* conditions on numerals, negated conditions *)
  let guard tm = let p,_ = dest_cond tm in
    if frees p = [] then
      (RATOR_CONV (RATOR_CONV (RAND_CONV NUM_REDUCE_CONV)) THENC
       GEN_REWRITE_CONV I [COND_CLAUSES]) tm
    else failwith "guard" in
  TRY_CONV (guard ORELSEC REWR_CONV DC_COND_NOT);;

(* the state after a loop: the registers it gives, and the old ones except  *)
(* those in fr                                                               *)

let DC_AFTER = prove
 (`!k:num l1:(num#num)list A:num->num l2.
     (FST (k,l1,A),APPEND (FST (SND (k,l1,A))) l2,SND (SND (k,l1,A))) =
     (k,APPEND l1 l2,A)`,
  REWRITE_TAC[]);;

let DC_FILTER = (CONJUNCTS o prove)
 (`(!fr. FILTER (\p:num#num. ~MEM (FST p) fr) [] = []) /\
   (!fr r v t. MEM r fr ==> FILTER (\p:num#num. ~MEM (FST p) fr)
      (CONS (r,v) t) = FILTER (\p. ~MEM (FST p) fr) t) /\
   (!fr r v t. ~MEM r fr ==> FILTER (\p:num#num. ~MEM (FST p) fr)
      (CONS (r,v) t) = CONS (r,v) (FILTER (\p. ~MEM (FST p) fr) t))`,
  SIMP_TAC[FILTER]);;

let dc_nmem =
  let tab = Hashtbl.create 100 in
  fun r fr -> try Hashtbl.find tab (r,fr) with Not_found ->
    let th = EQT_ELIM (REWRITE_CONV[MEM; ARITH_EQ]
               (mk_neg(list_mk_icomb "MEM" [r; fr]))) in
    Hashtbl.add tab (r,fr) th; th;;

let dc_filter fr l =
  let rec go l =
    if is_const l then SPEC fr (el 0 DC_FILTER) else
    let p,t = dest_cons l in
    let r,v = dest_pair p in
    let th = go t in
    if mem r (dest_list fr)
    then TRANS (MATCH_MP (SPECL [fr; r; v; t] (el 1 DC_FILTER))
                         (dc_mem r fr)) th
    else let th1 = MP (SPECL [fr; r; v; t] (el 2 DC_FILTER))
                      (dc_nmem r fr) in
         TRANS th1 (AP_TERM (rator (rand (concl th1))) th) in
  go l;;

let rec dc_append tm =
  (GEN_REWRITE_CONV I [CONJUNCT1 APPEND] ORELSEC
   (GEN_REWRITE_CONV I [CONJUNCT2 APPEND] THENC RAND_CONV dc_append)) tm;;

let SIM_NONE = prove
 (`!code c b size fr (X:E->num#(num#num)list#(num->num)) d z cf.
     ARM_SIM code c b size fr X NONE d z cf`,
  REWRITE_TAC[ARM_SIM; distinctness "option"]);;

(* values that do not depend on the path: usable in loops and joins *)

let dc_x30 = `x30:num`;;
let dc_fixed t = subset (frees t) [dc_x30; `b:num`; `c:num`];;

type dc_ctx =
 {cname : string; fr : term; xt : term;
  fin : int -> (int * term) list -> term -> term option;
  at : int -> dc_val array;          (* what is known at a place to stop *)
  joins : (int,thm) Hashtbl.t};;

let dc_rules = map (fun th ->
    let th = SPEC_ALL th in
    let c = snd (splitlist dest_imp (concl th)) in
    let _,args = strip_comb c in
    list_mk_comb(`ARM_OP`,fst (chop_list 4 args)),th)
  [OP_MOV; OP_ADDI; OP_SUBI; OP_SUBSI; OP_ADD; OP_SUB; OP_SUBS; OP_MOVZ;
   OP_MOVK; OP_AND; OP_OR; OP_XOR; OP_ANDS; OP_ANDI; OP_ORI; OP_XORI;
   OP_ANDSI; OP_SHL; OP_SHR; OP_MUL; OP_DIV; OP_LSL; OP_LSR];;

(* |- ARM_OP i l z cf d v z' cf' for the instruction i, v simplified *)

let dc_op itm l z cf =
  let pat = list_mk_comb(`ARM_OP`,[itm; dc_ltm l; z; cf]) in
  let rec go th =
    if not (is_imp (concl th)) then th else
    let a = lhand (concl th) in
    match strip_comb a with
      Const("LOOK",_),[n;x;_] ->
        let lk = dc_look l (dc_int n) in
        let v = rand (rator (concl lk)) in
        go (MP (INST [v,x] th) lk)
    | Const("=",_),[Comb(Comb(Const("+",_),r),x);_] when is_var x ->
        let th = INST [dc_n (64 - dc_int r),x] th in
        go (NMP th)
    | _ -> go (MP th (dc_numth a)) in
  (* lsl and lsr are the same instruction: the first rule that fits *)
  let th = try tryfind (fun (p,th) ->
      go (INSTANTIATE (term_match [] p pat) th)) dc_rules
    with Failure _ -> failwith ("decompile: " ^ string_of_term itm) in
  CONV_RULE (RATOR_CONV (RATOR_CONV (RAND_CONV DC_VAL_CONV))) th;;

(* a definition, or the same one from before *)

let dc_definition eq =
  try new_definition eq with Failure _ ->
  let v,ps = strip_comb (lhs eq) in
  let c = mk_const(name_of v,[]) in
  let eq' = subst [c,v] eq in
  find (fun th -> aconv (concl (SPEC_ALL th)) eq') !the_definitions;;

(* decompile name size prog k0 n args frame: the theorem for the function    *)
(* that has the n instructions from k0 on in prog (made by dc_program), with *)
(* the registers args as arguments, and the definitions, inner ones first;   *)
(* size is the memory size (a numeral).  With frame = Some m the register    *)
(* x10 is b + m (a numeral) at the entry.  The function returns to           *)
(* instruction kr, or it jumps to the end of the code.  It is added to       *)
(* dc_callees, for the functions that call it.                               *)

let decompile name size prog k0 n args frame =
  let place = ASSUME (vsubst [size,`size:num`]
                        `ARM_PLACE (code:num list) size c b`) in
  let total = Array.length prog in
  let lth i = fst prog.(k0 + i) and ith i = snd prog.(k0 + i) in
  let itm i = rand (concl (ith i)) in
  let ins = Array.init n (fun i ->
    let f,a = strip_comb (itm i) in
    let f = fst (dest_const f) in
    if f <> "BranchImm" && f <> "BranchCond" then f,a else
    let j = i + dc_off (hd a) in
    if 0 <= j && j < n then f,a
    else if f = "BranchCond" then "Never",a
    else if k0 + j = total then "Halt",a
    else "Call",[dc_n (k0 + j)]) in
  let halts = exists (fun (f,_) -> f = "Halt") (Array.to_list ins) in
  let back = ASSUME `x30 = c + 4 * kr` in
  let results = if frame <> None && not halts then [0;10] else [0] in
  let slots = ref ([]:(int * term) list) in
  let preds,live,consts,loops = dc_analyse ins
    (match frame with Some m -> Some (dest_numeral m) | None -> None)
    results in
  let defs l = sort (<) (setify (flat (map (fun i ->
    match ins.(i) with
      "Call",[k] -> let _,_,fr = assoc (dc_int k) !dc_callees in fr
    | _ -> dc_def ins.(i)) l))) in
  let kn i = dc_n (k0 + i) in
  let next i = dc_numth (mk_eq(mk_binop `(+)` (kn i) `1`,kn (i + 1))) in
  let cst st r = match st.(r) with
      Cst x -> Some (mk_numeral x)
    | Base x -> Some (if Num.eq_num x num_0 then `b:num`
                      else list_mk_comb(dc_wadd,[`b:num`; mk_numeral x]))
    | _ -> None in
  let isptr st r = st.(r) = Ptr in
  (* the registers at i with the values st: constants, or variables *)
  let entry st regs var =
    map (fun r -> r,match cst st r with
      Some t -> t
    | None -> if isptr st r then dc_ptr (var r) else var r) regs in
  (* the values l for the variables of the entry hl *)
  let inst_vars l hl = mapfilter (fun (r,v) ->
    let x = dc_reg r in
    if v = x then assoc r l,x
    else if v = dc_ptr x then dc_ptr_index (assoc r l),x else fail ()) hl in
  let has_const st r = cst st r <> None in
  let mem1 = MATCH_MP SIM_OP place and memb = MATCH_MP SIM_B place in
  let bcond = MATCH_MP SIM_BCOND place in
  let loads = map (fun th -> MATCH_MP th place) [SIM_LDR; SIM_LDRX]
  and stores = map (fun th -> MATCH_MP th place) [SIM_STR; SIM_STRX] in
  let loop_thms = Hashtbl.create 10 and defns = ref [] in
  let define nm params rhs =
    let v = mk_var(name ^ nm,itlist (mk_fun_ty o type_of) params
                                    (type_of rhs)) in
    let eq = mk_eq(list_mk_comb(v,params),rhs) in
    let th = SPEC_ALL (dc_definition eq) in
    defns := th :: !defns; th in
  let guard_conv i = if is_numeral i then
      RATOR_CONV (RATOR_CONV (RAND_CONV NUM_REDUCE_CONV)) THENC
      GEN_REWRITE_CONV I [COND_CLAUSES]
    else ALL_CONV in
  (* how many instructions to go: joins with few are copied *)
  let small ctx i =
    let rec go seen = function
        [] -> length seen <= !dc_size
      | j::t -> if mem j seen || ctx.fin j [] dc_A <> None then go seen t
                else if can (assoc j) loops then false
                else go (j::seen) (dc_succs j ins.(j) @ t) in
    go [] [i] in
  let done_thm ctx i l tm z cf e =
    let xe = dc_apply (mk_comb(ctx.xt,e)) in
    let l' = lhand (rand (rand (concl xe))) in
    let th = MATCH_MP SIM_DONE xe in
    let th = MATCH_MP th (dc_sub l' (dc_ltm l)) in
    let th = SPEC_ALL th in
    let _,av = strip_comb (concl th) in
    INST [`code:num list`,el 0 av; `c:num`,el 1 av; `b:num`,el 2 av;
          size,el 3 av; ctx.fr,el 4 av; z,el 8 av; cf,el 9 av] th in
  (* weaken a theorem for the values l' to l *)
  let weaken l th =
    let l' = lhand (rand (rand (rator (rator (concl th))))) in
    if l' = dc_ltm l then th else
    MATCH_MP (MATCH_MP SIM_WEAKEN (dc_sub l' (dc_ltm l))) th in
  let rec exec ctx first i l0 am z cf =
    let stops = not first && (ctx.fin i [] dc_A <> None ||
      can (assoc i) loops || length preds.(i) > 1) in
    let ceq = if stops && exists (fun (r,_) -> isptr (ctx.at i) r) l0
              then dc_canon place (isptr (ctx.at i)) l0
              else REFL (dc_ltm l0) in
    let same = lhs (concl ceq) = rhs (concl ceq) in
    let l = if same then l0 else dc_unl (rhs (concl ceq)) in
    (if same then I else dc_on_l (K (SYM ceq))) (exec1 ctx first i l am z cf)
  and exec1 ctx first i l am z cf =
    let stop = if first then None else ctx.fin i l am in
    match stop with
      Some e -> done_thm ctx i l am z cf e
    | None ->
        if not first && can (assoc i) loops then call_loop ctx i l am z cf
        else if not first && length preds.(i) > 1 && not (small ctx i)
        then call_join ctx i l am z cf
        else step ctx i l am z cf
  and step ctx i l am z cf =
    let c,a = ins.(i) in
    if !dc_trace then print_endline (string_of_int (k0 + i) ^ " " ^ c);
    let avoid = freesl (am :: z :: cf :: `b:num` :: map snd l) in
    if c = "BranchReg" then
      let lk = dc_look l (dc_int (hd a)) in
      let lk = CONV_RULE (RATOR_CONV (RAND_CONV (REWR_CONV back))) lk in
      let e = mk_pair(am,try assoc 0 l with Failure _ -> dc_reg 0) in
      MATCH_MP (MATCH_MP (MATCH_MP SIM_RET (ith i)) lk)
               (done_thm ctx i l am z cf e)
    else if c = "Halt" then
      let e = mk_pair(am,try assoc 0 l with Failure _ -> dc_reg 0) in
      let le = CONV_RULE (LAND_CONV NUM_SUC_CONV)
        (GEN_REWRITE_RULE I [GSYM LE_SUC_LT] (fst prog.(total - 1))) in
      let th = MATCH_MP (MATCH_MP (MATCH_MP SIM_BEND place) (ith i)) le in
      MATCH_MP (NMP th) (done_thm ctx i l am z cf e)
    else if c = "Call" then call_function ctx i l am z cf
    else if c = "Never" then
      let j = i + dc_off (hd a) in
      let th = MATCH_MP (MATCH_MP bcond (ith i)) (fst prog.(k0 + j)) in
      let th = MATCH_MP (NMP th) (next i) in
      let pat = list_mk_comb(`ARM_CONDF`,[el 1 a; z; cf]) in
      let cth = tryfind (fun r -> PART_MATCH rator r pat) DC_CONDF in
      let g = rand (concl cth) in
      let le = MATCH_MP (MATCH_MP PLACE_LE place)
        (dc_numth (list_mk_conj (map (fun t ->
           mk_binop `(<=)` (rand t) (mk_binop `( * )` `8` size))
           [rand g; lhand g]))) in
      let no = (REWR_CONV (GSYM NOT_LE) THENC RAND_CONV (REWR_CONV le) THENC
                NUM_REDUCE_CONV) g in
      let none = ISPECL [`code:num list`; `c:num`; `b:num`; size; ctx.fr;
        ctx.xt; mk_pair(dc_n (k0 + j),mk_pair(dc_ltm l,am)); z; cf]
        SIM_NONE in
      let th = MATCH_MP (MATCH_MP th cth) none in
      dc_on_w (RATOR_CONV (RATOR_CONV (RAND_CONV (K no))) THENC
               GEN_REWRITE_CONV I [COND_CLAUSES])
        (MATCH_MP th (exec ctx false (i + 1) l am z cf))
    else if c = "Address" then
      let j = i + dc_off (hd a) and d = dc_int (el 1 a) in
      let th = MATCH_MP (MATCH_MP (MATCH_MP SIM_ADR place) (ith i))
                        (fst prog.(k0 + j)) in
      let th = MATCH_MP (MATCH_MP (NMP th) (next i)) (dc_frame d ctx.fr) in
      let v = mk_binop `(+)` `c:num` (mk_binop `( * )` `4` (kn j)) in
      let eq = dc_setr d v l in
      MATCH_MP th (dc_on_l (K (SYM eq)) (exec ctx false (i + 1)
        (dc_unl (rand (concl eq))) am z cf))
    else if c = "BranchImm" then
      let j = i + dc_off (hd a) in
      let th = MATCH_MP (MATCH_MP memb (ith i)) (lth j) in
      MATCH_MP (NMP th)
               (exec ctx false j l am z cf)
    else if c = "BranchCond" then
      let j = i + dc_off (hd a) in
      let th = MATCH_MP (MATCH_MP bcond (ith i)) (lth j) in
      let th = MATCH_MP (NMP th) (next i) in
      let pat = list_mk_comb(`ARM_CONDF`,[el 1 a; z; cf]) in
      let cth = tryfind (fun r -> PART_MATCH rator r pat) DC_CONDF in
      let sl = !slots in
      let left = exec ctx false j l am z cf in
      let th = MATCH_MP (MATCH_MP th cth) left in
      slots := sl;
      dc_on_w DC_COND_CONV
        (MATCH_MP th (exec ctx false (i + 1) l am z cf))
    else if c = "LoadStore" || c = "LoadStoreReg" then
      let isld = hd a = `T` in
      let rn = dc_int (el 2 a) and rt = dc_int (el 3 a) in
      let lk r = dc_look l r in
      let value r = rand (rator (concl (lk r))) in
      let rule = (if c = "LoadStore" then hd else last)
                   (if isld then loads else stores) in
      let sum,idx,bound =
        if c = "LoadStore" then
          let off = el 1 a in
          mk_binop `(+)` (value rn) off,
          dc_index [value rn,1; off,1],
          NMP
        else
          let rm = dc_int (el 1 a) in
          mk_binop `(+)` (value rn) (mk_binop `( * )` (value rm) `8`),
          dc_index [value rn,1; value rm,8],I in
      let th0 = MATCH_MP (MATCH_MP rule (ith i)) (lk rn) in
      let th0 = if c = "LoadStoreReg"
                then MATCH_MP th0 (lk (dc_int (el 1 a))) else th0 in
      let th0 = if isld then th0 else MATCH_MP th0 (lk rt) in
      let th0 = SPEC_ALL (bound (SPEC_ALL th0)) in
      let th0 = MATCH_MP th0 (dc_addr sum idx) in
      let th0 = MATCH_MP th0 (next i) in
      let slot = if c = "LoadStore" && rn = 10
                 then Some (dc_int (el 1 a) / 8) else None in
      let old = match slot with
          Some k when isld ->
            (try Some (assoc k !slots) with Failure _ -> None)
        | _ -> None in
      if old <> None then
        let v = match old with Some v -> v | None -> fail () in
        let th0 = MATCH_MP th0 (dc_frame rt ctx.fr) in
        let test = mk_eq(mk_comb(am,idx),v) in
        let eq = dc_setr rt v l in
        let rest = exec ctx false (i + 1) (dc_unl (rand (concl eq)))
                        am z cf in
        let eq' = TRANS (AP_THM (AP_TERM (rator (rator (lhs (concl eq))))
                                         (ASSUME test)) (dc_ltm l)) eq in
        let th = MATCH_MP th0 (dc_on_l (K (SYM eq')) rest) in
        MATCH_MP SIM_TEST (DISCH test (dc_on_w (guard_conv idx) th))
      else
      let () = match slot with
          Some k when not isld ->
            slots := (k,value rt) :: filter (fun (j,_) -> j <> k) !slots
        | _ -> () in
      let res =
        if isld then
          let v = variant avoid (dc_reg rt) in
          let x = mk_comb(am,idx) in
          let th0 = MATCH_MP th0 (dc_frame rt ctx.fr) in
          let eq = dc_setr rt v l in
          let rest = exec ctx false (i + 1) (dc_unl (rand (concl eq)))
                          am z cf in
          let rest = dc_bind v x rest in
          let eq = INST [x,v] eq in
          MATCH_MP th0 (dc_on_l (K (SYM eq)) rest)
        else
          let v = variant avoid dc_A in
          let x = list_mk_comb(`UPD`,[am; idx; value rt]) in
          MATCH_MP th0 (dc_bind v x (exec ctx false (i + 1) l v z cf)) in
      dc_on_w (guard_conv idx) res
    else
      let op = dc_op (itm i) l z cf in
      let av = snd (strip_comb (concl op)) in
      (* a comparison of pointers: of the indices, if they are in range *)
      let op,test = match el 6 av with
          Comb(Comb(Const("=",_),x),y) when !dc_pointers && el 6 av <> z &&
              type_of x = `:num` && mem `b:num` (frees x) &&
              mem `b:num` (frees y) ->
            let cmp = MATCH_MP (MATCH_MP PTR_CMP place)
              (CONJ (dc_toptr place x) (dc_toptr place y)) in
            let test = lhand (concl cmp) in
            let zth,cth = CONJ_PAIR (UNDISCH cmp) in
            CONV_RULE (RAND_CONV (K cth) THENC
                       RATOR_CONV (RAND_CONV (K zth))) op,Some test
        | _ -> op,None in
      let av = snd (strip_comb (concl op)) in
      let d = dc_int (el 4 av) and x = el 5 av in
      let z' = el 6 av and cf' = el 7 av in
      let new_ = variant avoid (dc_reg d) in
      (* the value in the list, and the variable in it with what it is *)
      let v,w,y =
        if d = 31 || dc_cheap x then x,x,x else
        match x with
          Comb(Comb(Const("WMUL",_),y),n) when !dc_pointers && is_numeral n
            -> list_mk_comb(dc_wmul,[new_; n]),new_,y
        | _ -> new_,new_,x in
      let th = MATCH_MP (MATCH_MP (MATCH_MP mem1 (ith i)) op) (next i) in
      let th = MATCH_MP th (dc_frame d ctx.fr) in
      let eq = dc_setr d v l in
      let rest = dc_bind w y (exec ctx false (i + 1)
                   (dc_unl (rand (concl eq))) am z' cf') in
      let eq = if is_var w then INST [y,w] eq else eq in
      let th = MATCH_MP th (dc_on_l (K (SYM eq)) rest) in
      (match test with
         Some t -> MATCH_MP SIM_TEST (DISCH t th) | None -> th)
  and call_join ctx i l am z cf =
    let st = entry consts.(i) live.(i) dc_reg in
    let jth = try Hashtbl.find ctx.joins i with Not_found ->
      let sl = !slots in
      slots := filter (dc_fixed o snd) sl;
      let zv = `z:bool` and cv = `cf:bool` in
      let th = step ctx i st dc_A zv cv in
      let w = dc_w th in
      let ps = filter (fun v -> mem v (frees w))
                 (dc_A :: `b:num` :: `c:num` ::
                    map dc_reg (subtract live.(i) [30] @ [30])) in
      let d = define ("_" ^ string_of_int i) ps w in
      slots := sl;
      let th = GENL [zv; cv] (dc_on_w (K (SYM d)) th) in
      Hashtbl.add ctx.joins i th; th in
    let th = INST ((am,dc_A) :: inst_vars l st) jth in
    weaken l (SPECL [z; cf] th)
  and call_loop ctx i l am z cf =
    let lp = assoc i loops in
    let inside = union lp.lregion lp.lstubs in
    let ds = defs inside in
    let writes = exists (fun j -> dc_store ins.(j)) inside in
    let fr' = mk_list(map dc_n ds,`:num`) in
    let hl = entry consts.(i) live.(i) dc_reg in
    let vregs = filter (fun r -> mem r ds && not (has_const consts.(i) r))
                  live.(i) in
    let hvars = (if writes then [dc_A] else []) @ map dc_reg vregs in
    if hvars = [] then failwith "decompile: a loop that changes nothing";
    let descr vars k regs = mk_gabs(dc_varstruct vars,
      mk_pair(kn k,mk_pair(dc_ltm regs,dc_A))) in
    let h = descr hvars i hl in
    let exits = map (fun (e,st) ->
      let regs = filter (fun r -> mem r ds) live.(e) in
      let xs = filter (not o has_const st) regs in
      let vars = (if writes then [dc_A] else []) @ map dc_reg xs in
      e,(xs,vars,entry st regs)) lp.lexits in
    let y = dc_sumcase (map (fun (e,(_,vars,en)) -> descr vars e (en dc_reg))
                            exits) in
    let tys = map (fun (_,(_,vars,_)) -> type_of (dc_varstruct vars)) exits in
    let ety = end_itlist (fun a b -> mk_type("sum",[a;b])) tys in
    let vty = type_of (dc_tuple hvars) in
    let lth = try Hashtbl.find loop_thms i with Not_found ->
      let fin j l am =
        let am' = if writes then [am] else [] in
        let st = if j = i then consts.(i)
                 else try assoc j lp.lexits with Failure _ -> consts.(j) in
        let val_ r = try let v = assoc r l in
                         if isptr st r then dc_ptr_index v else v
                     with Failure _ -> dc_reg r in
        if j = i then
          Some (dc_inl (dc_tuple (am' @ map val_ vregs)) ety)
        else match
          (try Some (index j (map fst exits)) with Failure _ -> None) with
          None -> None
        | Some m ->
            let xs,_,_ = assoc j exits in
            Some (dc_inr (dc_inj tys m (dc_tuple (am' @ map val_ xs)))
                         vty) in
      let sl = !slots in
      slots := filter (dc_fixed o snd) sl;
      let ctx' = {cname = name; fr = fr'; xt = dc_sumcase [h; y];
                  fin = fin; joins = Hashtbl.create 5;
                  at = (fun j -> if j = i then consts.(i) else
                          try assoc j lp.lexits
                          with Failure _ -> consts.(j))} in
      let zv = `z:bool` and cv = `cf:bool` in
      let th = step ctx' i hl dc_A zv cv in
      slots := sl;
      let w = dc_w th in
      let nm = "_" ^ string_of_int i in
      let ps = filter (fun v -> mem v (frees w) && not (mem v hvars))
                 (dc_A :: `b:num` :: `c:num` ::
                    map dc_reg (subtract live.(i) [30] @ [30])) in
      let tup = dc_tuple hvars in
      let body = define (nm ^ "_body") (ps @ [tup]) w in
      let bodyc = rator (lhs (concl body)) in
      let loopd = define nm ps (mk_icomb(
        `RERUN:(V->(V+E)option)->V->(E)option`,
                                        bodyc)) in
      let th = dc_on_w (K (SYM body)) th in
      let hd_eq = dc_apply (mk_comb(h,tup)) in
      let th = GENL [zv; cv] (dc_on_d (K (SYM hd_eq)) th) in
      let v = genvar vty in
      let q = mk_abs(v,list_mk_forall([zv; cv],
        list_mk_comb(fst (strip_comb (snd (strip_forall (concl th)))),
          let av = snd (strip_comb (snd (strip_forall (concl th)))) in
          let a1,a2 = chop_list 6 av in
          a1 @ [mk_comb(bodyc,v); mk_comb(h,v); zv; cv]))) in
      let th = dc_gen_tuple q hvars th in
      let it = ISPECL [`code:num list`; `c:num`; `b:num`; size; fr'; y; h;
                       bodyc] SIM_ITER in
      let th = MP it th in
      let th = SPEC tup th in
      let th = CONV_RULE (BINDER_CONV (BINDER_CONV
        (RATOR_CONV (RATOR_CONV (RAND_CONV (K hd_eq) THENC
           RATOR_CONV (RAND_CONV (RATOR_CONV (K (SYM loopd))))))))) th in
      Hashtbl.add loop_thms i th; th in
    let inst_ = (am,dc_A) :: inst_vars l hl in
    after ctx i l am z cf (kn i) (SPECL [z; cf] (INST inst_ lth)) fr' writes
      (map (fun (e,(_,vars,_)) -> e,vars) exits)
  (* a call: jump to the function, which returns to the next instruction *)
  and call_function ctx i l am z cf =
    let k = dc_int (hd (snd ins.(i))) in
    let fth,_,_ = assoc k !dc_callees in
    let th = MATCH_MP (MATCH_MP memb (ith i)) (fst prog.(k)) in
    let l' = dc_unl (lhand (rand (rand (rator (rator (concl fth)))))) in
    (* one substitution: z and cf can mention the registers *)
    let fth = INST ([am,dc_A; z,`z:bool`; cf,`cf:bool`;
                     kn (i + 1),`kr:num`] @ mapfilter (fun (r,v) ->
      if is_var v && v = dc_reg r then assoc r l,v else fail ()) l') fth in
    let fr' = rand (rator (rator (rator (rator (rator (concl fth)))))) in
    MATCH_MP (NMP th) (after ctx i l am z cf (dc_n k) fth fr' true
                         [i + 1,[dc_A; dc_reg 0]])
  (* what comes after a loop or a call: lt is its theorem, fr' the registers *)
  (* it changes, and for every way out the instruction and the variables     *)
  and after ctx i l am z cf kpos lt fr' writes exits =
    let ds = map dc_int (dest_list fr') in
    let tys = map (fun (_,vars) -> type_of (dc_varstruct vars)) exits in
    let l' = lhand (rand (rand (rator (rator (concl lt))))) in
    let y = rand (rator (rator (rator (rator (concl lt))))) in
    (* what comes after the loop *)
    let kept = filter (fun (r,_) -> not (mem r ds)) l in
    let zv = genvar `:bool` and cv = genvar `:bool` in
    let filt = list_mk_icomb "FILTER"
      [mk_abs(`p:num#num`,mk_neg(list_mk_icomb "MEM"
         [`FST(p:num#num)`; fr'])); dc_ltm l] in
    let after e =          (* the state description, e a term *)
      let ye = mk_comb(y,e) in
      mk_pair(mk_icomb(`FST:A#B->A`,ye),
        mk_pair(list_mk_icomb "APPEND"
                  [mk_icomb(`FST:A#B->A`,mk_icomb(`SND:A#B->B`,ye)); filt],
                mk_icomb(`SND:A#B->B`,mk_icomb(`SND:A#B->B`,ye)))) in
    let conts = map (fun (m,(e,vars)) ->
      let avoid = ref (freesl (`b:num` :: (if writes then [] else [am]) @
                               map snd kept)) in
      let vars' = map (fun v -> let v' = variant !avoid v in
                                avoid := v' :: !avoid; v') vars in
      let u = genvar (el m tys) in
      let tup = dc_tuple vars' in
      let inj = dc_inj tys m in
      let descr_of tup = (DEPTH_CONV (fun t ->
          if is_comb t && rator t = y then dc_apply t
          else failwith "") THENC GEN_REWRITE_CONV I [DC_AFTER] THENC
        RAND_CONV (LAND_CONV (RAND_CONV (dc_filter fr' o rand) THENC
                              dc_append))) (after (inj tup)) in
      let _,la = dest_pair (rand (concl (descr_of tup))) in
      let lnew,am' = dest_pair la in
      let th = exec ctx false e (dc_unl lnew) am' zv cv in
      let g = mk_gabs(dc_varstruct vars',dc_w th) in
      (* new variables: the old values can mention the same names *)
      let gvars = map (genvar o type_of) vars' in
      let th = INST (zip gvars vars') th in
      u,inj,gvars,descr_of (dc_tuple gvars),th,g)
      (zip (0--(length exits - 1)) exits) in
    let g = dc_sumcase (map (fun (_,_,_,_,_,g) -> g) conts) in
    let stmt e =
      list_mk_forall([zv; cv],list_mk_comb(
        inst [fst (dest_fun_ty (type_of ctx.xt)),`:Z`]
          `ARM_SIM:num list->num->num->num->num list->
                   (Z->num#(num#num)list#(num->num))->(Z)option->
                   num#(num#num)list#(num->num)->bool->bool->bool`,
        [`code:num list`; `c:num`; `b:num`; size; ctx.fr; ctx.xt;
         mk_comb(g,e); after e; zv; cv])) in
    let parts = map (fun (u,inj,vars',dth,th,_) ->
      let ge = dc_apply (mk_comb(g,inj (dc_tuple vars'))) in
      let th = dc_on_w (K (SYM ge)) (dc_on_d (K (SYM dth)) th) in
      dc_gen_tuple (mk_abs(u,stmt (inj u))) vars' (GENL [zv; cv] th)) conts in
    let rec join_sum inj tys parts =   (* !e. stmt (inj e) *)
      match tys,parts with
        [_],[p] -> p
      | _::t,p::ps ->
          let rty = end_itlist (fun a b -> mk_type("sum",[a;b])) t in
          let lty = hd tys in
          let q = join_sum (fun e -> inj (dc_inr e lty)) t ps in
          let w = genvar (mk_type("sum",[lty;rty])) in
          let pr = mk_abs(w,stmt (inj w)) in
          let ind = ISPEC pr sum_INDUCT in
          let ind = CONV_RULE (LAND_CONV (LAND_CONV (BINDER_CONV BETA_CONV)
            THENC RAND_CONV (BINDER_CONV BETA_CONV))
            THENC RAND_CONV (BINDER_CONV BETA_CONV)) ind in
          MP ind (CONJ p q)
      | _ -> failwith "join_sum" in
    let all = join_sum I tys parts in
    let cut = ISPECL [`code:num list`; `c:num`; `b:num`; size; ctx.fr; fr';
      ctx.xt; y; dc_w lt; g; kpos; dc_ltm l; l'; am; z; cf] SIM_CUT in
    let cut = MP (MP cut lt) (dc_sub l' (dc_ltm l)) in
    MP (MP cut (dc_sub fr' ctx.fr)) all in
  let old_sp = match frame with
      Some m -> [10,list_mk_comb(dc_wadd,[`b:num`; m])] | None -> [] in
  let l0 = map (fun r -> r,dc_reg r) args @ [9,`b:num`] @ old_sp @
           [30,dc_x30] in
  let xt = mk_gabs(mk_pair(dc_A,dc_reg 0),
    mk_pair((if halts then dc_n total else `kr:num`),
      mk_pair(dc_ltm ((0,dc_reg 0) :: (if halts then [] else old_sp)),
              dc_A))) in
  let ds = defs (0--(n-1)) in
  let ctx = {cname = name; fr = mk_list(map dc_n ds,`:num`); xt = xt;
             fin = (fun _ _ _ -> None); at = (fun j -> consts.(j));
             joins = Hashtbl.create 5} in
  if can (assoc 0) loops then failwith "decompile: loop at the entry";
  let th = exec ctx true 0 l0 dc_A `z:bool` `cf:bool` in
  let w = dc_w th in
  let d = define "" (dc_A :: map dc_reg args @
                     filter (fun v -> mem v (frees w))
                       [dc_x30; `b:num`; `c:num`]) w in
  let th = dc_on_w (K (SYM d)) th in
  let th = if halts then th else
    MP (INST [`c + 4 * kr`,dc_x30] (DISCH (concl back) th))
       (REFL `c + 4 * kr`) in
  dc_callees := (k0,(th,args,ds)) :: filter (fun (k,_) -> k <> k0)
                                       !dc_callees;
  th,rev !defns;;
