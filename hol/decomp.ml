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
(*   f_k p = ITER (f_k_body p)                                               *)
(*                                                                           *)
(* with p the registers (and memory) it only reads and v those it changes,   *)
(* and code after a join of paths that is not small becomes f_k as well.     *)
(* Only live registers occur, and registers that hold constants (also       *)
(* relative to the base b of the memory in x9) are filled in.               *)
(*                                                                           *)
(* decompile gives for a function f with arguments x.. and result x0         *)
(*                                                                           *)
(*   ARM_PLACE code size c b, ARM_CODE code k0 words                         *)
(*   |- ARM_SIM code c b size regs (\(A,x0). (kret,[0,x0],A))                *)
(*              (f A x..) (k0,[...; 9,b],A) z cf                             *)
(*                                                                           *)
(* that is, if f A x.. = SOME (A',x0') then the code runs from its entry to  *)
(* its return instruction (at kret), with memory A' and x0' in x0, and it    *)
(* changes no registers except regs.  Not yet: calls, adds/adcs, umulh.      *)
(* ========================================================================= *)

needs "decomp_thms.ml";;

let dc_size = ref 12;;    (* joins with at most this many instructions to go
                             are copied instead of made into a function *)

(* ------------------------------------------------------------------------- *)
(* Decoded instructions: the constructor and its arguments.                  *)
(* ------------------------------------------------------------------------- *)

let dc_int t = dest_small_numeral t;;
let dc_two64 = Num.power_num (Num.num_of_int 2) (Num.num_of_int 64);;
let dc_mod x = Num.mod_num x dc_two64;;

let dc_uses (c,a) = filter ((<>) 31) (match c,a with
    "MoveWide",[opc;_;_;d] -> if dc_int opc = 3 then [dc_int d] else []
  | "AddSubImm",[_;_;_;n;_] -> [dc_int n]
  | "AddSubReg",[_;_;m;n;_] -> [dc_int m; dc_int n]
  | "LogicReg",[_;m;n;_] -> [dc_int m; dc_int n]
  | "LogicImm",[_;_;n;_] -> [dc_int n]
  | "ShiftReg",[_;m;n;_] -> [dc_int m; dc_int n]
  | ("Multiply" | "Division"),[m;n;_] -> [dc_int m; dc_int n]
  | "Bitfield",[_;_;_;n;_] -> [dc_int n]
  | ("BranchCond" | "BranchImm" | "BranchReg"),_ -> []
  | "LoadStore",[ld;_;n;t] ->
      dc_int n :: (if ld = `T` then [] else [dc_int t])
  | "LoadStoreReg",[ld;m;n;t] ->
      dc_int m :: dc_int n :: (if ld = `T` then [] else [dc_int t])
  | _ -> failwith ("decompile: not supported: " ^ c));;

let dc_def (c,a) = match c,a with
    ("BranchCond" | "BranchImm" | "BranchReg"),_ -> []
  | ("LoadStore" | "LoadStoreReg"),ld::_ when ld = `F` -> []
  | _ -> filter ((<>) 31) [dc_int (last a)];;

let dc_store (c,a) =
  mem c ["LoadStore"; "LoadStoreReg"] && hd a = `F`;;

(* a (sign-extended) branch offset in instructions *)

let dc_off t =
  let x = dest_numeral t in
  let half = Num.div_num dc_two64 (Num.num_of_int 2) in
  let y = if Num.lt_num x half then x else Num.sub_num x dc_two64 in
  Num.int_of_num (Num.div_num y (Num.num_of_int 4));;

let dc_succs i (c,a) = match c with
    "BranchReg" -> []
  | "BranchImm" -> [i + dc_off (hd a)]
  | "BranchCond" -> [i + dc_off (hd a); i + 1]
  | _ -> [i + 1];;

(* ------------------------------------------------------------------------- *)
(* The analysis: liveness, constants (a numeral or b plus a numeral), loops. *)
(* ------------------------------------------------------------------------- *)

type dc_val = Bot | Cst of Num.num | Base of Num.num | Top;;

let dc_meet x y =
  if x = Bot then y else if y = Bot || x = y then x else Top;;

let dc_eval st (c,a) =
  let get t = let r = dc_int t in if r = 31 then Cst num_0 else st.(r) in
  let add x y = match x,y with
      Cst m,Cst n -> Cst (dc_mod (Num.add_num m n))
    | Base m,Cst n | Cst m,Base n -> Base (dc_mod (Num.add_num m n))
    | Bot,_ | _,Bot -> Bot
    | _ -> Top in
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
    | "AddSubReg",[sub;_;m;n;_] when sub = `F` -> add (get n) (get m)
    | "LogicReg",[opc;m;n;_] when dc_int opc = 1 && dc_int n = 31 -> get m
    | _ -> Top in
  let st' = Array.copy st in
  do_list (fun d -> st'.(d) <- v) (dc_def (c,a)); st';;

type dc_loop =
 {lhead : int; lregion : int list; lstubs : int list;
  lexits : (int * dc_val array) list};;

type dc_code =
 {name : string; k0 : int; ins : (string * term list) array;
  ith : thm array;                       (* ARM_INSTR code k i *)
  lth : thm array;                       (* k < LENGTH code *)
  preds : int list array; live : int list array;
  consts : dc_val array array; loops : (int * dc_loop) list};;

let dc_analyse ins args results =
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
      let out = if fst ins.(i) = "BranchReg" then results
                else unions (map (fun j -> live.(j)) succs.(i)) in
      let l = sort (<) (union (setify (dc_uses ins.(i)))
                         (subtract out (dc_def ins.(i)))) in
      if l <> live.(i) then (live.(i) <- l; changed := true)
    done
  done;
  let consts = Array.make_matrix n 31 Bot in
  for r = 0 to 30 do consts.(0).(r) <- Top done;
  consts.(0).(9) <- Base num_0;
  changed := true;
  while !changed do
    changed := false;
    for i = 0 to n - 1 do
      if exists ((<>) Bot) (Array.to_list consts.(i)) then
      let st = dc_eval consts.(i) ins.(i) in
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
    if fst ins.(i) = "BranchReg" then Some ([],i) else
    if m = 0 || length succs.(i) <> 1 ||
       mem (fst ins.(i)) ["LoadStore"; "LoadStoreReg"] then None else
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
        Array.map2 dc_meet st (dc_eval consts.(p) ins.(p)))
      (Array.make 31 Bot) (intersect preds.(e) inside) in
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

let dc_numth tm = EQT_ELIM (NUM_REDUCE_CONV tm);;
let NMP th = MP th (dc_numth (lhand (concl th)));;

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

let rec dc_cong t =       (* |- (&t == p) (mod &2^64), p over the atoms *)
  let [cadd;csub;cmul] = CONJUNCTS W_CONG in
  let ADD = INTEGER_RULE `!m x x' y y' z:int. (z == x + y) (mod m) ==>
      (x == x') (mod m) ==> (y == y') (mod m) ==> (z == x' + y') (mod m)`
  and SUB = INTEGER_RULE `!m x x' y y' z:int. (z == x - y) (mod m) ==>
      (x == x') (mod m) ==> (y == y') (mod m) ==> (z == x' - y') (mod m)`
  and MUL = INTEGER_RULE `!m x x' y y' z:int. (z == x * y) (mod m) ==>
      (x == x') (mod m) ==> (y == y') (mod m) ==> (z == x' * y') (mod m)` in
  let two rule clause x y =
    MATCH_MP (MATCH_MP (MATCH_MP rule (SPECL [x; y] clause)) (dc_cong x))
             (dc_cong y) in
  match strip_comb t with
    Const("WADD",_),[x;y] -> two ADD cadd x y
  | Const("WSUB",_),[x;y] -> two SUB csub x y
  | Const("WMUL",_),[x;y] when is_numeral y -> two MUL cmul x y
  | _ -> SPECL [mk_comb(`int_of_num`,t); `&18446744073709551616:int`]
           (INTEGER_RULE `!x n:int. (x == x) (mod n)`);;

let dc_wadd = `WADD` and dc_wsub = `WSUB` and dc_wmul = `WMUL`;;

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
  let refl = INTEGER_RULE `!x n:int. (x == x) (mod n)` in
  let m = `&18446744073709551616:int` in
  let ADD = INTEGER_RULE `!m x x' y y':int.
      (x == x') (mod m) ==> (y == y') (mod m) ==> (x + y == x' + y') (mod m)`
  and MUL = INTEGER_RULE `!m x x' y y':int.
      (x == x') (mod m) ==> (y == y') (mod m)
      ==> (x * y == x' * y') (mod m)` in
  let rec cong t =
    match t with
      Comb(Comb(Const("+",_),x),y) ->
        CONV_RULE (RATOR_CONV (LAND_CONV (REWR_CONV INT_OF_NUM_ADD)))
          (MATCH_MP (MATCH_MP ADD (cong x)) (cong y))
    | Comb(Comb(Const("*",_),x),y) ->
        CONV_RULE (RATOR_CONV (LAND_CONV (REWR_CONV INT_OF_NUM_MUL)))
          (MATCH_MP (MATCH_MP MUL (cong x)) (cong y))
    | _ -> if is_numeral t then SPECL [mk_comb(`int_of_num`,t); m] refl
           else dc_cong t in
  let th1 = cong sum and th2 = cong (subst [i,`i:num`] `b + 8 * i`) in
  let poly th = rand (rator (concl th)) in
  let p = poly th1 and q = poly th2 in
  let d = rhs (concl (INT_POLY_CONV (mk_binop `(-):int->int->int` p q))) in
  let k = Num.div_num (dest_intconst d) dc_two64 in
  let eq = INT_ARITH (mk_eq(p,mk_binop `(+):int->int->int` q
             (mk_binop `( * ):int->int->int` m (mk_intconst k)))) in
  let th3 = MATCH_MP (INTEGER_RULE
    `p:int = q + m * k ==> (p == q) (mod m)`) eq in
  MATCH_MP (MATCH_MP (MATCH_MP CONG_NUM th1) th2) th3;;
