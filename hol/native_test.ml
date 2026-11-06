(* ========================================================================= *)
(* Tests of NATIVE_CONV (hol/native.ml): each result is compared with the    *)
(* expected value (given, or computed by HOL Light's computeLib from the     *)
(* same equations), and its hypotheses are checked to be ARM_COMPUTATION,    *)
(* one ARM_CODE_OK and one injectivity statement.  native_test_ok is true    *)
(* iff all tests pass; native_test_failed lists the failures.                *)
(* native_test_again () runs all tests again (for instance with a small     *)
(* native_heap, which makes the garbage collector run often).               *)
(* ========================================================================= *)

needs "native.ml";;

let native_test_failed = ref ([] : string list);;

let native_test_all = ref ([] : (unit -> unit) list);;

let native_record f = native_test_all := f :: !native_test_all; f ();;

let native_test_hyps th =
  match hyp th with
    [_;_;_] ->
      mem `ARM_COMPUTATION` (hyp th) &&
      exists (fun h -> fst (strip_comb (snd (strip_forall h))) =
                       `ARM_CODE_OK`) (hyp th) &&
      exists (fun h -> is_imp (snd (strip_forall h))) (hyp th)
  | _ -> false;;

(* the equations and a reference value: NATIVE_CONV must give tm = v *)

let ncheck name eqs tm v = native_record (fun () ->
  let ok = try
    let th = NATIVE_CONV eqs tm in
    concl th = mk_eq(tm,v) && native_test_hyps th
  with Failure s -> (Printf.printf "%s: %s\n%!" name s; false) in
  if not ok then native_test_failed := name :: !native_test_failed;
  Printf.printf "%s: %s\n%!" name (if ok then "ok" else "FAILED"));;

(* the reference value by computeLib *)

let native_cbv eqs =
  let cs = Compute.bool_compset () in
  Compute.add_thms (eqs @ native_default_eqs @
                    [FST; SND; LET_END_DEF; COND_CLAUSES]) cs;
  List.iter (fun (t,n,c) -> Compute.add_conv (t,n,c) cs)
   [`(+):num->num->num`,2,NUM_ADD_CONV; `(-):num->num->num`,2,NUM_SUB_CONV;
    `( * ):num->num->num`,2,NUM_MULT_CONV;
    `(DIV):num->num->num`,2,NUM_DIV_CONV;
    `(MOD):num->num->num`,2,NUM_MOD_CONV;
    `(EXP):num->num->num`,2,NUM_EXP_CONV;
    `(<):num->num->bool`,2,NUM_LT_CONV; `(<=):num->num->bool`,2,NUM_LE_CONV;
    `(=):num->num->bool`,2,NUM_EQ_CONV; `SUC`,1,NUM_SUC_CONV];
  Compute.CBV_CONV cs;;

let ncheck_cbv name eqs tm =
  let v = try Some (rand (concl (native_cbv eqs tm))) with Failure _ -> None
  in
  match v with
    Some v -> ncheck name eqs tm v
  | None -> native_test_failed := (name ^ " (reference)") ::
              !native_test_failed;
            Printf.printf "%s: no reference value\n%!" name;;

(* NATIVE_CONV must fail *)

let nfail name eqs tm = native_record (fun () ->
  let ok = not (can (NATIVE_CONV eqs) tm) in
  if not ok then native_test_failed := name :: !native_test_failed;
  Printf.printf "%s: %s\n%!" name (if ok then "ok" else "FAILED"));;

(* ------------------------------------------------------------------------- *)
(* Numbers.                                                                  *)
(* ------------------------------------------------------------------------- *)

let fact_def = define
 `fact n = if n < 1 then 1 else n * fact (n - 1)`;;

ncheck "fact 0" [fact_def] `fact 0` `1`;;
ncheck "fact 20" [fact_def] `fact 20` `2432902008176640000`;;
ncheck_cbv "fact 100" [fact_def] `fact 100`;;

(* big results and data (the limbs of big numerals) *)

let native_fact n =
  let rec go k acc = if k > n then acc else go (k + 1) (acc */ num k) in
  go 1 (num 1);;

ncheck "fact 2000" [fact_def] `fact 2000` (mk_numeral (native_fact 2000));;
ncheck "big data" []
  (mk_binop `(DIV)` (mk_numeral (power_num (num 3) (num 5000)))
     (mk_numeral (power_num (num 7) (num 1000))))
  (mk_numeral (quo_num (power_num (num 3) (num 5000))
                 (power_num (num 7) (num 1000))));;

ncheck_cbv "arith" [] `(2 EXP 200 DIV 3 EXP 50, 2 EXP 200 MOD 3 EXP 50,
                        2 EXP 130 - 2 EXP 129, 3 - 5, 2 EXP 64 * 2 EXP 64,
                        (2 EXP 64 + 1) DIV 7, (2 EXP 64 + 1) MOD 7,
                        12345678901234567890123 DIV 1000000007,
                        12345678901234567890123 MOD 1000000007)`;;
ncheck "arith 2" [] `(PRE 0, PRE (2 EXP 70), SUC (2 EXP 64 - 1), 7 DIV 0,
                      7 MOD 0, MIN 3 (2 EXP 70), MAX 3 (2 EXP 70))`
  `(0, 1180591620717411303423, 18446744073709551616, 0, 7, 3,
    1180591620717411303424)`;;
ncheck "compare" [] `((2 EXP 70 < 2 EXP 71), (2 EXP 71 <= 2 EXP 70),
                      (2 EXP 70 = 2 EXP 70), (5 > 2 EXP 63),
                      (2 EXP 63 >= 5), EVEN (2 EXP 70), ODD (2 EXP 70 + 1))`
  `(T, F, T, F, T, T, T)`;;

(* ------------------------------------------------------------------------- *)
(* The benchmarks of the Candle compute paper (small inputs), with the       *)
(* prime test of the HOL4 version (n MOD dvs).                               *)
(* ------------------------------------------------------------------------- *)

let isprime_aux_def = define
 `isprime_aux dvs n =
    if dvs * 2 < n then
      if ~(n MOD dvs = 0) then isprime_aux (dvs + 2) n else F
    else T`;;

let isprime_def = define
 `isprime n =
    if n = 2 then T else if ~(n MOD 2 = 0) then isprime_aux 3 n else F`;;

let primes_upto_def = define
 `primes_upto upto =
    if 1 < upto then
      if isprime upto then CONS upto (primes_upto (upto - 1))
      else primes_upto (upto - 1)
    else []`;;

let primes = [isprime_aux_def; isprime_def; primes_upto_def];;

ncheck "primes_upto 30" primes `primes_upto 30`
  `[29; 23; 19; 17; 13; 11; 7; 5; 3; 2]`;;
ncheck_cbv "primes_upto 200" primes `primes_upto 200`;;

let rev_aux_def = define
 `(rev_aux (sofar:A list) [] = sofar) /\
  (rev_aux sofar (CONS x xs) = rev_aux (CONS x sofar) xs)`;;
let rev_def = define `rev (xs:A list) = rev_aux [] xs`;;
let enum_aux_def = define
 `enum_aux sofar upto =
    if 0 < upto then enum_aux (CONS upto sofar) (upto - 1) else sofar`;;
let enum_def = define `enum upto = enum_aux [] upto`;;
let do_rev_def = define
 `do_rev n (x:A list) =
    if n = 0 then x else let y = rev x in do_rev (n - 1) y`;;
let rev_test_def = define
 `rev_test n m = let l = enum n in do_rev m l`;;

let revs = [rev_aux_def; rev_def; enum_aux_def; enum_def; do_rev_def;
            rev_test_def];;

ncheck "rev_test 5 3" revs `rev_test 5 3` `[5; 4; 3; 2; 1]`;;
ncheck_cbv "rev_test 300 11" revs `rev_test 300 11`;;
ncheck "rev_test 1000 1000" revs `SND (rev_test 1000 1000, 0)` `0`;;

let gol_next_def = define
 `gol_next x1 x2 x3 y1 y2 y3 z1 z2 z3 =
    let m = x1+x2+x3+y1+y3+z1+z2+z3 in
      if y2 = 0:num then (if m = 3 then 1 else 0)
      else (if m = 2 \/ m = 3 then 1 else 0)`;;

(* define does not manage gol_row (the Candle benchmarks use new_axiom);  *)
(* it is primitive recursion on the third argument                        *)

let gol_row_def = new_recursive_definition list_RECURSION
 `(!x1 x2 x3 xs y1 y2 ys z1 z2 zs.
     gol_row x1 x2 (CONS x3 xs) y1 y2 ys z1 z2 zs =
     CONS (gol_next x1 x2 x3 y1 y2 (HD ys) z1 z2 (HD zs))
          (gol_row x2 x3 xs y2 (HD ys) (TL ys) z2 (HD zs) (TL zs))) /\
  (!x1 x2 y1 y2 ys z1 z2 zs.
     gol_row x1 x2 [] y1 y2 ys z1 z2 zs =
     CONS (gol_next x1 x2 0 y1 y2 0 z1 z2 0) [])`;;

let kk_def = define `kk = \x:A y:B. x`;;

let gol_rows_def = define
 `(gol_rows x y (CONS z rest) =
     CONS (gol_row 0 (HD x) (TL x) 0 (HD y) (TL y) 0 (HD z) (TL z))
          (gol_rows y z rest)) /\
  (gol_rows x y [] =
     CONS (gol_row 0 (HD x) (TL x) 0 (HD y) (TL y) 0 0 (MAP (kk 0) (TL y)))
          [])`;;

let gol_step_def = define
 `gol_step (CONS x xs) = gol_rows (MAP (kk 0) x) x xs`;;

let gol_steps_def = define
 `gol_steps s n = if n = 0 then s else gol_steps (gol_step s) (n - 1)`;;

let gol = [gol_next_def; gol_row_def; kk_def; gol_rows_def; gol_step_def;
           gol_steps_def];;

let glider = `[[0;1;0;0;0;0]; [0;0;1;0;0;0]; [1;1;1;0;0;0];
               [0;0;0;0;0;0]; [0;0;0;0;0;0]; [0;0;0;0;0;0]]`;;

ncheck "gol 4" gol (mk_comb(mk_comb(`gol_steps`,glider),`4`))
  `[[0;0;0;0;0;0]; [0;0;1;0;0;0]; [0;0;0;1;0;0];
    [0;1;1;1;0;0]; [0;0;0;0;0;0]; [0;0;0;0;0;0]]`;;
ncheck_cbv "gol 7" gol (mk_comb(mk_comb(`gol_steps`,glider),`7`));;

(* ------------------------------------------------------------------------- *)
(* Datatypes, pairs, options, booleans.                                      *)
(* ------------------------------------------------------------------------- *)

let tree_INDUCT,tree_RECURSION = define_type
  "ntree = Leaf | Node ntree num ntree";;

let insert_def = define
 `(insert x Leaf = Node Leaf x Leaf) /\
  (insert x (Node l y r) =
     if x < y then Node (insert x l) y r
     else if y < x then Node l y (insert x r)
     else Node l y r)`;;

let inorder_def = define
 `(inorder Leaf = []) /\
  (inorder (Node l x r) = APPEND (inorder l) (CONS x (inorder r)))`;;

let build_def = define
 `build l = ITLIST insert l Leaf`;;

let trees = [insert_def; inorder_def; build_def];;

ncheck "tree sort" trees `inorder (build [5; 3; 8; 1; 3; 2 EXP 70; 7])`
  `[1; 3; 5; 7; 8; 1180591620717411303424]`;;
ncheck "tree" trees `build [2; 1; 3]`
  `Node (Node Leaf 1 (Node Leaf 2 Leaf)) 3 Leaf`;;
ncheck "tree eq" trees `((build [2; 1; 3] = build [2; 1; 3; 3]),
                         (build [2; 1; 3] = build [1; 2; 3]))` `(T, F)`;;

let find_def = define
 `(find P [] = NONE) /\
  (find P (CONS h t) = if P h then SOME h else find P t)`;;

ncheck "option" [find_def] `(find EVEN [1; 3; 4; 5], find EVEN [1; 3])`
  `(SOME 4, NONE:num option)`;;
ncheck "pairs" [] `let (a,b) = (3, [T; F]) in (b, a + 1)` `([T; F], 4)`;;
ncheck "lazy" [] `((F /\ HD [] = 1), (T \/ HD [] = 1), (F ==> HD [] = 1),
                   (if 1 = 1 then 5 else HD []))` `(F, T, T, 5)`;;
ncheck "lists" [] `(MEM 3 [1; 2; 3], ALL EVEN [2; 4; 5], EX ODD [2; 4; 5],
                    LENGTH (REPLICATE 5 T), EL 2 [5; 6; 7; 8], LAST [1; 2],
                    REVERSE [1; 2; 3], ([1; 2] = [1; 2]), ([1; 2] = [1]))`
  `(T, F, T, 5, 7, 2, [3; 2; 1], T, F)`;;

(* ------------------------------------------------------------------------- *)
(* Higher-order functions, lambdas, partial application, many arguments.     *)
(* ------------------------------------------------------------------------- *)

ncheck "lambda" [] `let y = 3 in MAP (\x. x * y + 1) [1; 2; 3]` `[4; 7; 10]`;;
ncheck "filter" [] `FILTER (\x. 2 < x) [1; 5; 2; 7]` `[5; 7]`;;
ncheck "itlist" [] `ITLIST (+) [1; 2; 3; 4] 10` `20`;;
ncheck "compose" [] `MAP (SUC o SUC) [1; 2]` `[3; 4]`;;
ncheck "partial" [] `MAP (\f. f 10) (MAP (+) [1; 2])` `[11; 12]`;;
ncheck "constructor" [] `MAP SOME [1; 2]` `[SOME 1; SOME 2]`;;
ncheck "paired lambda" [] `MAP (\(x,y). x * y) [1,2; 3,4]` `[2; 12]`;;

let many_def = define
 `many a b c d e f g = a + 2 * b + 3 * c + 4 * d + 5 * e + 6 * f + 7 * g`;;
let many2_def = define
 `many2 a b c d e f g =
    if a = 0 then many a b c d e f g else many2 (a - 1) b c d e f (g + 1)`;;

ncheck "many arguments" [many_def; many2_def] `many2 3 1 1 1 1 1 1`
  `48`;;
ncheck "many partial" [many_def] `MAP (many 1 1 1 1 1 1) [0; 1]`
  `[21; 28]`;;

(* code equations that are theorems, not definitions (mutual recursion) *)

let ev_def = new_definition `ev n <=> EVEN n`;;
let od_def = new_definition `od n <=> ODD n`;;
let ev_od = prove
 (`(ev 0 <=> T) /\ (!n. ev (SUC n) <=> od n) /\
   (od 0 <=> F) /\ (!n. od (SUC n) <=> ev n)`,
  REWRITE_TAC[ev_def; od_def; EVEN; ODD; NOT_EVEN; NOT_ODD]);;

ncheck "mutual" [ev_od] `(ev 10, od 7, ev 7)` `(T, T, F)`;;
ncheck "string" [] `(("ab" = "ab"), ("ab" = "ba"), LENGTH "hello")`
  `(T, F, 5)`;;

(* case constants (compiled to matches, the branches lazily), constants   *)
(* without arguments (evaluated once), a nested datatype                   *)

let ncase_list_def = define
 `(ncase_list (n:B) c [] = n) /\
  (ncase_list n c (CONS (h:A) t) = (c h t :B))`;;

let ncase_opt_def = define
 `(ncase_opt (n:B) c NONE = n) /\ (ncase_opt n c (SOME (x:A)) = (c x :B))`;;

new_constant("nlsum",`:num list->num`);;

let nlsum_def = prove
 (`!l. nlsum l = ncase_list 0 (\h t. h + nlsum t) l`,CHEAT_TAC);;

ncheck "case" [ncase_list_def; nlsum_def] `nlsum [1; 2; 3; 4]` `10`;;
ncheck "case lazy" [ncase_list_def]
  `(ncase_list 1 (\h t. HD ([]:num list)) ([]:num list),
    ncase_list (HD ([]:num list)) (\h t. h + 1) [5])` `(1, 6)`;;
ncheck "case option" [ncase_opt_def]
  `MAP (\x. ncase_opt 0 (\y. y * 2) x) [NONE; SOME 3; SOME 5]` `[0; 6; 10]`;;
ncheck "case partial" [ncase_opt_def]
  `MAP (ncase_opt 0 SUC) [NONE; SOME 3]` `[0; 4]`;;

let ntab_def = new_definition `ntab = MAP (\i. i * i) [1; 2; 3; 4]`;;
let ntabsum_def = define
 `ntabsum n = if n = 0 then 0 else ITLIST (+) ntab 0 + ntabsum (n - 1)`;;

ncheck "constant" [ntab_def; ntabsum_def] `ntabsum 50` `1500`;;

let ntrie_INDUCT,ntrie_RECURSION = define_type
 "ntrie = NTrie (num option) ((num # ntrie) list)";;

new_constant("nlook",`:ntrie->num list->num option`);;
new_constant("nlookl",`:(num#ntrie)list->num->num list->num option`);;

let nlook_def = prove
 (`(nlook (NTrie v ps) [] = v) /\
  (nlook (NTrie v ps) (CONS k ks) = nlookl ps k ks) /\
  (nlookl [] k ks = NONE) /\
  (nlookl (CONS (k',t) ps) k ks =
     if k = k' then nlook t ks else nlookl ps k ks)`,
  CHEAT_TAC);;

ncheck "nested" [nlook_def]
  `nlook (NTrie NONE [1,NTrie (SOME 5) []; 2,NTrie NONE [3,NTrie (SOME 7) []]])
     [2; 3]` `SOME 7`;;

(* ------------------------------------------------------------------------- *)
(* Failures and sharing.                                                     *)
(* ------------------------------------------------------------------------- *)

nfail "hd []" [] `HD ([]:num list)`;;
nfail "function equality" [] `MEM (\x:num. x) [\x. x + 0]`;;
nfail "no equations" [] `fact 3`;;
nfail "free variable" [fact_def] `fact n`;;

let native_test_ok = !native_test_failed = [];;

let native_test_again () =
  native_test_failed := [];
  List.iter (fun f -> f ()) (rev !native_test_all);
  !native_test_failed = [];;
