(* ========================================================================= *)
(* The reducibility program through ARM_COMPUTE.  The program is the output  *)
(* of tools/cc.py --hol (make builds build/m/NAME.hol for the machine-code   *)
(* variants): AArch64 code words and the initial data.  The safety theorem   *)
(* is assumed (it is what the C-level proof is to give), so the result has   *)
(* it as a hypothesis.  Registers as set up by the wrapper: x9 the base of   *)
(* the array, x10 its end (the stack grows down from there).  The program    *)
(* halts with the result in x0 and the overflow flag a[size] 0 iff           *)
(* everything checks.  The flag is the count of the output block of the      *)
(* rule, so a normal halt gives ARM_MEM s' (b + 8 * flag) = LENGTH [] (no    *)
(* words after it).  For example (from hol/; the theorem is too large to     *)
(* print)                                                                    *)
(*                                                                           *)
(*   let th,r,m,t = cc_compute "../build/m/sweeppacked.hol" in r,m,t;;       *)
(*                                                                           *)
(* cc_undecoded gives the code words that the decoder of the subset rejects  *)
(* (none for the output of cc.py).                                           *)
(* ========================================================================= *)

needs "arm_tools.ml";;

let cc_mk_list ty tms =
  List.fold_left (fun t h -> mk_cons h t) (mk_list([],ty)) (List.rev tms);;

let cc_read file =
  let c = open_in file in
  let line () = input_line c in
  let size = int_of_string (line ()) in
  let flag = int_of_string (line ()) in
  let code = Array.init (int_of_string (line ()))
               (fun _ -> mk_numeral (num_of_string (line ()))) in
  let data = Array.init (int_of_string (line ()))
               (fun _ -> mk_numeral (num_of_string (line ()))) in
  close_in c;
  size,flag,code,data;;

let cc_undecoded file =
  let _,_,code,_ = cc_read file in
  filter (fun w -> rhs (concl (ARM_EVAL_CONV (mk_comb(`ARM_DECODE`,w)))) =
                   `NONE:ainstr option`)
    (setify (Array.to_list code));;

let cc_load file =
  let size,flag,code,data = cc_read file in
  let size_tm = mk_small_numeral size in
  let regs = cc_mk_list `:num#num`
    [`9,(b:num)`; mk_pair(`10`,mk_binop `(+)` `b:num`
                           (mk_binop `( * )` `8` size_tm))] in
  let safe = subst
    [cc_mk_list `:num` (Array.to_list code),`code:num list`;
     regs,`regs:(num#num)list`;
     cc_mk_list `:num` (Array.to_list data),`data:num list`;
     size_tm,`size:num`]
    `ARM_PLACE code size c b ==>
     !s s'. ARM_INITIAL code c regs data b size s /\
            ARM_STEPS code c b size s s'
            ==> ARM_HALTED code c s' \/ ?s''. ARM_STEP code c b size s' s''` in
  list_mk_forall([`c:num`; `b:num`],safe),
  mk_binop `(+)` `b:num` (mk_binop `( * )` `8` (mk_small_numeral flag));;

(* the rule with the count a[k] and the words after it requested instead of
   the flag (for zeta/zeta.c: k = 8, giving the m + 1 words [e; bit 0; ...]) *)

let cc_compute_words file k =
  let safe,_ = cc_load file in
  ARM_COMPUTE (ASSUME safe) `[0]`
    (mk_binop `(+)` `b:num` (mk_binop `( * )` `8` (mk_small_numeral k)));;

let cc_compute file =
  let safe,flag = cc_load file in
  let t0 = Unix.gettimeofday () in
  let th = ARM_COMPUTE (ASSUME safe) `[0]` flag in
  let t1 = Unix.gettimeofday () in
  let _,body = strip_exists (concl th) in
  match conjuncts body with
    [_; _; _; r; m; _] -> th, r, m, t1 -. t0
  | _ -> failwith "cc_compute";;
