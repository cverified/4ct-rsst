(* ========================================================================= *)
(* The reducibility program through ARM_COMPUTE.  The program is the output *)
(* of tools/cc.py --hol (make builds build/m/NAME.hol for the machine-code  *)
(* variants): AArch64 code words and the initial data.  The safety theorem  *)
(* is assumed (it is what the C-level proof is to give), so the result has  *)
(* it as a hypothesis.  Registers as set up by the wrapper: x9 the base of  *)
(* the array, x10 its end (the stack grows down from there).  The program   *)
(* halts with the result in x0 and the overflow flag a[size] 0 iff          *)
(* everything checks.  For example (from hol/; the theorem is too large to  *)
(* print)                                                                    *)
(*                                                                           *)
(*   let th,r,m,t = cc_compute "../build/m/sweeppacked.hol" in r,m,t;;       *)
(* ========================================================================= *)

needs "arm_machine.ml";;

let cc_mk_list ty tms =
  List.fold_left (fun t h -> mk_cons h t) (mk_list([],ty)) (List.rev tms);;

let cc_load file base =
  let c = open_in file in
  let line () = input_line c in
  let size = int_of_string (line ()) in
  let flag = int_of_string (line ()) in
  let code = Array.init (int_of_string (line ()))
               (fun _ -> mk_numeral (num_of_string (line ()))) in
  let data = Array.init (int_of_string (line ()))
               (fun _ -> mk_numeral (num_of_string (line ()))) in
  close_in c;
  let b = num_of_string base in
  let top = b +/ num 8 */ num size in
  let cn = (quo_num (top +/ num 65535) (num 65536) +/ num 1) */ num 65536 in
  let regs = cc_mk_list `:num#num`
    [mk_pair(`9`,mk_numeral b); mk_pair(`10`,mk_numeral top)] in
  let safe = subst
    [cc_mk_list `:num` (Array.to_list code),`code:num list`;
     mk_numeral cn,`c:num`; regs,`regs:(num#num)list`;
     cc_mk_list `:num` (Array.to_list data),`data:num list`;
     mk_numeral b,`b:num`; mk_small_numeral size,`size:num`]
    `!s s'. ARM_INITIAL code c regs data b size s /\
            ARM_STEPS code c b size s s'
            ==> ARM_HALTED code c s' \/ ?s''. ARM_STEP code c b size s' s''` in
  safe, mk_numeral (b +/ num 8 */ num flag);;

let cc_compute file =
  let safe,flag = cc_load file "4194304" in
  let t0 = Unix.gettimeofday () in
  let th = ARM_COMPUTE (ASSUME safe) `[0]` flag `1` in
  let t1 = Unix.gettimeofday () in
  let _,body = strip_exists (concl th) in
  match conjuncts body with
    [_; _; _; r; m] -> th, r, m, t1 -. t0
  | _ -> failwith "cc_compute";;
