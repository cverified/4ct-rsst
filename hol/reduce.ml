(* ========================================================================= *)
(* The reducibility program through ARM_COMPUTE.  The program is the output  *)
(* of tools/cc.py --hol (make builds build/m/NAME.hol for the machine-code   *)
(* variants).  The safety theorem is assumed (it is what the C-level proof   *)
(* is to give), so the result has it as a hypothesis.  Registers as set up   *)
(* by the wrapper: x9 the base of the array, x10 its end (the stack grows    *)
(* down from there).  The program halts with the result in register 0 and    *)
(* the overflow flag a[size] 0 iff everything checks.  For example (from     *)
(* hol/; the theorem is too large to print)                                  *)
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
               (fun _ -> parse_term (line ())) in
  let data = Array.init (int_of_string (line ()))
               (fun _ -> mk_numeral (num_of_string (line ()))) in
  close_in c;
  let base_n = num_of_string base in
  let top = base_n +/ num 8 */ num size in
  let regs = Array.init 11 (fun i ->
    mk_numeral (if i = 9 then base_n else if i = 10 then top else num 0)) in
  let base_tm = mk_numeral base_n and size_tm = mk_small_numeral size in
  let p_tm = cc_mk_list `:minstr` (Array.to_list code) in
  let s_tm = mk_comb(`SOME:num#(num->num)#(num->num)->
                           (num#(num->num)#(num->num))option`,
    mk_pair(`0`, mk_pair(
      mk_comb(`INIT 0 1`, cc_mk_list `:num` (Array.to_list regs)),
      list_mk_comb(`INIT`, [base_tm; `8`;
                            cc_mk_list `:num` (Array.to_list data)])))) in
  let safe = mk_forall(`n:num`, mk_neg(mk_eq(
    list_mk_comb(`RUN`, [p_tm; base_tm; size_tm; `n:num`; s_tm]),
    `NONE:(num#(num->num)#(num->num))option`))) in
  safe, mk_numeral (base_n +/ num 8 */ num flag);;

let cc_compute file =
  let safe,flag = cc_load file "4194304" in
  let t0 = Unix.gettimeofday () in
  let th = ARM_COMPUTE (ASSUME safe) flag `1` in
  let t1 = Unix.gettimeofday () in
  let _,body = strip_exists (concl th) in
  match conjuncts body with
    [_; r; m] -> th, r, m, t1 -. t0
  | _ -> failwith "cc_compute";;
