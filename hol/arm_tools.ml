(* ========================================================================= *)
(* Tools for the simple ARM semantics (untrusted): evaluation with HOL       *)
(* Light's computeLib (call by value, lazy conditionals), and assembling     *)
(* AArch64 code with GNU as to a list of instruction words.                  *)
(* ========================================================================= *)

needs "arm_machine.ml";;

let arm_cs =
  let cs = Compute.bool_compset () in
  let el = prove
   (`!n h t:A list. EL n (CONS h t) = if n = 0 then h else EL (n - 1) t`,
    INDUCT_TAC THEN REWRITE_TAC[EL; HD; TL; NOT_SUC; SUC_SUB1])
  and bits = prove
   (`!f k x y. ARM_BITS f k x y =
      if k = 0 then 0
      else 2 * ARM_BITS f (k - 1) (x DIV 2) (y DIV 2) +
           (if f (ODD x) (ODD y) then 1 else 0)`,
    GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[arm_def "ARM_BITS"; NOT_SUC; SUC_SUB1])
  and rep = prove
   (`!e x k. ARM_REP e x k =
      if k = 0 then 0 else x + 2 EXP e * ARM_REP e x (k - 1)`,
    GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN
    REWRITE_TAC[arm_def "ARM_REP"; NOT_SUC; SUC_SUB1]) in
  Compute.add_thms
    ([el; bits; rep; FST; SND; LENGTH; HD; TL; LET_END_DEF] @
     filter (fun th -> not (mem (fst (dest_const (fst (strip_comb
               (lhs (snd (strip_forall (concl th))))))))
               ["ARM_BITS"; "ARM_REP"]))
       (flat (map CONJUNCTS machine_defs))) cs;
  List.iter (fun (t,n,c) -> Compute.add_conv (t,n,c) cs)
   [`(+):num->num->num`,2,NUM_ADD_CONV; `(-):num->num->num`,2,NUM_SUB_CONV;
    `( * ):num->num->num`,2,NUM_MULT_CONV;
    `(DIV):num->num->num`,2,NUM_DIV_CONV;
    `(MOD):num->num->num`,2,NUM_MOD_CONV;
    `(EXP):num->num->num`,2,NUM_EXP_CONV;
    `(<):num->num->bool`,2,NUM_LT_CONV; `(<=):num->num->bool`,2,NUM_LE_CONV;
    `(=):num->num->bool`,2,NUM_EQ_CONV; `ODD`,1,NUM_ODD_CONV;
    `SUC`,1,NUM_SUC_CONV];
  cs;;

let ARM_EVAL_CONV = Compute.CBV_CONV arm_cs;;

(* the instruction words of AArch64 assembly text (through as and objcopy)   *)

let arm_assemble text =
  let p = Filename.temp_file "asm" "" in
  let files = [p; p ^ ".s"; p ^ ".o"; p ^ ".bin"] in
  let clean () = List.iter (fun f -> try Sys.remove f with Sys_error _ -> ())
                   files in
  let c = open_out (p ^ ".s") in
  output_string c text; close_out c;
  let q = Filename.quote in
  if Sys.command (Printf.sprintf
       "as -o %s %s && objcopy -O binary -j .text %s %s"
       (q (p ^ ".o")) (q (p ^ ".s")) (q (p ^ ".o")) (q (p ^ ".bin"))) <> 0
  then (clean (); failwith "arm_assemble");
  let c = open_in_bin (p ^ ".bin") in
  let s = really_input_string c (in_channel_length c) in
  close_in c; clean ();
  List.init (String.length s / 4) (fun i ->
    Int32.to_int (String.get_int32_le s (4 * i)) land 0xFFFFFFFF);;
