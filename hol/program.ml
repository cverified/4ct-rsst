(* ========================================================================= *)
(* The machine code of the reducibility program port/src/verified.c, and the *)
(* functions that say what it computes (by the decompiler, automatic).  The  *)
(* code is build/m/verified.hol, made by make from port/reduceverified.c.    *)
(* ========================================================================= *)

needs "reduce.ml";;
needs "decomp.ml";;

let vf_size,vf_flag,vf_code,vf_data = cc_read "../build/m/verified.hol";;

if (vf_size,vf_flag,Array.length vf_code) <> (35065536,35000000,786)
then failwith "program.ml: not the code that was verified";;

let verified_code = new_definition
 (mk_eq(`verified_code:num list`,cc_mk_list `:num` (Array.to_list vf_code)));;

let vf_prog = dc_program verified_code;;

(* where the functions are: the first instruction and how many (check is the *)
(* one that is written by hand, machine/aarch64/check.s)                     *)

let vf_decompile name k0 n args frame =
  decompile name (mk_small_numeral vf_size) vf_prog k0 n args frame;;

let emit_sim,emit_defs =
  vf_decompile "emit" 1 91 [0;2;3;4] None;;

let matchings_sim,matchings_defs =
  vf_decompile "matchings" 92 83 [0] (Some `280524136`);;

let copy_sim,copy_defs =
  vf_decompile "copy" 175 11 [0;2;3] None;;

let codes_sim,codes_defs =
  vf_decompile "codes" 186 31 [0] None;;

let addup_sim,addup_defs =
  vf_decompile "addup" 217 50 [0] (Some `280524024`);;

let count_sim,count_defs =
  vf_decompile "count" 267 69 [0;2] (Some `280524136`);;

dc_pointers := true;;

let check_sim,check_defs = vf_decompile "check" 336 40 [0] None;;

dc_pointers := false;;

let kill_sim,kill_defs =
  vf_decompile "kill" 376 62 [0] (Some `280523912`);;

let sweep_sim,sweep_defs =
  vf_decompile "sweep" 438 35 [0] (Some `280524024`);;

let reduce_sim,reduce_defs =
  vf_decompile "reduce" 473 24 [0] (Some `280524136`);;

let colourings_sim,colourings_defs =
  vf_decompile "colourings" 497 116 [0;2;3;4] None;;

let main_sim,main_defs =
  vf_decompile "main" 613 173 [] (Some `280524288`);;
