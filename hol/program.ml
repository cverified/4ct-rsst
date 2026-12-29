(* ========================================================================= *)
(* The machine code of the reducibility program port/src/verified.c, and the *)
(* functions that say what it computes (by the decompiler, automatic).  The  *)
(* code is build/m/verified.hol, made by make from port/reduceverified.c.    *)
(* ========================================================================= *)

needs "reduce.ml";;
needs "decomp.ml";;

let vf_size,vf_flag,vf_code,vf_data = cc_read "../build/m/verified.hol";;

if (vf_size,vf_flag,Array.length vf_code) <> (32065536,32000000,658)
then failwith "program.ml: not the code that was verified";;

let verified_code = new_definition
 (mk_eq(`verified_code:num list`,cc_mk_list `:num` (Array.to_list vf_code)));;

let vf_prog = dc_program verified_code;;

(* where the functions are: the first instruction and how many               *)

let vf_decompile name k0 n args frame =
  decompile name (mk_small_numeral vf_size) vf_prog k0 n args frame;;

let emit_sim,emit_defs = vf_decompile "emit" 1 91 [0;2;3;4] None;;

let matchings_sim,matchings_defs =
  vf_decompile "matchings" 92 83 [0] (Some `256524120`);;

let colourings_sim,colourings_defs =
  vf_decompile "colourings" 175 121 [0;2;3;4] None;;

let stillreal_sim,stillreal_defs =
  vf_decompile "stillreal" 296 130 [0;2;3] None;;

let filter_sim,filter_defs =
  vf_decompile "filter" 426 47 [0] (Some `256524120`);;

let update_sim,update_defs = vf_decompile "update" 473 27 [0] None;;

let main_sim,main_defs = vf_decompile "main" 500 151 [] (Some `256524288`);;
