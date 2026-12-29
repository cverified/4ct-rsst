(* ========================================================================= *)
(* The machine code of the discharging program port/src/cartwheel.c, and the *)
(* functions that say what it computes (by the decompiler, automatic).  The  *)
(* code is build/m/cartwheel.hol, made by make from port/reducecartwheel.c.  *)
(* ========================================================================= *)

needs "reduce.ml";;
needs "decomp.ml";;

let cw_size,cw_flag,cw_code,cw_data = cc_read "../build/m/cartwheel.hol";;

if (cw_size,cw_flag,Array.length cw_code) <> (345536,280000,1107)
then failwith "cartprog.ml: not the code that was verified";;

let cartwheel_code = new_definition
 (mk_eq(`cartwheel_code:num list`,
        cc_mk_list `:num` (Array.to_list cw_code)));;

let cw_prog = dc_program cartwheel_code;;

(* the calls are printed by tools/cartprog.py *)

let cw_decompile name k0 n args frame =
  decompile name (mk_small_numeral cw_size) cw_prog k0 n args frame;;

let halve_sim,halve_defs =
  cw_decompile "cw_halve" 1 23 [0;2;3] None;;

let outlets_sim,outlets_defs =
  cw_decompile "cw_outlets" 24 81 [0;2;3] None;;

let flows_sim,flows_defs =
  cw_decompile "cw_flows" 105 84 [0;2] (Some `2763688`);;

let degrees_sim,degrees_defs =
  cw_decompile "cw_degrees" 189 41 [0;2] None;;

let triangle_sim,triangle_defs =
  cw_decompile "cw_triangle" 230 29 [0;2;3] None;;

let skeleton_sim,skeleton_defs =
  cw_decompile "cw_skeleton" 259 99 [] (Some `2763576`);;

let match_sim,match_defs =
  cw_decompile "cw_match" 358 95 [0;2;3;4] None;;

let entries_sim,entries_defs =
  cw_decompile "cw_entries" 453 43 [0;2;3] (Some `2763464`);;

let search_sim,search_defs =
  cw_decompile "cw_search" 496 64 [] (Some `2763576`);;

let leaf_sim,leaf_defs =
  cw_decompile "cw_leaf" 560 57 [0] (Some `2763688`);;

let bound_sim,bound_defs =
  cw_decompile "cw_bound" 617 96 [0;2;3] (Some `2763848`);;

let charges_sim,charges_defs =
  cw_decompile "cw_charges" 713 127 [0;2;3] (Some `2764016`);;

let symmetry_sim,symmetry_defs =
  cw_decompile "cw_symmetry" 840 101 [0;2;3] None;;

let cases_sim,cases_defs =
  cw_decompile "cw_cases" 941 110 [0] (Some `2764168`);;

let cw_main_sim,cw_main_defs =
  cw_decompile "cw_main" 1051 56 [] (Some `2764288`);;
