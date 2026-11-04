(* ========================================================================= *)
(* Test of ARM_COMPUTE: a program with every instruction and every way of    *)
(* encoding immediates and offsets, run by the rule (with the safety         *)
(* theorem assumed) and evaluated in the logic step by step; the registers   *)
(* and the memory must agree, with and without a free scratch register.      *)
(* ========================================================================= *)

needs "example.ml";;

let test_base = `65536` and test_size = `8`;;

(* the program, built from strings; a target "+n" is the index of the        *)
(* instruction plus n                                                        *)

let test_code =
  let big = "1311768467463790320" in
  let m1 = "18446744073709551615" and m2 = "18446744073709551614"
  and m3 = "18446744073709551613" and m5 = "18446744073709551611"
  and m256 = "18446744073709551360" and m4096 = "18446744073709547520" in
  let cmp c s a = ["JumpCmp " ^ c ^ " " ^ s ^ " (" ^ a ^ ") +2";
                   "Add 8 (Imm 1)"; "Lsl 8 (Imm 1)"] in
  ["Const 2 " ^ big; "Mov 3 2";
   "Add 3 (Imm 4095)"; "Add 3 (Imm 20480)"; "Add 3 (Imm " ^ m1 ^ ")";
   "Add 3 (Imm " ^ m4096 ^ ")"; "Add 3 (Imm 123456789)";
   "Sub 3 (Imm 7)"; "Sub 3 (Imm " ^ m2 ^ ")"; "Sub 3 (Imm 99999999)";
   "Sub 3 (Reg 2)"; "Store 3 0 0";
   "And 2 (Imm 65280)"; "Or 2 (Imm 74565)"; "Xor 2 (Reg 3)";
   "Store 2 0 8";
   "Const 1 4"; "Mov 4 3"; "Lsl 4 (Reg 1)"; "Lsr 3 (Imm 3)";
   "Lsl 4 (Imm 31)"; "Lsr 2 (Reg 1)"; "Store 4 0 16"; "Store 3 0 24";
   "Load 5 0 24"; "Add 0 (Imm 296)"; "Load 6 0 " ^ m256;
   "Sub 0 (Imm 296)"; "Const 7 65436"; "Store 2 7 140";
   "Const 7 1"; "Store 5 7 65543"; "Load 7 7 65551";
   "Const 9 5"; "Const 10 " ^ m3; "Const 5 3"] @
  cmp "Equal" "5" "Imm 3" @ cmp "NotEqual" "5" "Imm 3" @
  cmp "Lower" "5" ("Imm " ^ m5) @ cmp "NotLower" "10" ("Imm " ^ m5) @
  cmp "Lower" "5" "Reg 9" @ cmp "NotLower" "9" "Reg 5" @
  cmp "Equal" "10" ("Imm " ^ m3) @ cmp "Lower" "9" "Imm 4096" @
  cmp "Test" "5" "Imm 2" @ cmp "NotTest" "5" "Imm 5" @
  cmp "Test" "10" "Imm 12345" @ cmp "NotTest" "9" "Reg 5" @
  cmp "Lower" "5" "Imm 1000000" @
  ["JumpCmp Equal 5 (Imm 4) 1000";
   "Loc 0 +3"; "JumpReg 0"; "Add 8 (Imm 1000)";
   "Const 0 65536"; "Loc 11 +3"; "JumpReg 11"; "Add 8 (Imm 1000)";
   "Store 8 0 32"; "Jump +2"; "Add 8 (Imm 1000)"; "Store 8 0 48"];;

(* the same with an unreachable block mentioning all registers, so that      *)
(* the rule has no free scratch register                                     *)

let test_code_full =
  "Jump +20" :: map (fun i -> Printf.sprintf "Mov %d %d" i i) (12--30) @
  test_code;;

let test_mk_prog code =
  let rel i s =
    match String.index_opt s '+' with
      None -> s
    | Some j -> String.sub s 0 j ^
                string_of_int (i + int_of_string
                  (String.sub s (j + 1) (String.length s - j - 1))) in
  let tms = map parse_term
    (List.mapi (fun i s -> rel i s) code) in
  mk_list(tms,`:minstr`);;

let test_prog = test_mk_prog test_code;;

let test_regs = `[65536; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0; 0]`;;

let test_start = mk_comb(`SOME:num#(num->num)#(num->num)->
                                (num#(num->num)#(num->num))option`,
  mk_pair(`0`, mk_pair(mk_comb(`INIT 0 1`, test_regs),
                       mk_comb(`INIT 65536 8`, `[] : num list`))));;

(* evaluation in the logic, one STEP at a time; the registers and memory     *)

let test_logic prog =
  let len = length (dest_list prog) in
  let rec go s k =
    if k > 1000 then failwith "test_logic: no halt" else
    let th = EVAL_CONV (list_mk_comb(`STEP`,
                          [prog; test_base; test_size; s])) in
    let s' = rhs (concl th) in
    let pc = dest_small_numeral (fst (dest_pair (rand s'))) in
    if pc = len then s' else go s' (k + 1) in
  let r,m = dest_pair (snd (dest_pair (rand (go test_start 0)))) in
  rhs (concl (EVAL_CONV (list_mk_comb(`READ`,[r; `0`; `1`; `12`])))),
  rhs (concl (EVAL_CONV (list_mk_comb(`READ`,[m; `65536`; `8`; `8`]))));;

let test_rule test_prog =
  let safe = mk_forall(`n:num`, mk_neg(mk_eq(list_mk_comb(`RUN`,
    [test_prog; test_base; test_size; `n:num`; test_start]),
    `NONE:(num#(num->num)#(num->num))option`))) in
  let th = ARM_COMPUTE (ASSUME safe) `65536` `8` in
  let _,body = strip_exists (concl th) in
  match conjuncts body with
    [_; r; m] -> rhs r, rhs m
  | _ -> failwith "test_rule";;

let test_ok =
  let full = test_mk_prog test_code_full in
  test_logic test_prog = test_rule test_prog &&
  test_logic full = test_rule full;;
