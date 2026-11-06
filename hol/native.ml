(* ========================================================================= *)
(* Evaluation by native code (like Isabelle's code generation, with the      *)
(* low-level rule as the only oracle).  NATIVE_CONV eqs tm, for a closed     *)
(* term tm, gives                                                            *)
(*                                                                           *)
(*   ARM_COMPUTATION, !x1 ... xn. ARM_CODE_OK code size inp (enc t0),        *)
(*   !x y. SER (enc x) = SER (enc y) ==> x = y  |-  tm = v                   *)
(*                                                                           *)
(* with v a value (numerals, T and F, pairs, constructors of datatypes), x1, *)
(* ..., xn the data of tm (its maximal value subterms, the input of the      *)
(* program) and t0 the term with the data abstracted: tm and tm' that differ *)
(* only in their data share one compiled program (cached).  The equations    *)
(* eqs (theorems f p1 ... pn = rhs, the pi patterns: variables, numerals,    *)
(* SUC p, pairs, constructors) are compiled by an untrusted compiler,        *)
(* through the C subset and tools/cc.py, to a program in the instruction     *)
(* subset, which ARM_COMPUTE runs; everything else in the result is proved   *)
(* by kernel inferences at each call.  The hypotheses other than             *)
(* ARM_COMPUTATION are the theorems that are to be proved once (later):      *)
(* ARM_CODE_OK (per program: the code computes t0 from the data, for every   *)
(* value of the data) and the injectivity of SER after the encoder of the    *)
(* result type.                                                              *)
(*                                                                           *)
(* Values are encoded in the type cv (numbers and pairs, as Candle's and     *)
(* HOL4's cv); a datatype constructor with index k is Cnum k without         *)
(* arguments, Cpair (Cnum k) a with one, Cpair (Cnum k) (Cpair a1 (... an))  *)
(* with more.  SER serializes a cv into words (prefix form: 2L and the L     *)
(* limbs for a number, 1 for a pair).                                        *)
(* ========================================================================= *)

needs "arm_tools.ml";;

(* ------------------------------------------------------------------------- *)
(* The HOL side: cv, SER, the encoders, what a program is to satisfy.        *)
(* ------------------------------------------------------------------------- *)

let cv_INDUCT,cv_RECURSION = define_type "cv = Cnum num | Cpair cv cv";;

let LIMBS = define
 `LIMBS n = if n = 0 then []
            else CONS (n MOD 18446744073709551616)
                      (LIMBS (n DIV 18446744073709551616))`;;

let SERA = new_recursive_definition cv_RECURSION
 `(!n acc. SERA (Cnum n) acc =
     CONS (2 * LENGTH (LIMBS n)) (APPEND (LIMBS n) acc)) /\
  (!x y acc. SERA (Cpair x y) acc = CONS 1 (SERA x (SERA y acc)))`;;

let SER = new_definition `SER v = SERA v []`;;

let cv_of_num = new_definition `cv_of_num n = Cnum n`;;

let cv_of_bool = new_definition `cv_of_bool b = Cnum (if b then 1 else 0)`;;

let CV_OF_BOOL_T = prove
 (`cv_of_bool T = Cnum 1`, REWRITE_TAC[cv_of_bool]);;

let CV_OF_BOOL_F = prove
 (`cv_of_bool F = Cnum 0`, REWRITE_TAC[cv_of_bool]);;

let cv_of_prod = new_definition
 `cv_of_prod (f:A->cv) (g:B->cv) p = Cpair (f (FST p)) (g (SND p))`;;

let CV_OF_PROD = prove
 (`!f:A->cv g:B->cv x y. cv_of_prod f g (x,y) = Cpair (f x) (g y)`,
  REWRITE_TAC[cv_of_prod]);;

let ARM_SAFE = new_definition
 `ARM_SAFE code size data <=>
    !c b. ARM_PLACE code size c b ==>
      !s s'. ARM_INITIAL code c [9,b; 10,b + 8 * size] data b size s /\
             ARM_STEPS code c b size s s'
             ==> ARM_HALTED code c s' \/ ?s''. ARM_STEP code c b size s' s''`;;

let ARM_CORRECT = new_definition
 `ARM_CORRECT code size data out <=>
    !c b s s'. ARM_PLACE code size c b /\
      ARM_INITIAL code c [9,b; 10,b + 8 * size] data b size s /\
      ARM_STEPS code c b size s s' /\ ARM_HALTED code c s' /\
      ARM_REG s' 0 = 0
      ==> ARM_MEM s' b = LENGTH out /\ ARM_WORDS s' (b + 8) out`;;

let ARM_CODE_OK = new_definition
 `ARM_CODE_OK code size inp outp <=>
    ARM_SAFE code size (SER inp) /\
    ARM_CORRECT code size (SER inp) (SER outp)`;;

let ARM_WORDS_EQ = prove
 (`!s a l l'. ARM_MEM s a = LENGTH l /\ ARM_WORDS s (a + 8) l /\
              ARM_MEM s a = LENGTH l' /\ ARM_WORDS s (a + 8) l' ==> l = l'`,
  let words = arm_def "ARM_WORDS" in
  let lemma = prove
   (`!s l l' a. LENGTH l = LENGTH l' /\ ARM_WORDS s a l /\
                ARM_WORDS s a l' ==> l = l'`,
    GEN_TAC THEN LIST_INDUCT_TAC THEN LIST_INDUCT_TAC THEN
    REWRITE_TAC[LENGTH; NOT_SUC; SUC_INJ; words; CONS_11] THEN
    ASM_MESON_TAC[]) in
  MESON_TAC[lemma]);;

(* what a normal halt of a correct program gives (the glue applies it with  *)
(* one MP, which avoids traversing the code in the hypotheses)             *)

let NATIVE_RESULT = prove
 (`!code size data out c b w.
     (?s s'. ARM_INITIAL code c [9,b; 10,b + 8 * size] data b size s /\
             ARM_STEPS code c b size s s' /\ ARM_HALTED code c s' /\
             ARM_REGS s' [0,0] /\ ARM_MEM s' b = LENGTH w /\
             ARM_WORDS s' (b + 8) w) /\
     ARM_PLACE code size c b /\
     ARM_CORRECT code size data out
     ==> out = w`,
  REWRITE_TAC[ARM_CORRECT; arm_def "ARM_REGS"] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM (MP_TAC o SPECL [`c:num`; `b:num`; `s:astate`;
                                 `s':astate`]) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ARM_WORDS_EQ]);;

let native_result = SPEC_ALL NATIVE_RESULT;;

let native_result_vars = fst (strip_forall (concl NATIVE_RESULT));;

(* ------------------------------------------------------------------------- *)
(* Datatypes: the constructors (index, arity) and the encoders cv_of_T,      *)
(* defined when first needed.                                                *)
(* ------------------------------------------------------------------------- *)

(* the constructors of a datatype in the order of its definition, from the   *)
(* recursion theorem: (generic constant, argument types)                     *)

(* the constructors of the type of the first clause (for a nested type the *)
(* recursion theorem also has clauses for the types it is nested in)      *)

let native_constructors_of rth =
  let _,body = strip_forall (concl rth) in
  let _,eqs = strip_exists body in
  let cs = map (fun eq ->
         let c = fst (strip_comb (rand (lhs (snd (strip_forall eq))))) in
         c, fst (splitlist dest_fun_ty (type_of c)))
      (conjuncts eqs) in
  let tyname c = fst (dest_type (snd (splitlist dest_fun_ty (type_of c)))) in
  let t = tyname (fst (hd cs)) in
  filter (fun (c,_) -> tyname c = t) cs;;

let native_datatypes () =
  map (fun (s,(_,rth)) ->
         let cs = native_constructors_of rth in
         let tyname = fst (dest_type (snd (splitlist dest_fun_ty
                        (type_of (fst (hd cs)))))) in
         tyname,(cs,rth))
      (!the_inductive_types);;

(* constructor name -> (index, arity, generic constant) *)

let native_constructor_table () =
  flat (map (fun (_,(cs,_)) ->
              let rec go k l = match l with
                  [] -> []
                | (c,tys)::t -> (fst (dest_const c),(k,length tys,c))
                                :: go (k + 1) t in
              go 0 cs)
           (native_datatypes ()));;

(* the encoders: type name -> (constant, clauses by constructor name) *)

let native_encoders = ref ([] : (string * (term * (string * thm) list)) list);;

let rec native_enc ty =
  match ty with
    Tyapp("num",[]) -> `cv_of_num`
  | Tyapp("bool",[]) -> `cv_of_bool`
  | Tyapp("prod",[a;b]) ->
      mk_icomb(mk_icomb(mk_const("cv_of_prod",[]),native_enc a),native_enc b)
  | Tyapp("fun",_) -> failwith "native_enc: function type"
  | Tyapp(name,args) ->
      let c = fst (native_encoder name) in
      itlist (fun a f -> mk_icomb(f,a)) (rev (map native_enc args)) c
  | _ -> failwith "native_enc: type variable"

and native_encoder name =
  try assoc name !native_encoders with Failure _ ->
  let cs,rth = try assoc name (native_datatypes ())
               with Failure _ ->
                 failwith ("native_enc: no datatype " ^ name) in
  let res = snd (splitlist dest_fun_ty (type_of (fst (hd cs)))) in
  let tvs = snd (dest_type res) in
  if not (forall is_vartype tvs) then failwith "native_enc: datatype" else
  let fs = map (fun tv -> mk_var("f" ^ dest_vartype tv,
                                 mk_fun_ty tv `:cv`)) tvs in
  let ety = itlist (fun f t -> mk_fun_ty (type_of f) t) fs
              (mk_fun_ty res `:cv`) in
  let e = list_mk_comb(mk_var("cv_of_" ^ name,ety),fs) in
  let cnum k = mk_comb(`Cnum`,mk_small_numeral k) in
  let cpair x y = mk_comb(mk_comb(`Cpair`,x),y) in
  let rec enc_arg ty =
    if ty = res then e
    else if mem ty tvs then assoc ty (zip tvs fs)
    else if occurs_in res ty then failwith "native_enc: nested datatype"
    else match ty with
        Tyapp("prod",[a;b]) ->
          mk_icomb(mk_icomb(mk_const("cv_of_prod",[]),enc_arg a),enc_arg b)
      | Tyapp(n,args) when n <> "num" && n <> "bool" && args <> [] ->
          let c = fst (native_encoder n) in
          itlist (fun a f -> mk_icomb(f,a)) (rev (map enc_arg args)) c
      | _ -> native_enc ty
  and occurs_in r ty = ty = r ||
    (match ty with Tyapp(_,args) -> exists (occurs_in r) args | _ -> false) in
  let clause k (c,tys) =
    let xs = map (fun (i,ty) -> mk_var("x" ^ string_of_int i,ty))
               (zip (1--length tys) tys) in
    let l = mk_comb(e,list_mk_comb(c,xs)) in
    let args = map (fun x -> mk_comb(enc_arg (type_of x),x)) xs in
    let r = if args = [] then cnum k
            else cpair (cnum k) (end_itlist cpair args) in
    list_mk_forall(fs @ xs,mk_eq(l,r)) in
  let def = new_recursive_definition rth
              (list_mk_conj (map2 clause (0--(length cs - 1)) cs)) in
  let clauses = map2 (fun (c,_) th -> fst (dest_const c),th)
                  cs (CONJUNCTS def) in
  let c = fst (strip_comb (lhs (snd (strip_forall (concl (snd
            (hd clauses))))))) in
  let c = fst (strip_comb c) in
  native_encoders := (name,(c,clauses)) :: !native_encoders;
  c,clauses;;

(* ------------------------------------------------------------------------- *)
(* Conversions, all linear in the size of the terms: an encoded value to a  *)
(* cv term, LIMBS, LENGTH, APPEND (on its first argument only) and SER.      *)
(* ------------------------------------------------------------------------- *)

(* |- LENGTH l = n for an explicit list l: a loop from the end of the list  *)
(* (no recursion along the list: code lists have tens of thousands of words *)
(* and HOL Light's stack is small)                                          *)

let native_length_conv =
  let nil,cons = CONJ_PAIR LENGTH in
  let cons = SPEC_ALL cons in
  let h,t = dest_comb (rand (lhs (concl cons))) in
  let h = rand h in
  let suc = `SUC` in
  fun tm ->
    let l = rand tm in
    let ety = hd (snd (dest_type (type_of l))) in
    let tyi = [ety,`:A`] in
    let cons = INST_TYPE tyi cons and h = inst tyi h and t = inst tyi t in
    let rec suffixes l acc =
      match l with
        Comb(Comb(Const("CONS",_),_),rest) -> suffixes rest (l :: acc)
      | Const("NIL",_) -> acc
      | _ -> failwith "native_length_conv" in
    let th0 = INST_TYPE tyi nil in
    List.fold_left (fun th sl ->
        let hd_tm,tl_tm = dest_comb sl in
        let th1 = INST [rand hd_tm,h; tl_tm,t] cons in
        let th2 = TRANS th1 (AP_TERM suc th) in
        TRANS th2 (NUM_SUC_CONV (rand (concl th2))))
      th0 (suffixes l []);;

let rec native_append_conv tm =
  match tm with
    Comb(Comb(_,Const("NIL",_)),_) -> REWR_CONV (CONJUNCT1 APPEND) tm
  | _ -> (REWR_CONV (CONJUNCT2 APPEND) THENC RAND_CONV native_append_conv)
           tm;;

(* LIMBS of a numeral >= 2^64: the low 64 bits are split off the binary    *)
(* numeral structurally (16 nibbles), so the cost per limb is constant      *)

(* (not to be used for rewriting terms with numerals: they contain BIT0) *)

let NATIVE_BIT0 = prove
 (`!n. BIT0 n = n + n`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[BIT0_DEF] THEN ARITH_TAC);;

let NATIVE_BIT1 = prove
 (`!n. BIT1 n = SUC (n + n)`,
  REWRITE_TAC[BIT1_DEF; NATIVE_BIT0]);;

(* !x. BITb0 (BITb1 (BITb2 (BITb3 x))) = p + 16 * x, p = b0 + 2 b1 + ... *)

let native_nibbles =
  Array.init 16 (fun p ->
    let x = `x:num` in
    let bit i t =
      mk_comb((if (p lsr i) land 1 = 1 then `BIT1` else `BIT0`),t) in
    let l = bit 0 (bit 1 (bit 2 (bit 3 x))) in
    prove(mk_forall(x,mk_eq(l,mk_binop `(+)` (mk_small_numeral p)
                                   (mk_binop `( * )` `16` x))),
          GEN_TAC THEN
          CONV_TAC (LAND_CONV (REWRITE_CONV[NATIVE_BIT0; NATIVE_BIT1])) THEN
          ARITH_TAC));;

(* k0 + 16 * (k1 + ... + 16 * (k15 + 16 * x)) =                           *)
(*   (k0 + 16 * (k1 + ... + 16 * k15)) + 2^64 * x                         *)

let native_poly =
  let ks = map (fun i -> mk_var("k" ^ string_of_int i,`:num`)) (0--15) in
  let x = `x:num` in
  let nest last = itlist (fun k t -> mk_binop `(+)` k
                            (mk_binop `( * )` `16` t)) (butlast ks) last in
  let l = nest (mk_binop `(+)` (last ks) (mk_binop `( * )` `16` x)) in
  let r = mk_binop `(+)` (nest (last ks))
            (mk_binop `( * )` `18446744073709551616` x) in
  prove(list_mk_forall(ks @ [x],mk_eq(l,r)),
        REWRITE_TAC[LEFT_ADD_DISTRIB; MULT_ASSOC; GSYM ADD_ASSOC] THEN
        CONV_TAC NUM_REDUCE_CONV);;

let NATIVE_LIMBS_STEP = prove
 (`!l m. l < 18446744073709551616 /\ ~(m = 0)
         ==> LIMBS (l + 18446744073709551616 * m) = CONS l (LIMBS m)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC LAND_CONV [LIMBS] THEN
  ONCE_REWRITE_TAC[ADD_SYM] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  ASM_SIMP_TAC[MOD_MULT_ADD; DIV_MULT_ADD; MOD_LT; DIV_LT;
               ARITH_RULE `~(18446744073709551616 = 0)`] THEN
  ASM_REWRITE_TAC[ADD_EQ_0; MULT_EQ_0; ADD_CLAUSES; ARITH_EQ]);;

(* terms used at each call (a quotation is parsed each time it is run) *)

let native_t_bit0 = `BIT0` and native_t_bit1 = `BIT1` and native_t_x = `x:num`
and native_t_zero = `_0` and native_t_w64 = `18446744073709551616`
and native_t_add = `(+):num->num->num` and native_t_lt = `(<):num->num->bool`
and native_t_0 = `0` and native_t_T = `T` and native_t_F = `F`
and native_t_sera = `SERA` and native_t_ser = `SER`
and native_t_limbs = `LIMBS`
and native_t_nil = `[]:num list` and native_t_safe = `ARM_SAFE`
and native_t_correct = `ARM_CORRECT` and native_t_out0 = `[0]`
and native_t_b = `b:num`;;

(* the bound of a limb from its nibbles *)

let native_poly_lt =
  let ks = map (fun i -> mk_var("k" ^ string_of_int i,`:num`)) (0--15) in
  let l = itlist (fun k t -> mk_binop `(+)` k (mk_binop `( * )` `16` t))
            (butlast ks) (last ks) in
  let ante = list_mk_conj (map (fun k -> mk_binop `(<)` k `16`) ks) in
  prove(list_mk_forall(ks,mk_imp(ante,mk_binop `(<)` l
                                 `18446744073709551616`)),
        REPEAT GEN_TAC THEN ARITH_TAC);;

let native_lt16 =
  Array.init 16 (fun p ->
    EQT_ELIM (NUM_LT_CONV (mk_binop `(<)` (mk_small_numeral p) `16`)));;

let NATIVE_ZERO_ADD = prove
 (`!l k. l + k * _0 = l`,
  REWRITE_TAC[REWRITE_RULE[NUMERAL] MULT_CLAUSES;
              REWRITE_RULE[NUMERAL] ADD_CLAUSES]);;

let NATIVE_BIT0_ZERO = REWRITE_RULE[NUMERAL] (CONJUNCT1 BIT0_DEF);;

(* |- c = c' for a chain c and the chain c' without leading zeros *)

let rec native_norm_chain c =
  match c with
    Comb(Const("BIT0",_) as b,t) ->
      let th = native_norm_chain t in
      if rand (concl th) = native_t_zero then
        TRANS (AP_TERM b th) NATIVE_BIT0_ZERO
      else AP_TERM b th
  | Comb(Const("BIT1",_) as b,t) -> AP_TERM b (native_norm_chain t)
  | _ -> REFL c;;

(* for a chain c of more than 64 bits: |- c = l + 2^64 * c' and |- l < 2^64 *)
(* with l a numeral and c' the chain after the low 64 bits                 *)

let native_chunk c =
  let rec peel k t acc =
    if k = 0 then t,List.rev acc else
    match t with
      Comb(Const(b,_),t') -> peel (k - 1) t' ((b = "BIT1") :: acc)
    | _ -> failwith "native_chunk" in
  let rest,bits = peel 64 c [] in
  let bits = Array.of_list bits in
  let nib i = (if bits.(4 * i) then 1 else 0) +
              (if bits.(4 * i + 1) then 2 else 0) +
              (if bits.(4 * i + 2) then 4 else 0) +
              (if bits.(4 * i + 3) then 8 else 0) in
  let bit j = if bits.(j) then native_t_bit1 else native_t_bit0 in
  let x = native_t_x in
  let th = ref (SPEC x native_nibbles.(nib 15)) in
  for i = 14 downto 0 do
    let e = rand (concl !th) in
    let th1 = AP_TERM (bit (4 * i)) (AP_TERM (bit (4 * i + 1))
                (AP_TERM (bit (4 * i + 2)) (AP_TERM (bit (4 * i + 3)) !th)))
    in
    th := TRANS th1 (SPEC e native_nibbles.(nib i))
  done;
  let ps = map (fun i -> mk_small_numeral (nib i)) (0--15) in
  let thx = TRANS !th (SPECL (ps @ [x]) native_poly) in
  (* the limb: L = C[_0] = its chain without leading zeros *)
  let th0 = INST [native_t_zero,x] thx in
  let l = lhand (rand (concl th0)) in
  let thl = TRANS (SYM (TRANS th0 (SPECL [l; native_t_w64]
                                     NATIVE_ZERO_ADD)))
              (native_norm_chain (lhs (concl th0))) in
  let thl = TRANS thl (SYM (SPEC (rand (concl thl)) NUMERAL)) in
  let thr = INST [rest,x] thx in
  let thr = TRANS thr (AP_THM (AP_TERM native_t_add thl)
                         (rand (rand (concl thr)))) in
  let lt = MP (SPECL ps native_poly_lt)
              (end_itlist CONJ (map (fun i -> native_lt16.(nib i)) (0--15))) in
  let lt = EQ_MP (AP_THM (AP_TERM native_t_lt thl) native_t_w64) lt in
  thr,lt,rest;;

let native_limbs_conv =
  let limbs = GEN_ALL LIMBS in
  let cond_t,cond_f = CONJ_PAIR (SPEC_ALL COND_CLAUSES) in
  let rec conv tm =
    let th = REWR_CONV limbs tm in
    let th1 = CONV_RULE (RAND_CONV (RATOR_CONV (RATOR_CONV (RAND_CONV
                NUM_EQ_CONV)))) th in
    match rand (rator (rator (rand (concl th1)))) with
      Const("T",_) -> CONV_RULE (RAND_CONV (REWR_CONV cond_t)) th1
    | _ -> CONV_RULE (RAND_CONV (REWR_CONV cond_f THENC
             RATOR_CONV (RAND_CONV NUM_MOD_CONV) THENC
             RAND_CONV (RAND_CONV NUM_DIV_CONV THENC conv))) th1 in
  let rec long k t =
    k = 0 || (match t with Comb(_,t') -> long (k - 1) t' | _ -> false) in
  let rec big tm =
    let n = rand tm in
    let c = rand n in
    if not (long 65 c) then conv tm else
    let thc,lt,rest = native_chunk c in
    let thn = TRANS (SPEC c NUMERAL)
                (TRANS thc (AP_TERM (rator (rand (concl thc)))
                              (AP_TERM (rator (rand (rand (concl thc))))
                                 (SYM (SPEC rest NUMERAL))))) in
    let l,km = dest_binop native_t_add (rand (concl thn)) in
    let m = rand km in
    let side = CONJ lt (EQF_ELIM (NUM_EQ_CONV (mk_eq(m,native_t_0)))) in
    let step = MP (SPECL [l; m] NATIVE_LIMBS_STEP) side in
    let th = TRANS (AP_TERM (rator tm) thn) step in
    TRANS th (AP_TERM (rator (rand (concl th))) (big (rand (rand (concl th)))))
  in
  big;;

(* |- enc d = cv term, for an encoder applied to a value *)

let rec native_cv_conv tm =
  match tm with
    Comb(Const("Cnum",_),_) -> REFL tm
  | Comb(Comb(Const("Cpair",_) as p,x),y) ->
      MK_COMB(AP_TERM p (native_cv_conv x),native_cv_conv y)
  | Comb(e,d) ->
      let th =
        match fst (strip_comb e) with
          Const("cv_of_num",_) -> REWR_CONV cv_of_num tm
        | Const("cv_of_bool",_) ->
            if d = native_t_T then CV_OF_BOOL_T else CV_OF_BOOL_F
        | Const("cv_of_prod",_) -> REWR_CONV CV_OF_PROD tm
        | Const(c,_) ->
            let name = String.sub c 6 (String.length c - 6) in
            let clauses = snd (native_encoder name) in
            let k = fst (dest_const (fst (strip_comb d))) in
            REWR_CONV (assoc k clauses) tm
        | _ -> failwith "native_cv_conv" in
      TRANS th (native_cv_conv (rand (concl th)))
  | _ -> failwith "native_cv_conv";;

(* |- SERA v acc = list, acc an explicit list *)

let native_sera =
  let snum,spair = CONJ_PAIR SERA in
  let cons = `CONS:num->num list->num list`
  and length = `LENGTH:num list->num`
  and append = `APPEND:num list->num list->num list`
  and two = `( * ) 2` and one = `CONS 1` in
  let rec sera v acc =
    match v with
      Comb(Comb(Const("Cpair",_),x),y) ->
        let th = REWR_CONV spair (mk_comb(mk_comb(native_t_sera,v),acc)) in
        let thy = sera y acc in
        let thx = sera x (rand (concl thy)) in
        let th1 = TRANS (AP_TERM (mk_comb(native_t_sera,x)) thy) thx in
        TRANS th (AP_TERM one th1)
    | Comb(Const("Cnum",_),n) ->
        let th = REWR_CONV snum (mk_comb(mk_comb(native_t_sera,v),acc)) in
        let thl = native_limbs_conv (mk_comb(native_t_limbs,n)) in
        let th1 = AP_TERM two (AP_TERM length thl) in
        let th1 = TRANS th1 (RAND_CONV native_length_conv (rand (concl th1)))
        in
        let th1 = TRANS th1 (NUM_MULT_CONV (rand (concl th1))) in
        let th2 = AP_THM (AP_TERM append thl) acc in
        let th2 = TRANS th2 (native_append_conv (rand (concl th2))) in
        TRANS th (MK_COMB(AP_TERM cons th1,th2))
    | _ -> failwith "native_sera" in
  sera;;

(* |- SER v = list, for a cv term v *)

let native_ser v =
  TRANS (REWR_CONV SER (mk_comb(native_t_ser,v)))
    (native_sera v native_t_nil);;

(* ------------------------------------------------------------------------- *)
(* Decoding a list of words to a value of a type (untrusted: its result is   *)
(* checked by the conversions above).                                        *)
(* ------------------------------------------------------------------------- *)

let native_decode ty ws =
  let w64 = power_num (num 2) (num 64) in
  let dnum ws =
    match ws with
      t::rest ->
        let l = Num.int_of_num (quo_num t (num 2)) in
        if mod_num t (num 2) <>/ num 0 then failwith "native_decode" else
        let rec take k ws acc =
          if k = 0 then acc,ws
          else match ws with
              w::ws' -> take (k - 1) ws' (w :: acc)
            | [] -> failwith "native_decode" in
        let limbs,rest = take l rest [] in
        itlist (fun w n -> n */ w64 +/ w) (rev limbs) (num 0),rest
    | [] -> failwith "native_decode" in
  let one ws = match ws with
      w::rest when w =/ num 1 -> rest
    | _ -> failwith "native_decode" in
  let table = native_datatypes () in
  let rec dec ty ws =
    match ty with
      Tyapp("num",[]) -> let n,rest = dnum ws in mk_numeral n,rest
    | Tyapp("bool",[]) ->
        let n,rest = dnum ws in
        (if n =/ num 0 then native_t_F else native_t_T),rest
    | Tyapp("prod",[a;b]) ->
        let x,rest = dec a (one ws) in
        let y,rest = dec b rest in
        mk_pair(x,y),rest
    | Tyapp(name,args) ->
        let cs,_ = assoc name table in
        let k,ws,nullary =
          match ws with
            w::_ when mod_num w (num 2) =/ num 0 ->
              let k,rest = dnum ws in k,rest,true
          | _ -> let k,rest = dnum (one ws) in k,rest,false in
        let c,_ = el (Num.int_of_num k) cs in
        let res = snd (splitlist dest_fun_ty (type_of c)) in
        let c = inst (type_match res ty []) c in
        let tys = fst (splitlist dest_fun_ty (type_of c)) in
        if nullary then
          (if tys = [] then c,ws else failwith "native_decode")
        else
          let rec args tys ws =
            match tys with
              [] -> failwith "native_decode"
            | [t] -> let x,rest = dec t ws in [x],rest
            | t::ts -> let x,rest = dec t (one ws) in
                       let xs,rest = args ts rest in x::xs,rest in
          let xs,rest = args tys ws in
          list_mk_comb(c,xs),rest
    | _ -> failwith "native_decode" in
  match dec ty ws with
    v,[] -> v
  | _ -> failwith "native_decode: words left";;

(* ------------------------------------------------------------------------- *)
(* The compiler, from equations to the intermediate language.                *)
(* ------------------------------------------------------------------------- *)

type npat =
    Pvar of string
  | Plit of num
  | Pcon of int * npat list
  | Ppair of npat * npat
  | Psuc of npat;;

type nexp =
    Evar of string
  | Elit of num
  | Ecall of string * nexp list
  | Eprim of string * nexp list
  | Econ of int * nexp list
  | Eif of nexp * nexp * nexp
  | Eand of nexp * nexp
  | Eor of nexp * nexp
  | Eimp of nexp * nexp
  | Elet of string * nexp * nexp
  | Ematch of nexp * npat * nexp
  | Ecase of nexp * (npat * nexp) list
  | Eclo of int * nexp list
  | Eapp of nexp * nexp;;

type ntarget = Tfun of string | Tprim of string | Tcon of int;;

type nfun = { nname : string; nparams : string list;
              nclauses : (npat list * nexp) list };;

(* the primitives: HOL constant, arity, runtime operation *)

let native_prims =
  ["+",2,"add"; "-",2,"sub"; "*",2,"mul"; "DIV",2,"div"; "MOD",2,"mod";
   "EXP",2,"exp"; "<",2,"lt"; "<=",2,"le"; ">",2,"gt"; ">=",2,"ge";
   "SUC",1,"suc"; "PRE",1,"pre"; "EVEN",1,"even"; "ODD",1,"odd";
   "MIN",2,"min"; "MAX",2,"max"; "~",1,"not"; "=",2,"eq"; "FST",1,"fst";
   "SND",1,"snd"; "COND",3,"cond"; "/\\",2,"and"; "\\/",2,"or";
   "==>",2,"imp"];;

(* default equations (used for constants without equations of the user) *)

let native_default_eqs =
  [HD; TL; LENGTH; APPEND; MAP; REVERSE; FILTER; EL; ALL; EX; MEM; ITLIST;
   REPLICATE; LAST; I_THM; o_THM];;

let native_counter = ref 0;;

let native_fresh s =
  incr native_counter;
  let s = String.map (fun c -> if (c >= 'a' && c <= 'z') ||
                                  (c >= 'A' && c <= 'Z') ||
                                  (c >= '0' && c <= '9') then c else '_') s in
  let s = if String.length s > 12 then String.sub s 0 12 else s in
  "v" ^ string_of_int !native_counter ^ "_" ^ s;;

(* the equations as (constant name, arguments, right-hand side); bodies of   *)
(* abstractions on the right become arguments                                *)

let native_clauses th =
  let one tm =
    let l,r = try dest_eq tm with Failure _ ->
      failwith ("native: not an equation: " ^ string_of_term tm) in
    let f,args = strip_comb l in
    let name,ty = try dest_const f with Failure _ ->
      failwith ("native: not an equation for a constant: " ^
                string_of_term tm) in
    let gty = get_const_type name in
    if not (can (type_match ty gty) [] && can (type_match gty ty) []) then
      failwith ("native: equation for a type instance of " ^ name);
    let rec eta args r =
      if is_abs r then
        let v,b = dest_abs r in
        let v' = variant (frees (list_mk_comb(f,args)) @ frees r) v in
        eta (args @ [v']) (vsubst [v',v] b)
      else args,r in
    let args,r = eta args r in
    name,args,r in
  map (one o concl o SPEC_ALL) (CONJUNCTS (SPEC_ALL th));;

(* the state of one compilation *)

let native_funs = ref ([] : (string * nfun) list);;
let native_closures = ref ([] : ((ntarget * int * int) * int) list);;
let native_table = ref ([] : (string * (string * int)) list);;
let native_ctors = ref ([] : (string * (int * int * term)) list);;
let native_eqs = ref ([] : (string * (term list * term) list) list);;

(* a case constant: equations c f1 ... fn p = fi y1 ... ym, the fi distinct *)
(* variables, p a pattern whose variables are y1 ... ym (each clause one     *)
(* fi); applied to all its arguments it is compiled to a match, with the    *)
(* branches evaluated only when chosen (lazily, as Isabelle's case)         *)

let native_case_clauses name =
  let clauses = assoc name !native_eqs in
  let n = length (fst (hd clauses)) in
  if n < 2 then failwith "native_case_clauses" else
  let ok (args,r) =
    length args = n &&
    (let fs = butlast args and p = last args in
     forall is_var fs && length (setify fs) = length fs &&
     not (is_var p) &&
     (let h,ys = strip_comb r in
      mem h fs && forall is_var ys && setify ys = setify (frees p) &&
      length ys = length (frees p) &&
      intersect fs (frees p) = [])) in
  if forall ok clauses then clauses else failwith "native_case_clauses";;

(* head beta reduction *)

let rec native_hbeta tm =
  let h,args = strip_comb tm in
  match h,args with
    Abs(v,b),a::rest -> native_hbeta (list_mk_comb(vsubst [a,v] b,rest))
  | _ -> tm;;

let native_clo target m arity =
  for k = m to arity - 1 do
    if not (can (assoc (target,k,arity)) !native_closures) then
      native_closures := ((target,k,arity),length !native_closures)
                         :: !native_closures
  done;
  assoc (target,m,arity) !native_closures;;

let rec native_tr env tm =
  if is_numeral tm then Elit (dest_numeral tm) else
  match tm with
    Const("T",_) -> Elit (num 1)
  | Const("F",_) -> Elit (num 0)
  | Var(_,_) ->
      (try Evar (assoc tm env) with Failure _ ->
         failwith ("native: free variable " ^ string_of_term tm))
  | Abs(_,_) ->
      let vs,body = strip_abs tm in
      native_lambda env (map (fun v -> v,None) vs) body
  | Comb(Const("GABS",_),_) -> native_gabs env tm
  | _ -> let h,args = strip_comb tm in native_app env h args

and native_app env h args =
  let tr = native_tr env in
  let sat n mk =
    let k = length args in
    if k = n then mk (map tr args)
    else if k > n then
      let first,rest = chop_list n args in
      itlist (fun a f -> Eapp(f,tr a)) (rev rest) (mk (map tr first))
    else failwith "sat" in
  let case_app name ty =
    let clauses = native_case_clauses name in
    let n = length (fst (hd clauses)) in
    let first,rest = chop_list n args in
    let gty = get_const_type name in
    let tyi = type_match gty ty [] in
    let scrut = last first and branches = butlast first in
    let avoid = flat (map frees args) in
    let clause (cargs,r) =
      let cargs = map (inst tyi) cargs and r = inst tyi r in
      let p = last cargs in
      let pvs = frees p in
      let fresh = map (fun v -> variant avoid
                         (mk_var(native_fresh (fst (dest_var v)),
                                 type_of v))) pvs in
      let sub = zip branches (butlast cargs) @ zip fresh pvs in
      let p' = vsubst (zip fresh pvs) p and r' = native_hbeta (vsubst sub r) in
      let q,env' = native_pat env p' in
      q,native_tr env' r' in
    let e = Ecase(tr scrut,map clause clauses) in
    itlist (fun a f -> Eapp(f,tr a)) (rev rest) e in
  match h with
    Const(name,ty) when
        (try length (fst (hd (native_case_clauses name))) <= length args
         with Failure _ -> false) -> case_app name ty
  | Abs(v,b) ->
      let c = native_fresh (fst (dest_var v)) in
      let e = native_tr ((v,c)::env) (list_mk_comb(b,tl args)) in
      Elet(c,tr (hd args),e)
  | Var(_,_) -> itlist (fun a f -> Eapp(f,tr a)) (rev args) (tr h)
  | Const("GABS",_) when args <> [] ->
      itlist (fun a f -> Eapp(f,tr a)) (rev (tl args))
        (native_gabs env (mk_comb(h,hd args)))
  | Const("LET",_) when length args >= 2 ->
      let f = hd args and e = el 1 args and rest = tl (tl args) in
      let core =
        if is_abs f then
          let v,b = dest_abs f in
          let c = native_fresh (fst (dest_var v)) in
          Elet(c,tr e,native_tr ((v,c)::env) b)
        else if is_comb f && is_const (rator f) &&
                fst (dest_const (rator f)) = "GABS" then
          let pat,b = native_dest_gabs f in
          let p,env' = native_pat env pat in
          Ematch(tr e,p,native_tr env' b)
        else Eapp(tr f,tr e) in
      itlist (fun a f -> Eapp(f,tr a)) (rev rest) core
  | Const("LET_END",_) when args <> [] ->
      native_tr env (list_mk_comb(hd args,tl args))
  | Const(name,ty) ->
      if name = "=" &&
         exists (fun t -> can dest_fun_ty t)
           (let rec tys t = t :: (match t with Tyapp(_,a) -> flat (map tys a)
                                              | _ -> []) in
            tys (fst (dest_fun_ty ty)))
      then failwith "native: equality on functions" else
      match (try Some (find (fun (c,_,_) -> c = name) native_prims)
             with Failure _ -> None) with
        Some (_,n,p) ->
         if length args < n then
           Eclo(native_clo (Tprim p) (length args) n,map tr args)
         else sat n (fun xs ->
           match p,xs with
             "cond",[c;x;y] -> Eif(c,x,y)
           | "and",[x;y] -> Eand(x,y)
           | "or",[x;y] -> Eor(x,y)
           | "imp",[x;y] -> Eimp(x,y)
           | _ -> Eprim(p,xs))
      | None ->
       if name = "," then
         if length args < 2 then
           Eclo(native_clo (Tcon 0) (length args) 2,map tr args)
         else sat 2 (fun xs -> Econ(0,xs))
       else if can (assoc name) !native_ctors then
         let k,n,_ = assoc name !native_ctors in
         if n = 0 then
           (if args = [] then Elit (num k)
            else failwith "native: constructor applied too often")
         else if length args < n then
           Eclo(native_clo (Tcon k) (length args) n,map tr args)
         else if length args = n then Econ(k,map tr args)
         else failwith "native: constructor applied too often"
       else
         let c,n = native_function name in
         if length args < n then
           Eclo(native_clo (Tfun c) (length args) n,map tr args)
         else sat n (fun xs -> Ecall(c,xs))
  | _ -> failwith ("native: cannot compile " ^
                   string_of_term (list_mk_comb(h,args)))

(* the C name and arity of a constant with equations (compiled on demand)    *)

and native_function name =
  try assoc name !native_table with Failure _ ->
  let clauses = try assoc name !native_eqs with Failure _ ->
    failwith ("native: no equations for " ^ name) in
  let n = itlist (fun (args,_) k -> max k (length args)) clauses 0 in
  let c = "u" ^ string_of_int (length !native_table) ^ "_" ^
          String.map (fun ch -> if (ch >= 'a' && ch <= 'z') ||
                                   (ch >= 'A' && ch <= 'Z') ||
                                   (ch >= '0' && ch <= '9') then ch else '_')
            (if String.length name > 12 then String.sub name 0 12 else name)
  in
  native_table := (name,(c,n)) :: !native_table;
  let params = map (fun i -> "p" ^ string_of_int i) (0--(n - 1)) in
  let clause (args,r) =
    let args,r =
      if length args = n then args,r else
      let rec more args r =
        if length args = n then args,r else
        let ty = fst (dest_fun_ty (type_of r)) in
        let v = variant (frees r @ flat (map frees args))
                  (mk_var("native_x",ty)) in
        more (args @ [v]) (mk_comb(r,v)) in
      more args r in
    let pats,env = itlist (fun a (ps,env) ->
                     let p,env = native_pat env a in p::ps,env)
                     (rev args) ([],[]) in
    let pats = rev pats in
    if not (subset (frees r) (map fst env)) then
      failwith ("native: free variables on the right in an equation for " ^
                name);
    pats,native_tr env r in
  let f = { nname = c; nparams = params; nclauses = map clause clauses } in
  native_funs := (c,f) :: !native_funs;
  c,n

and native_pat env tm =
  if is_var tm then
    if can (assoc tm) env then failwith "native: pattern not linear"
    else let c = native_fresh (fst (dest_var tm)) in Pvar c,(tm,c)::env
  else if is_numeral tm then Plit (dest_numeral tm),env
  else match tm with
      Const("T",_) -> Plit (num 1),env
    | Const("F",_) -> Plit (num 0),env
    | Comb(Const("SUC",_),p) -> let q,env = native_pat env p in Psuc q,env
    | Comb(Comb(Const(",",_),x),y) ->
        let p,env = native_pat env x in
        let q,env = native_pat env y in
        Ppair(p,q),env
    | _ ->
        let h,args = strip_comb tm in
        match h with
          Const(name,_) when can (assoc name) !native_ctors ->
            let k,n,_ = assoc name !native_ctors in
            if length args <> n then failwith "native: pattern" else
            if n = 0 then Plit (num k),env else
            let ps,env = itlist (fun a (ps,env) ->
                           let p,env = native_pat env a in p::ps,env)
                           (rev args) ([],env) in
            Pcon(k,rev ps),env
        | _ -> failwith ("native: not a pattern: " ^ string_of_term tm)

(* a lambda-abstraction: a new function of its free variables (bound in env) *)
(* and its arguments; vs are variables or patterns (from GABS)               *)

and native_lambda env vs body =
  let fvs = filter (fun v -> can (assoc v) env)
              (frees (itlist (fun (v,p) b ->
                 match p with None -> mk_abs(v,b) | Some _ -> b) vs body)) in
  let name = "lam" ^ string_of_int (length !native_table) in
  let n = length fvs + length vs in
  native_table := (name,(name,n)) :: !native_table;
  let params = map (fun i -> "p" ^ string_of_int i) (0--(n - 1)) in
  let env0 = map (fun v -> v,native_fresh (fst (dest_var v))) fvs in
  let fpats = map (fun (_,c) -> Pvar c) env0 in
  let vpats,env' = itlist (fun (v,p) (ps,env) ->
                     match p with
                       None -> let c = native_fresh (fst (dest_var v)) in
                               Pvar c :: ps,(v,c)::env
                     | Some pat -> let q,env = native_pat env pat in
                                   q :: ps,env)
                     (rev vs) ([],env0) in
  let f = { nname = name; nparams = params;
            nclauses = [fpats @ vpats,native_tr env' body] } in
  native_funs := (name,f) :: !native_funs;
  Eclo(native_clo (Tfun name) (length fvs) n,
       map (fun v -> Evar (assoc v env)) fvs)

and native_dest_gabs tm =
  let f,b = dest_abs (rand tm) in
  let _,eq = strip_forall b in
  let l,r = dest_comb eq in
  let l = rand l in
  if rator l <> f then failwith "native: GABS" else rand l,r

and native_gabs env tm =
  let pat,body = native_dest_gabs tm in
  native_lambda env [genvar (type_of pat),Some pat] body;;

(* ------------------------------------------------------------------------- *)
(* The intermediate language to the C subset.                                *)
(* ------------------------------------------------------------------------- *)

(* replace the identifiers in a string *)

let native_subst_ids table s =
  let n = String.length s in
  let b = Buffer.create n in
  let is_id c = (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') ||
                (c >= '0' && c <= '9') || c = '_' in
  let i = ref 0 in
  while !i < n do
    if is_id s.[!i] then begin
      let j = ref !i in
      while !j < n && is_id s.[!j] do incr j done;
      let w = String.sub s !i (!j - !i) in
      Buffer.add_string b (try assoc w table with Failure _ -> w);
      i := !j
    end else (Buffer.add_char b s.[!i]; incr i)
  done;
  Buffer.contents b;;

let native_w62 = power_num (num 2) (num 62);;

let native_word n = string_of_num (num 4 */ n +/ num 1);;

let native_hdr k n =
  string_of_num (num k */ power_num (num 2) (num 33) +/ num (2 * n));;

(* closures: the flag 2^32 (equality halts on them) *)

let native_clo_hdr k n =
  string_of_num (num k */ power_num (num 2) (num 33) +/
                 power_num (num 2) (num 32) +/ num (2 * n));;

(* G_ARGS is the index of the extra arguments (beyond 4).  Every value     *)
(* (parameters, variables, temporaries) lives in a slot a[fp + k] of the   *)
(* frame of the function (the roots of the garbage collector); only raw    *)
(* block indices between an allocation and the end of its initialization  *)
(* are C variables.  Safe points (a collection if the heap is above        *)
(* G_GCLIM): the entry (or the loop head for a self tail-recursive         *)
(* function) and after each call, so that between two safe points only    *)
(* the straight-line code of one function allocates.                       *)

let native_gen_fun f =
  let b = Buffer.create 4096 in
  let locals = ref [] in
  let raws = ref [] in
  let ind = ref 1 in
  let emit s =
    Buffer.add_string b (String.make (2 * !ind) ' ');
    Buffer.add_string b s; Buffer.add_char b '\n' in
  let tmp () = let v = native_fresh "t" in locals := v :: !locals; v in
  let rawtmp () = let v = native_fresh "r" in raws := v :: !raws; v in
  let safe () =
    emit "if (a[G_HP] > a[G_GCLIM])"; incr ind; emit "r_gc();"; decr ind in
  let local v = if not (mem v !locals) then locals := v :: !locals in
  let self = f.nname and nparams = length f.nparams in
  let looped = ref false in
  let call name xs =
    let xs = Array.of_list xs in
    let n = Array.length xs in
    for i = 4 to n - 1 do
      emit (Printf.sprintf "a[G_ARGS + %d] = %s;" (i - 4) xs.(i))
    done;
    name ^ "(" ^ String.concat ", "
      (Array.to_list (Array.sub xs 0 (min n 4))) ^ ")" in
  let prim p xs =
    match p,xs with
      "add",[x;y] -> "r_add(" ^ x ^ ", " ^ y ^ ")"
    | "sub",[x;y] -> "r_sub(" ^ x ^ ", " ^ y ^ ")"
    | "mul",[x;y] -> "r_mul(" ^ x ^ ", " ^ y ^ ")"
    | "div",[x;y] -> "r_divmod(" ^ x ^ ", " ^ y ^ ", 0)"
    | "mod",[x;y] -> "r_divmod(" ^ x ^ ", " ^ y ^ ", 1)"
    | "exp",[x;y] -> "r_exp(" ^ x ^ ", " ^ y ^ ")"
    | "lt",[x;y] -> "r_lt(" ^ x ^ ", " ^ y ^ ")"
    | "le",[x;y] -> "r_le(" ^ x ^ ", " ^ y ^ ")"
    | "gt",[x;y] -> "r_lt(" ^ y ^ ", " ^ x ^ ")"
    | "ge",[x;y] -> "r_le(" ^ y ^ ", " ^ x ^ ")"
    | "suc",[x] -> "r_add(" ^ x ^ ", 5)"
    | "pre",[x] -> "r_pre(" ^ x ^ ")"
    | "even",[x] -> "r_even(" ^ x ^ ")"
    | "odd",[x] -> "r_odd(" ^ x ^ ")"
    | "min",[x;y] -> "r_min(" ^ x ^ ", " ^ y ^ ")"
    | "max",[x;y] -> "r_max(" ^ x ^ ", " ^ y ^ ")"
    | "not",[x] -> "r_not(" ^ x ^ ")"
    | "eq",[x;y] -> "r_eq(" ^ x ^ ", " ^ y ^ ")"
    | "fst",[x] -> "a[(" ^ x ^ " >> 2) + 1]"
    | "snd",[x] -> "a[(" ^ x ^ " >> 2) + 2]"
    | "cond",[c;x;y] -> "r_cond(" ^ c ^ ", " ^ x ^ ", " ^ y ^ ")"
    | "and",[x;y] -> "r_and(" ^ x ^ ", " ^ y ^ ")"
    | "or",[x;y] -> "r_or(" ^ x ^ ", " ^ y ^ ")"
    | "imp",[x;y] -> "r_imp(" ^ x ^ ", " ^ y ^ ")"
    | _ -> failwith ("native: primitive " ^ p) in
  let block hdr xs =
    let p = rawtmp () and t = tmp () in
    emit (Printf.sprintf "%s = r_alloc(%d);" p (max 2 (length xs + 1)));
    emit (Printf.sprintf "a[%s] = %s;" p hdr);
    List.iteri (fun i x -> emit (Printf.sprintf "a[%s + %d] = %s;"
                                   p (i + 1) x)) xs;
    emit (Printf.sprintf "%s = %s << 2;" t p);
    t in
  let lit n =
    if n </ native_w62 then native_word n else
    let w64 = power_num (num 2) (num 64) in
    let rec limbs n = if n =/ num 0 then [] else
                      mod_num n w64 :: limbs (quo_num n w64) in
    let ls = limbs n in
    let p = rawtmp () and t = tmp () in
    emit (Printf.sprintf "%s = r_alloc(%d);" p (length ls + 1));
    List.iteri (fun i l -> emit (Printf.sprintf "a[%s + %d] = %s;"
                                   p (i + 1) (string_of_num l))) ls;
    emit (Printf.sprintf "%s = r_norm(%s, %d);" t p (length ls));
    t in
  let rec gexp e =
    match e with
      Evar x -> x
    | Elit n -> lit n
    | Eprim(p,args) ->
        let xs = map gexp args in
        let t = tmp () in emit (t ^ " = " ^ prim p xs ^ ";"); t
    | Ecall(g,args) ->
        let xs = map gexp args in
        let t = tmp () in
        let c = call g xs in
        emit (t ^ " = " ^ c ^ ";"); safe (); t
    | Econ(k,args) -> block (native_hdr k (length args)) (map gexp args)
    | Eclo(id,args) ->
        block (native_clo_hdr id (length args)) (map gexp args)
    | Eapp(g,x) ->
        let g = gexp g in let x = gexp x in
        let t = tmp () in
        emit (Printf.sprintf "%s = r_apply(%s, %s);" t g x); safe (); t
    | Eif(c,x,y) ->
        let c = gexp c in
        let t = tmp () in
        emit ("if (" ^ c ^ " == 5) {"); incr ind;
        let x = gexp x in emit (t ^ " = " ^ x ^ ";");
        decr ind; emit "} else {"; incr ind;
        let y = gexp y in emit (t ^ " = " ^ y ^ ";");
        decr ind; emit "}"; t
    | Eand(x,y) ->
        let t = tmp () in
        let x = gexp x in emit (t ^ " = " ^ x ^ ";");
        emit ("if (" ^ t ^ " == 5) {"); incr ind;
        let y = gexp y in emit (t ^ " = " ^ y ^ ";");
        decr ind; emit "}"; t
    | Eor(x,y) ->
        let t = tmp () in
        let x = gexp x in emit (t ^ " = " ^ x ^ ";");
        emit ("if (" ^ t ^ " != 5) {"); incr ind;
        let y = gexp y in emit (t ^ " = " ^ y ^ ";");
        decr ind; emit "}"; t
    | Eimp(x,y) ->
        let t = tmp () in
        let x = gexp x in
        emit ("if (" ^ x ^ " == 5) {"); incr ind;
        let y = gexp y in emit (t ^ " = " ^ y ^ ";");
        decr ind; emit "} else {"; incr ind;
        emit (t ^ " = 5;");
        decr ind; emit "}"; t
    | Elet(x,e1,e2) ->
        local x;
        let v = gexp e1 in emit (x ^ " = " ^ v ^ ";"); gexp e2
    | Ematch(e1,p,e2) ->
        let v = gexp e1 in bind v p; gexp e2
    | Ecase(e1,cls) ->
        (* the clauses in order; d (a C variable) says one has matched *)
        let v = gexp e1 in
        let t = tmp () and d = rawtmp () in
        emit (d ^ " = 0;");
        List.iter (fun (p,e) ->
          emit ("if (" ^ d ^ " == 0) {"); incr ind;
          test v p (fun () ->
            let r = gexp e in emit (t ^ " = " ^ r ^ ";"); emit (d ^ " = 1;"));
          decr ind; emit "}") cls;
        emit ("if (" ^ d ^ " == 0)"); incr ind; emit "halt(1);"; decr ind;
        t
  (* a pattern that must match (otherwise halt 1) *)
  and bind v p =
    match p with
      Pvar x -> local x; emit (x ^ " = " ^ v ^ ";")
    | Plit n ->
        if n </ native_w62 then
          emit ("if (" ^ v ^ " != " ^ native_word n ^ ")")
        else
          (let l = lit n in
           emit ("if (r_eq(" ^ v ^ ", " ^ l ^ ") != 5)"));
        incr ind; emit "halt(1);"; decr ind
    | Pcon(k,ps) ->
        emit ("if ((" ^ v ^ " & 3) != 0)"); incr ind; emit "halt(1);";
        decr ind;
        emit ("if (a[" ^ v ^ " >> 2] != " ^ native_hdr k (length ps) ^ ")");
        incr ind; emit "halt(1);"; decr ind;
        List.iteri (fun i p ->
          let t = tmp () in
          emit (Printf.sprintf "%s = a[(%s >> 2) + %d];" t v (i + 1));
          bind t p) ps
    | Ppair(p,q) ->
        let t1 = tmp () and t2 = tmp () in
        emit (Printf.sprintf "%s = a[(%s >> 2) + 1];" t1 v);
        emit (Printf.sprintf "%s = a[(%s >> 2) + 2];" t2 v);
        bind t1 p; bind t2 q
    | Psuc p ->
        emit ("if (" ^ v ^ " == 1)"); incr ind; emit "halt(1);"; decr ind;
        let t = tmp () in
        emit (Printf.sprintf "%s = r_sub(%s, 5);" t v);
        bind t p
  (* a pattern that may fail: the code of k inside the test *)
  and test v p k =
    match p with
      Pvar x -> local x; emit (x ^ " = " ^ v ^ ";"); k ()
    | Plit n ->
        if n </ native_w62 then
          emit ("if (" ^ v ^ " == " ^ native_word n ^ ") {")
        else
          (let l = lit n in emit ("if (r_eq(" ^ v ^ ", " ^ l ^ ") == 5) {"));
        incr ind; k (); decr ind; emit "}"
    | Pcon(kk,ps) ->
        emit ("if ((" ^ v ^ " & 3) == 0) {"); incr ind;
        emit ("if (a[" ^ v ^ " >> 2] == " ^ native_hdr kk (length ps) ^
              ") {"); incr ind;
        let ts = List.mapi (fun i _ ->
          let t = tmp () in
          emit (Printf.sprintf "%s = a[(%s >> 2) + %d];" t v (i + 1)); t)
          ps in
        tests (zip ts ps) k;
        decr ind; emit "}"; decr ind; emit "}"
    | Ppair(p,q) ->
        let t1 = tmp () and t2 = tmp () in
        emit (Printf.sprintf "%s = a[(%s >> 2) + 1];" t1 v);
        emit (Printf.sprintf "%s = a[(%s >> 2) + 2];" t2 v);
        tests [t1,p; t2,q] k
    | Psuc p ->
        emit ("if (" ^ v ^ " != 1) {"); incr ind;
        let t = tmp () in
        emit (Printf.sprintf "%s = r_sub(%s, 5);" t v);
        test t p k;
        decr ind; emit "}"
  and tests l k =
    match l with
      [] -> k ()
    | (v,p)::rest -> test v p (fun () -> tests rest k) in
  let rec gtail e =
    match e with
      Eif(c,x,y) ->
        let c = gexp c in
        emit ("if (" ^ c ^ " == 5) {"); incr ind; gtail x; decr ind;
        emit "}"; gtail y
    | Eand(x,y) -> gtail (Eif(x,y,Elit (num 0)))
    | Eor(x,y) -> gtail (Eif(x,Elit (num 1),y))
    | Eimp(x,y) -> gtail (Eif(x,y,Elit (num 1)))
    | Elet(x,e1,e2) ->
        local x;
        let v = gexp e1 in emit (x ^ " = " ^ v ^ ";"); gtail e2
    | Ematch(e1,p,e2) -> let v = gexp e1 in bind v p; gtail e2
    | Ecase(e1,cls) ->
        let v = gexp e1 in
        List.iter (fun (p,e) -> test v p (fun () -> gtail e)) cls;
        emit "halt(1);"
    | Ecall(g,args) when g = self && length args = nparams ->
        let xs = map gexp args in
        let ts = map (fun x -> let t = tmp () in
                               emit (t ^ " = " ^ x ^ ";"); t) xs in
        List.iter2 (fun p t -> emit (p ^ " = " ^ t ^ ";")) f.nparams ts;
        looped := true;
        emit "continue;"
    | _ -> let v = gexp e in emit "a[G_SP] = fp;"; emit ("return " ^ v ^ ";")
  in
  ind := 2;
  List.iter (fun (ps,e) ->
    tests (zip f.nparams ps) (fun () -> gtail e)) f.nclauses;
  emit "halt(1);";
  let slots = f.nparams @ rev !locals in
  let nslots = length slots in
  let body = native_subst_ids
    (List.mapi (fun k v -> v,Printf.sprintf "a[fp + %d]" k) slots)
    (Buffer.contents b) in
  let regs = map (fun i -> "q" ^ string_of_int i) (0--(min 4 nparams - 1)) in
  let out = Buffer.create 4096 in
  let line s = Buffer.add_string out s; Buffer.add_char out '\n' in
  line ("unsigned " ^ f.nname ^ "(" ^
        String.concat ", " (map (fun p -> "unsigned " ^ p) regs) ^ ")");
  line "{";
  let decls = "fp" :: rev !raws in
  let rec chunks l = if l = [] then [] else
    let k = min 8 (length l) in
    let h,t = chop_list k l in h :: chunks t in
  List.iter (fun c -> line ("  unsigned " ^ String.concat ", " c ^ ";"))
    (chunks decls);
  line "  fp = a[G_SP];";
  line (Printf.sprintf "  if (fp + %d > a[G_SSMAX]) {" nslots);
  line (Printf.sprintf "    if (fp + %d > G_SSEND)" nslots);
  line "      halt(2);";
  line (Printf.sprintf "    a[G_SSMAX] = fp + %d;" nslots);
  line "  }";
  line (Printf.sprintf "  a[G_SP] = fp + %d;" nslots);
  List.iteri (fun i r -> line (Printf.sprintf "  a[fp + %d] = %s;" i r)) regs;
  for i = 4 to nparams - 1 do
    line (Printf.sprintf "  a[fp + %d] = a[G_ARGS + %d];" i (i - 4))
  done;
  if !looped then begin
    line "  while (1) {";
    line "    if (a[G_HP] > a[G_GCLIM])\n      r_gc();";
    Buffer.add_string out body;
    line "  }"
  end else begin
    line ("  if (a[G_HP] > a[G_GCLIM])\n    r_gc();");
    (* the body without the loop, one level less indented *)
    List.iter (fun l -> if String.length l >= 2 then
                          line (String.sub l 2 (String.length l - 2))
                        else line l)
      (String.split_on_char '\n' (String.sub body 0
         (String.length body - 1)))
  end;
  line "  return 0;";
  line "}";
  Buffer.contents out;;

(* the closure dispatcher r_apply and the strict versions of the lazy       *)
(* primitives                                                                *)

let native_gen_apply () =
  let b = Buffer.create 4096 in
  let line s = Buffer.add_string b s; Buffer.add_char b '\n' in
  line "unsigned r_cond(unsigned c, unsigned x, unsigned y)";
  line "{\n  if (c == 5)\n    return x;\n  return y;\n}\n";
  line "unsigned r_and(unsigned x, unsigned y)";
  line "{\n  if (x == 5)\n    return y;\n  return 1;\n}\n";
  line "unsigned r_or(unsigned x, unsigned y)";
  line "{\n  if (x == 5)\n    return 5;\n  return y;\n}\n";
  line "unsigned r_imp(unsigned x, unsigned y)";
  line "{\n  if (x == 5)\n    return y;\n  return 5;\n}\n";
  line "unsigned r_apply(unsigned c, unsigned x)";
  line "{";
  line "  unsigned p, id, q;";
  line "  p = c >> 2;";
  line "  id = a[p] >> 33;";
  List.iter (fun ((target,m,arity),id) ->
    line (Printf.sprintf "  if (id == %d) {" id);
    let fields = map (fun i -> Printf.sprintf "a[p + %d]" (i + 1))
                   (0--(m - 1)) @ ["x"] in
    if m + 1 < arity then begin
      let id' = assoc (target,m + 1,arity) !native_closures in
      line (Printf.sprintf "    q = r_alloc(%d);" (m + 2));
      line (Printf.sprintf "    a[q] = %s;" (native_clo_hdr id' (m + 1)));
      List.iteri (fun i f -> line (Printf.sprintf "    a[q + %d] = %s;"
                                     (i + 1) f)) fields;
      line "    return q << 2;"
    end else begin
      match target with
        Tfun f ->
          let fa = Array.of_list fields in
          for i = 4 to Array.length fa - 1 do
            line (Printf.sprintf "    a[G_ARGS + %d] = %s;" (i - 4) fa.(i))
          done;
          line (Printf.sprintf "    return %s(%s);" f
                  (String.concat ", " (Array.to_list (Array.sub fa 0
                     (min 4 (Array.length fa))))))
      | Tcon k ->
          line (Printf.sprintf "    q = r_alloc(%d);" (arity + 1));
          line (Printf.sprintf "    a[q] = %s;" (native_hdr k arity));
          List.iteri (fun i f -> line (Printf.sprintf "    a[q + %d] = %s;"
                                         (i + 1) f)) fields;
          line "    return q << 2;"
      | Tprim p ->
          let call = match p,fields with
              "fst",[x] -> "a[(" ^ x ^ " >> 2) + 1]"
            | "snd",[x] -> "a[(" ^ x ^ " >> 2) + 2]"
            | _ ->
                let name = match p with
                    "add" -> "r_add" | "sub" -> "r_sub" | "mul" -> "r_mul"
                  | "exp" -> "r_exp" | "lt" -> "r_lt" | "le" -> "r_le"
                  | "pre" -> "r_pre" | "even" -> "r_even" | "odd" -> "r_odd"
                  | "min" -> "r_min" | "max" -> "r_max" | "not" -> "r_not"
                  | "eq" -> "r_eq" | "cond" -> "r_cond" | "and" -> "r_and"
                  | "or" -> "r_or" | "imp" -> "r_imp" | _ -> "" in
                if name <> "" then
                  name ^ "(" ^ String.concat ", " fields ^ ")"
                else match p,fields with
                    "div",[x;y] -> "r_divmod(" ^ x ^ ", " ^ y ^ ", 0)"
                  | "mod",[x;y] -> "r_divmod(" ^ x ^ ", " ^ y ^ ", 1)"
                  | "gt",[x;y] -> "r_lt(" ^ y ^ ", " ^ x ^ ")"
                  | "ge",[x;y] -> "r_le(" ^ y ^ ", " ^ x ^ ")"
                  | "suc",[x] -> "r_add(" ^ x ^ ", 5)"
                  | _ -> failwith "native_gen_apply" in
          line ("    return " ^ call ^ ";")
    end;
    line "  }") (rev !native_closures);
  line "  halt(3);";
  line "  return 0;";
  line "}";
  Buffer.contents b;;

(* serialization and deserialization by type *)

let native_gen_io tys =
  let b = Buffer.create 4096 in
  let line s = Buffer.add_string b s; Buffer.add_char b '\n' in
  let names = ref [] in
  let todo = ref [] in
  let name ty =
    try assoc ty !names with Failure _ ->
    let n = string_of_int (length !names) in
    names := (ty,n) :: !names; todo := ty :: !todo; n in
  let table = native_datatypes () in
  let gen ty =
    let n = assoc ty !names in
    match ty with
      Tyapp("num",[]) | Tyapp("bool",[]) ->
        line ("unsigned ds" ^ n ^ "()\n{\n  return r_deser_num();\n}\n");
        line ("unsigned se" ^ n ^ "(unsigned v)\n{\n" ^
              "  return r_ser_num(v);\n}\n")
    | Tyapp("prod",[x;y]) ->
        let nx = name x and ny = name y in
        line ("unsigned ds" ^ n ^ "()\n{\n  unsigned x, y, p;");
        line "  r_in();";
        line ("  x = ds" ^ nx ^ "();");
        line ("  y = ds" ^ ny ^ "();");
        line "  p = r_alloc(3);\n  a[p] = 4;\n  a[p + 1] = x;";
        line "  a[p + 2] = y;\n  return p << 2;\n}\n";
        line ("unsigned se" ^ n ^ "(unsigned v)\n{");
        line "  r_out(1);";
        line ("  se" ^ nx ^ "(a[(v >> 2) + 1]);");
        line ("  se" ^ ny ^ "(a[(v >> 2) + 2]);");
        line "  return 0;\n}\n"
    | Tyapp(tn,_) ->
        let cs,_ = try assoc tn table with Failure _ ->
          failwith ("native: no datatype " ^ tn) in
        let cs = map (fun (c,_) ->
          let res = snd (splitlist dest_fun_ty (type_of c)) in
          let c = inst (type_match res ty []) c in
          fst (splitlist dest_fun_ty (type_of c))) cs in
        let maxn = itlist (fun tys k -> max k (length tys)) cs 0 in
        let xs = map (fun i -> "x" ^ string_of_int i) (1--maxn) in
        line ("unsigned ds" ^ n ^ "()\n{");
        line ("  unsigned k, p" ^
              String.concat "" (map (fun x -> ", " ^ x) xs) ^ ";");
        line "  if ((a[a[G_IP]] & 1) == 0)\n    return r_deser_num();";
        line "  r_in();\n  k = r_deser_num() >> 2;";
        List.iteri (fun k tys ->
          if tys <> [] then begin
            let m = length tys in
            line (Printf.sprintf "  if (k == %d) {" k);
            List.iteri (fun i t ->
              if i < m - 1 then line "    r_in();";
              line (Printf.sprintf "    x%d = ds%s();" (i + 1) (name t)))
              tys;
            line (Printf.sprintf "    p = r_alloc(%d);" (m + 1));
            line (Printf.sprintf "    a[p] = %s;" (native_hdr k m));
            List.iteri (fun i _ -> line (Printf.sprintf
              "    a[p + %d] = x%d;" (i + 1) (i + 1))) tys;
            line "    return p << 2;\n  }"
          end) cs;
        line "  halt(5);\n  return 0;\n}\n";
        line ("unsigned se" ^ n ^ "(unsigned v)\n{");
        line "  unsigned p, k;";
        line "  while (1) {";
        line "    if ((v & 3) != 0)\n      return r_ser_num(v);";
        line "    p = v >> 2;\n    k = a[p] >> 33;";
        line "    r_out(1);\n    r_ser_num((k << 2) + 1);";
        List.iteri (fun k tys ->
          if tys <> [] then begin
            let m = length tys in
            line (Printf.sprintf "    if (k == %d) {" k);
            List.iteri (fun i t ->
              if i < m - 1 then begin
                line "      r_out(1);";
                line (Printf.sprintf "      se%s(a[p + %d]);" (name t) (i + 1))
              end else if t = ty then begin
                line (Printf.sprintf "      v = a[p + %d];" (i + 1));
                line "      continue;"
              end else begin
                line (Printf.sprintf "      se%s(a[p + %d]);"
                        (name t) (i + 1));
                line "      return 0;"
              end) tys;
            line "    }"
          end) cs;
        line "    halt(5);\n  }\n  return 0;\n}\n"
    | _ -> failwith "native: type" in
  List.iter (fun ty -> ignore (name ty)) tys;
  let rec loop () =
    match !todo with
      [] -> ()
    | ty::rest -> todo := rest; gen ty; loop () in
  loop ();
  Buffer.contents b,(fun ty -> assoc ty !names);;

(* ------------------------------------------------------------------------- *)
(* Building a program: the C text, cc.py, the code words.                    *)
(* ------------------------------------------------------------------------- *)

let native_heap = ref 33554432;;        (* words of the C array *)
let native_frames = ref 2097152;;       (* of which the frame stack *)
let native_stack = ref 2097152;;        (* words of the stack of cc.py *)

let native_root =
  ref (let d = Sys.getcwd () in
       if Filename.basename d = "hol" then Filename.dirname d else d);;

let native_keep = ref false;;           (* keep the generated files *)

let native_read_file f =
  let c = open_in_bin f in
  let s = really_input_string c (in_channel_length c) in
  close_in c; s;;

type nprog = { pcode : term; psize : term; pvars : term list;
               pinp : term; penc : term; pasm : term; pinj : term;
               plen : thm; pplace : (term * term * thm) list ref };;

let native_compile eqs vars t0 =
  native_counter := 0;
  native_funs := []; native_closures := []; native_table := [];
  native_ctors := native_constructor_table ();
  let user = flat (map native_clauses eqs) in
  let defaults = flat (map native_clauses native_default_eqs) in
  let names = setify (map (fun (n,_,_) -> n) user) in
  let group l n = map (fun (_,a,r) -> a,r)
                    (filter (fun (m,_,_) -> m = n) l) in
  native_eqs :=
    map (fun n -> n,group user n) names @
    map (fun n -> n,group defaults n)
      (subtract (setify (map (fun (n,_,_) -> n) defaults)) names);
  (* the entry: a function of the data variables *)
  let entry = "entry" in
  native_table := [entry,(entry,length vars)];
  let params = map (fun i -> "p" ^ string_of_int i) (0--(length vars - 1)) in
  let env = map (fun v -> v,native_fresh (fst (dest_var v))) vars in
  let e = native_tr env t0 in
  let fe = { nname = entry; nparams = params;
             nclauses = [map (fun (_,c) -> Pvar c) env,e] } in
  native_funs := (entry,fe) :: !native_funs;
  let funs = rev !native_funs in
  (* constants without arguments are evaluated once: their values are in    *)
  (* cells at the bottom of the frame stack (roots of the collector, 0 until *)
  (* computed)                                                               *)
  let cafs = filter (fun (c,f) -> f.nparams = [] && c <> entry) funs in
  let ncaf = length cafs in
  let gen (c,f) =
    try
      let i = index c (map fst cafs) in
      native_gen_fun { f with nname = c ^ "_c" } ^ "\n" ^
      Printf.sprintf "unsigned %s()\n{\n  if (a[G_SSBASE + %d] == 0)\n    \
                      a[G_SSBASE + %d] = %s_c();\n  \
                      return a[G_SSBASE + %d];\n}\n" c i i c i
    with Failure _ -> native_gen_fun f in
  let rty = type_of t0 in
  let io,ioname = native_gen_io (rty :: map type_of vars) in
  (* the array: input, the two semispaces, the frame stack, the globals *)
  let h = !native_heap in
  let g = h - 64 in
  let ssbase = g - !native_frames in
  let table = ["G_HP",string_of_int g; "G_LIM",string_of_int (g + 1);
               "G_IP",string_of_int (g + 2); "G_SP",string_of_int (g + 3);
               "G_SSMAX",string_of_int (g + 4);
               "G_GCLIM",string_of_int (g + 5);
               "G_SPACE",string_of_int (g + 6);
               "G_OTHER",string_of_int (g + 7);
               "G_SEMI",string_of_int (g + 8);
               "G_ARGS",string_of_int (g + 16);
               "G_SSBASE",string_of_int ssbase; "G_SSEND",string_of_int g]
  in
  let rt = native_read_file (Filename.concat !native_root
                               "hol/native_runtime.c") in
  let main =
    let b = Buffer.create 1024 in
    let line s = Buffer.add_string b s; Buffer.add_char b '\n' in
    let xs = map (fun i -> "x" ^ string_of_int i) (1--length vars) in
    line "unsigned main()";
    line "{";
    line ("  unsigned m_r, m_o, m_n, m_i, m_s" ^
          String.concat "" (map (fun x -> ", " ^ x) xs) ^ ";");
    line "  m_i = r_inlen();";
    line "  m_s = (G_SSBASE - m_i) >> 1;";
    line "  a[G_SEMI] = m_s;";
    line "  a[G_SPACE] = m_i;";
    line "  a[G_OTHER] = m_i + m_s;";
    line "  a[G_HP] = m_i;";
    line "  a[G_LIM] = m_i + m_s;";
    line "  a[G_GCLIM] = m_i + m_s - (m_s >> 2);";
    line (Printf.sprintf "  a[G_SP] = G_SSBASE + %d;" ncaf);
    line (Printf.sprintf "  a[G_SSMAX] = G_SSBASE + %d;" ncaf);
    line "  a[G_IP] = 0;";
    let n = length vars in
    List.iteri (fun i (x,v) ->
      if i < n - 1 then line "  r_in();";
      line (Printf.sprintf "  %s = ds%s();" x (ioname (type_of v))))
      (zip xs vars);
    let xa = Array.of_list xs in
    for i = 4 to n - 1 do
      line (Printf.sprintf "  a[G_ARGS + %d] = %s;" (i - 4) xa.(i))
    done;
    line ("  m_r = entry(" ^ String.concat ", "
            (Array.to_list (Array.sub xa 0 (min n 4))) ^ ");");
    line "  m_o = a[G_HP];";
    line ("  se" ^ ioname rty ^ "(m_r);");
    line "  m_n = a[G_HP] - m_o;";
    line "  for (m_i = 0; m_i < m_n; m_i++)";
    line "    a[1 + m_i] = a[m_o + m_i];";
    line "  a[0] = m_n;";
    line "  return 0;";
    line "}";
    Buffer.contents b in
  let text =
    "static unsigned a[" ^ string_of_int h ^ "] = {0};\n\n" ^
    native_subst_ids table (rt ^ "\n" ^ native_gen_apply () ^ "\n" ^
      String.concat "\n" (map gen funs) ^ "\n" ^
      io ^ main) in
  let dir = Filename.concat !native_root "build/native" in
  ignore (Sys.command ("mkdir -p " ^ Filename.quote dir));
  let base = Filename.concat dir
               (Printf.sprintf "p%d" (Hashtbl.hash text)) in
  let c = open_out (base ^ ".c") in
  output_string c text; close_out c;
  let cmd = Printf.sprintf "python3 -I %s --stack %d --hol %s %s %s"
    (Filename.quote (Filename.concat !native_root "tools/cc.py"))
    !native_stack (Filename.quote (base ^ ".hol"))
    (Filename.quote (base ^ ".c")) (Filename.quote (base ^ ".s")) in
  if Sys.command cmd <> 0 then failwith ("native: cc.py failed on " ^ base);
  let lines = Array.of_list (String.split_on_char '\n'
                (native_read_file (base ^ ".hol"))) in
  if not !native_keep then
    List.iter (fun e -> try Sys.remove (base ^ e) with Sys_error _ -> ())
      [".c"; ".s"; ".hol"];
  let size = int_of_string lines.(0) in
  let ncode = int_of_string lines.(2) in
  let code = map (fun i -> mk_numeral (num_of_string lines.(3 + i)))
               (0--(ncode - 1)) in
  let code_tm = mk_list(code,`:num`) in
  let size_tm = mk_numeral (num size) in
  let cpair x y = mk_comb(mk_comb(`Cpair`,x),y) in
  let encs = map (fun v -> mk_comb(native_enc (type_of v),v)) vars in
  let inp = if encs = [] then `Cnum 0` else end_itlist cpair encs in
  let enc = native_enc rty in
  let asm = list_mk_forall(vars,
              list_mk_comb(`ARM_CODE_OK`,[code_tm; size_tm; inp;
                                          mk_comb(enc,t0)])) in
  let x = mk_var("x",rty) and y = mk_var("y",rty) in
  let ser t = mk_comb(`SER`,mk_comb(enc,t)) in
  let inj = list_mk_forall([x;y],mk_imp(mk_eq(ser x,ser y),mk_eq(x,y))) in
  let len = native_length_conv (mk_comb(`LENGTH:num list->num`,code_tm)) in
  { pcode = code_tm; psize = size_tm; pvars = vars; pinp = inp; penc = enc;
    pasm = asm; pinj = inj; plen = len; pplace = ref [] };;

(* ------------------------------------------------------------------------- *)
(* The data of a term: its maximal closed value subterms of a type with an   *)
(* encoder.                                                                  *)
(* ------------------------------------------------------------------------- *)

let native_is_value tm =
  let ctors = native_constructor_table () in
  let rec value tm =
    is_numeral tm || tm = native_t_T || tm = native_t_F ||
    (match strip_comb tm with
       Const(",",_),[x;y] -> value x && value y
     | Const(c,_),args ->
         (try let _,n,_ = assoc c ctors in
              n = length args && forall value args
          with Failure _ -> false)
     | _ -> false) in
  value tm;;

let native_abstract tm =
  let avoid = ref (variables tm) in
  let data = ref [] in
  let rec go tm =
    if native_is_value tm && can native_enc (type_of tm) then
      (try rev_assoc tm !data with Failure _ ->
         let v = variant !avoid
                   (mk_var("x" ^ string_of_int (length !data + 1),
                           type_of tm)) in
         avoid := v :: !avoid;
         data := (v,tm) :: !data; v)
    else match tm with
        Comb(f,x) -> mk_comb(go f,go x)
      | Abs(v,b) -> mk_abs(v,go b)
      | _ -> tm in
  let t0 = go tm in
  let data = rev !data in
  t0,map fst data,map snd data;;

(* ------------------------------------------------------------------------- *)
(* The glue: everything below is kernel inferences at each call.             *)
(* ------------------------------------------------------------------------- *)

(* the instance of a definition c x1 ... xn <=> ... at the given arguments *)
(* (by matching: the order of the quantifiers is not that of the xi)      *)

let native_def def args =
  let c = fst (strip_comb (lhs (snd (strip_forall (concl def))))) in
  PART_MATCH lhs def (list_mk_comb(c,args));;

let native_cache =
  ref ([] : ((string list * string * (int * int * int)) * nprog) list);;

let native_place prog c0 b0 =
  try let _,_,th = find (fun (c,b,_) -> c = c0 && b = b0) !(prog.pplace)
      in th
  with Failure _ ->
  let th = native_def (arm_def "ARM_PLACE") [prog.pcode; prog.psize; c0; b0]
  in
  (* SUBS_CONV, not a rewrite: a term net of LENGTH code would recurse    *)
  (* along the whole code list                                            *)
  let th = CONV_RULE (RAND_CONV (SUBS_CONV[prog.plen] THENC
                                 NUM_REDUCE_CONV)) th in
  let th = EQT_ELIM th in
  prog.pplace := (c0,b0,th) :: !(prog.pplace);
  th;;

let native_errors =
  [1,"no equation matches"; 2,"out of memory"; 3,"bad closure";
   5,"bad input"; 98,"stack overflow"];;

let native_times = ref (0.0,0.0,0.0);;

let NATIVE_CONV eqs tm =
  if frees tm <> [] then failwith "NATIVE_CONV: free variables" else
  let t0,vars,datas = native_abstract tm in
  let key = (map (string_of_term o concl) eqs,
             string_of_term (list_mk_abs(vars,t0)),
             (!native_heap,!native_frames,!native_stack)) in
  let ta = Unix.gettimeofday () in
  let prog = try assoc key !native_cache with Failure _ ->
    let p = native_compile eqs vars t0 in
    native_cache := (key,p) :: !native_cache; p in
  let tb = Unix.gettimeofday () in
  let code = prog.pcode and size = prog.psize in
  let inp = vsubst (zip datas vars) prog.pinp in
  let outp = mk_comb(prog.penc,tm) in
  let th_cv = native_cv_conv inp in
  let th_in = TRANS (AP_TERM native_t_ser th_cv)
                (native_ser (rand (concl th_cv))) in
  let dlist = rand (concl th_in) in
  let th_ok = EQ_MP (native_def ARM_CODE_OK [code; size; inp; outp])
                (SPECL datas (ASSUME prog.pasm)) in
  let safe = EQ_MP (AP_TERM (list_mk_comb(native_t_safe,[code; size])) th_in)
               (CONJUNCT1 th_ok) in
  let safe = EQ_MP (native_def ARM_SAFE [code; size; dlist]) safe in
  let th_run = ARM_COMPUTE safe native_t_out0 native_t_b in
  let tc = Unix.gettimeofday () in
  let _,ex = dest_exists (concl th_run) in
  let _,body = dest_exists ex in
  let ini,regs,words =
    match conjuncts body with
      [a;_;_;d;_;f] -> a,d,f
    | _ -> failwith "NATIVE_CONV" in
  let r0 = match dest_list (rand regs) with
      [p] -> dest_numeral (rand p)
    | _ -> failwith "NATIVE_CONV" in
  if r0 <>/ num 0 then
    failwith ("NATIVE_CONV: the program halted with " ^ string_of_num r0 ^
              (try " (" ^ assoc (Num.int_of_num r0) native_errors ^ ")"
               with Failure _ -> ""));
  let ini_args = snd (strip_comb ini) in
  let c0 = el 1 ini_args and b0 = el 4 ini_args in
  let w_tm = rand words in
  let place = native_place prog c0 b0 in
  let serout = mk_comb(native_t_ser,outp) in
  let corr = EQ_MP (AP_THM (AP_TERM (list_mk_comb(native_t_correct,
                                                  [code; size]))
                              th_in) serout) (CONJUNCT2 th_ok) in
  let th_eq = MP (INST (zip [code; size; dlist; serout; c0; b0; w_tm]
                          native_result_vars) native_result)
                (end_itlist CONJ [th_run; place; corr]) in
  (* the value, decoded and checked *)
  let ws = map dest_numeral (dest_list w_tm) in
  let v = native_decode (type_of tm) ws in
  let th_cv' = native_cv_conv (mk_comb(prog.penc,v)) in
  let th_out = TRANS (AP_TERM native_t_ser th_cv')
                 (native_ser (rand (concl th_cv'))) in
  if rand (concl th_out) <> w_tm then failwith "NATIVE_CONV: decoding";
  let th = MP (SPECL [tm; v] (ASSUME prog.pinj))
              (TRANS th_eq (SYM th_out)) in
  let td = Unix.gettimeofday () in
  native_times := (tb -. ta,tc -. tb,td -. tc);
  th;;
