(* ========================================================================= *)
(* The data of the program for (4.4), checked by evaluation in the logic:    *)
(* the lists of the 633 configurations (INDEXED) and the 67 rules (RULED);   *)
(* the case distinction needs no check.  MAIN_DATA is what main gives.       *)
(* ========================================================================= *)

needs "rsst_32.ml";;
needs "rsst_cases.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The words of the array one by one: cw_cells.(k) is |- A k = the word k,   *)
(* under the hypothesis SUF A 0 data.                                        *)
(* ------------------------------------------------------------------------- *)

let cw_words = Array.map (fun t -> Num.int_of_num (dest_numeral t)) cw_data;;

let cw_list = cc_mk_list `:num` (Array.to_list cw_data);;

let cw_num = tb_memo mk_small_numeral;;

let cw_succ =
  tb_memo (fun k -> NUM_ADD_CONV (mk_binop `(+):num->num->num` (cw_num k)
                                    (cw_num 1)));;

let cw_tables = cw_words.(162);;

let cw_cells =
  let hd_th,tl_th = (CONJ_PAIR o prove)
   (`(SUF A k (CONS h t) ==> A k = h) /\
     (SUF A k (CONS h t) ==> k + 1 = n ==> SUF A n t)`,
    REWRITE_TAC[SUF_CONS] THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
    STRIP_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]) in
  let k = `k:num` and h = `h:num` and t = `t:num list` and n = `n:num` in
  let suf = `SUF A 0` in
  let cells = Array.make (cw_tables + 1) TRUTH in
  let rec go i th =
    if i > cw_tables then () else
    let x,r = dest_cons (rand(concl th)) in
    let inst = [cw_num i,k; x,h; r,t] in
    cells.(i) <- MP (INST inst hd_th) th;
    go (i + 1) (tb_mps (INST ((cw_num (i + 1),n) :: inst) tl_th)
                       [th; cw_succ i]) in
  go 0 (ASSUME (mk_comb(suf,cw_list)));
  cells;;

(* |- SUF A p l, for the n words from p on *)

let cw_segment =
  let nil,cons = (CONJ_PAIR o prove)
   (`SUF A k [] /\
     (A k = h ==> k + 1 = n ==> SUF A n t ==> SUF A k (CONS h t))`,
    REWRITE_TAC[SUF_CONS] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUF; LENGTH; LT];
      REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[]]) in
  let k = `k:num` and h = `h:num` and t = `t:num list` and n = `n:num` in
  let rec go p m =
    if m = 0 then INST [cw_num p,k] nil else
    let th = go (p + 1) (m - 1) and c = cw_cells.(p) in
    tb_mps (INST [cw_num p,k; rand(concl c),h; rand(concl th),t;
                  cw_num (p + 1),n] cons) [c; cw_succ p; th] in
  go;;

(* ------------------------------------------------------------------------- *)
(* The configurations: INDEXED.                                              *)
(* ------------------------------------------------------------------------- *)

let CONF_MEMBERS =
  let ty = type_of(hd rsst_configurations) in
  let lem = (prove
   (`(!x:B. MEM x (CONS h t) ==> MEM x l)
     ==> MEM h l /\ (!x. MEM x t ==> MEM x l)`,REWRITE_TAC[MEM] THEN
    MESON_TAC[])) in
  let lem = INST_TYPE [ty,`:B`] lem in
  let start = prove
   (`(l:B list) = m ==> !x. MEM x m ==> MEM x l`,SIMP_TAC[]) in
  let h = mk_var("h",ty) and t = mk_var("t",mk_type("list",[ty]))
  and l = mk_var("l",mk_type("list",[ty])) in
  let good = lhand(concl GOOD) in
  let lem = INST [good,l] lem in
  let rec go th m acc =
    if not (is_comb m) then List.rev acc else
    let x,r = dest_cons m in
    let a,b = CONJ_PAIR (MP (INST [x,h; r,t] lem) th) in
    go b r (a :: acc) in
  Array.of_list (go (MATCH_MP start GOOD) (rand(concl GOOD)) []);;

let ENTRY_MAKE = prove
 (`A p = w ==> A p1 = m ==> A p2 = nt ==> SUF A p3 tris ==> A q = np ==>
   SUF A q1 pairs ==> LENGTH tris = nt ==> LENGTH pairs = np ==>
   p + 1 = p1 ==> p1 + 1 = p2 ==> p2 + 1 = p3 ==> p3 + nt = q ==>
   q + 1 = q1 ==> nt + (np + 4) = w ==> p + w = s ==>
   (s < 200000 /\ ~(m = 0) /\ m < 32 /\ ~(dx = 0) /\ ~(dy = 0)) ==>
   ALL (\t. t < 18446744073709551616) tris ==>
   MEM C GOOD ==> CONF_SEEN C (dx,dy,tris,pairs) od
   ==> ENTRY_IN A dx dy p (m,C,tris,pairs,od)`,
  REPEAT DISCH_TAC THEN REWRITE_TAC[ENTRY_IN; SUF_CONS; SUF_APPEND] THEN
  ASM_REWRITE_TAC[ADD_ASSOC] THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN ASM_REWRITE_TAC[]);;

let ENTRIES_NIL,ENTRIES_MORE = (CONJ_PAIR o prove)
 (`(A p = 0 ==> p < 200000 ==> ENTRIES_IN A dx dy p []) /\
   (ENTRY_IN A dx dy p e ==> A p = w ==> p + w = s ==>
    ENTRIES_IN A dx dy s l ==> ENTRIES_IN A dx dy p (CONS e l))`,
  REWRITE_TAC[ENTRIES_IN] THEN CONJ_TAC THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[]);;

let cw_small_words =
  let nil,cons = (CONJ_PAIR o prove)
   (`ALL (\t. t < 18446744073709551616) [] /\
     ((h < 18446744073709551616 <=> T) ==>
      ALL (\t. t < 18446744073709551616) t ==>
      ALL (\t. t < 18446744073709551616) (CONS h t))`,
    SIMP_TAC[ALL]) in
  let h = `h:num` and t = `t:num list`
  and less = `(<):num->num->bool` and top = `18446744073709551616` in
  let lt = tb_memo (fun x -> NUM_LT_CONV (mk_binop less x top)) in
  fun tm -> List.fold_left (fun th (x,tl) ->
      tb_mps (INST [x,h; tl,t] cons) [lt x; th]) nil (list_tails tm);;

let cw_plus = `(+):num->num->num`;;

let cw_entry (p,(k,_,_,_,_,_)) =
  let seen = conf_seen.(k) in
  let f,od = dest_comb (concl seen) in
  let f,e = dest_comb f in
  let dx,e = dest_pair e in
  let dy,e = dest_pair e in
  let tris,pairs = dest_pair e in
  let c0 = cw_cells.(p) and c1 = cw_cells.(p + 1)
  and c2 = cw_cells.(p + 2) in
  let nt = cw_words.(p + 2) in
  let q = p + 3 + nt in
  let c3 = cw_cells.(q) in
  let np = cw_words.(q) in
  let w = cw_words.(p) in
  let add a b = NUM_ADD_CONV (mk_binop cw_plus (cw_num a) (cw_num b)) in
  let len l = WORD_LENGTH_CONV (mk_comb(`LENGTH:num list->num`,l)) in
  let sum = TRANS (AP_TERM (mk_comb(cw_plus,cw_num nt)) (add np 4))
                  (add nt (np + 4)) in
  let r c = rand(concl c) in
  let s = cw_num (p + w) in
  let cond = EQT_ELIM (NUM_REDUCE_CONV (vsubst
    [s,`s:num`; r c1,`m:num`; dx,`dx:num`; dy,`dy:num`]
    `s < 200000 /\ ~(m = 0) /\ m < 32 /\ ~(dx = 0) /\ ~(dy = 0)`)) in
  let conf = List.nth rsst_configurations k in
  tb_mps (INST [cw_num p,`p:num`; r c0,`w:num`; cw_num (p + 1),`p1:num`;
      r c1,`m:num`; cw_num (p + 2),`p2:num`; r c2,`nt:num`;
      cw_num (p + 3),`p3:num`; tris,`tris:num list`; cw_num q,`q:num`;
      r c3,`np:num`; cw_num (q + 1),`q1:num`; pairs,`pairs:num list`;
      s,`s:num`; dx,`dx:num`; dy,`dy:num`; od,`od:num list`;
      conf,mk_var("C",type_of conf)] ENTRY_MAKE)
    [c0; c1; c2; cw_segment (p + 3) nt; c3; cw_segment (q + 1) np;
     len tris; len pairs; cw_succ p; cw_succ (p + 1); cw_succ (p + 2);
     add (p + 3) nt; cw_succ q; sum; add p w; cond; cw_small_words tris;
     CONF_MEMBERS.(k); seen],c0,add p w;;

let cw_below p =
  EQT_ELIM (NUM_LT_CONV (mk_binop `(<):num->num->bool` (cw_num p)
                           `200000`));;

let cw_entries dx dy p es =
  let a = [dx,`dx:num`; dy,`dy:num`] in
  let rec go p es =
    match es with
      [] -> tb_mps (INST ((cw_num p,`p:num`) :: a) ENTRIES_NIL)
              [cw_cells.(p); cw_below p]
    | (p,_ as e)::es ->
        let en,c,s = cw_entry e in
        let q = p + cw_words.(p) in
        let th = go q es in
        let ty = `:num#(num#(num#num)list#(num list)list)#(num list)#
                   (num list)#(num list)` in
        tb_mps (INST ((cw_num p,`p:num`) :: (rand(concl en),mk_var("e",ty))
                      :: (rand(concl c),`w:num`) :: (cw_num q,`s:num`)
                      :: (rand(concl th),mk_var("l",mk_type("list",[ty])))
                      :: a) ENTRIES_MORE) [en; c; s; th] in
  go p es;;

(* the table of the lists, 0 where a degree is 0 *)

let cw_index =
  let lem = prove
   (`(k = n) ==> A n = p ==> ENTRIES_IN A i j p l
     ==> ?l. ENTRIES_IN A i j (A (k:num)) l`,
    REPEAT DISCH_TAC THEN EXISTS_TAC
     `l:(num#(num#(num#num)list#(num list)list)#(num list)#
         (num list)#(num list))list` THEN ASM_REWRITE_TAC[]) in
  Array.init 81 (fun x ->
    let i = x / 9 and j = x mod 9 in
    let p,es = try let _,_,p,es = List.find (fun (a,b,_,_) -> a = i && b = j)
                                   conf_lists in p,es
               with Not_found -> cw_words.(16 * i + j),[] in
    let th = cw_entries (cw_num i) (cw_num j) p es in
    let k = vsubst [cw_num i,`i:num`; cw_num j,`j:num`] `16 * i + j` in
    MATCH_MP (MATCH_MP (MATCH_MP lem (NUM_REDUCE_CONV k))
                       cw_cells.(16 * i + j)) th);;

let CELLS_INDEXED =
  let cases = prove
   (`(!i j. i <= 8 /\ j <= 8 ==> P i j) <=>
     (!i. i < 9 ==> !j. j < 9 ==> P i j)`,
    REWRITE_TAC[ARITH_RULE `i <= 8 <=> i < 9`] THEN MESON_TAC[]) in
  let goal = mk_comb(`INDEXED`,`A:num->num`) in
  let th = (REWRITE_CONV[INDEXED] THENC REWR_CONV cases THENC
            EXPAND_CASES_CONV THENC
            ONCE_DEPTH_CONV EXPAND_CASES_CONV) goal in
  EQ_MP (SYM th)
   (end_itlist CONJ (map (fun i -> end_itlist CONJ
     (map (fun j -> cw_index.(9 * i + j)) (0--8))) (0--8)));;

(* ------------------------------------------------------------------------- *)
(* The rules.                                                                *)
(* ------------------------------------------------------------------------- *)

let RULES_NIL,RULES_MORE = (CONJ_PAIR o prove)
 (`(A c = 0 ==> c < 200000 ==> RULES_AT A c []) /\
   (A c = w ==> LENGTH r = w ==> ~(w = 0) ==> c + 1 = d ==> SUF A d r ==>
    c + w = e ==> e < 200000 ==> ALL (\t. t < 18446744073709551616) r ==>
    e + 1 = f ==> RULES_AT A f l ==> RULES_AT A c (CONS r l))`,
  REWRITE_TAC[RULES_AT] THEN CONJ_TAC THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[ADD_ASSOC]);;

let cw_nonzero =
  tb_memo (fun w -> EQT_ELIM(NUM_REDUCE_CONV
    (vsubst [cw_num w,`w:num`] `~(w = 0)`)));;

let rec cw_rules c =
  let w = cw_words.(c) in
  if w = 0 then
    tb_mps (INST [cw_num c,`c:num`] RULES_NIL) [cw_cells.(c); cw_below c]
  else
    let seg = cw_segment (c + 1) w and th = cw_rules (c + w + 1) in
    let r = rand(concl seg) in
    tb_mps (INST [cw_num c,`c:num`; cw_num w,`w:num`; r,`r:num list`;
        cw_num (c + 1),`d:num`; cw_num (c + w),`e:num`;
        cw_num (c + w + 1),`f:num`; rand(concl th),`l:(num list)list`]
        RULES_MORE)
      [cw_cells.(c); WORD_LENGTH_CONV (mk_comb(`LENGTH:num list->num`,r));
       cw_nonzero w; cw_succ c; seg;
       NUM_ADD_CONV (mk_binop cw_plus (cw_num c) (cw_num w));
       cw_below (c + w); cw_small_words r; cw_succ (c + w); th];;

let RULES_160 = cw_rules cw_words.(160);;
let RULES_161 = cw_rules cw_words.(161);;

(* each item is what the word says *)

let ITEM_CONV =
  let eval = REWRITE_CONV[ITEM_IS; BITAT] THENC NUM_REDUCE_CONV THENC
    ONCE_DEPTH_CONV EXPAND_CASES_CONV THENC NUM_REDUCE_CONV in
  tb_memo eval;;

let ALL2_CONV =
  let nil,cons = (CONJ_PAIR o prove)
   (`(ALL2 (R:B->C->bool) [] [] <=> T) /\
     (ALL2 R (CONS x s) (CONS y t) <=> R x y /\ ALL2 R s t)`,
    REWRITE_TAC[ALL2]) in
  let both = prove(`(p <=> T) ==> (q <=> T) ==> (p /\ q <=> T)`,
                   SIMP_TAC[]) in
  let rec conv f tm =
    if is_comb (rand tm) then
      let th = REWR_CONV cons tm in
      let a,b = dest_conj (rand(concl th)) in
      TRANS th (MATCH_MP (MATCH_MP both (f a)) (conv f b))
    else REWR_CONV nil tm in
  conv;;

let cw_items name rules =
  let eq = `ALL2 (ALL2 ITEM_IS)` in
  let tm = mk_comb(mk_comb(eq,rand(concl rules)),rand(concl name)) in
  let th = EQT_ELIM (ALL2_CONV (ALL2_CONV ITEM_CONV) tm) in
  EQ_MP (AP_TERM (rator tm) (SYM name)) th;;

let ITEMS_160 = cw_items INLETS RULES_160;;
let ITEMS_161 = cw_items OUTLETS RULES_161;;

(* ------------------------------------------------------------------------- *)
(* The rest of the array is 0 at the start.                                  *)
(* ------------------------------------------------------------------------- *)

let cw_len = WORD_LENGTH_CONV (mk_comb(`LENGTH:num list->num`,cw_list));;

let CELLS_RULED =
  let len = REWRITE_CONV[LENGTH] THENC NUM_REDUCE_CONV in
  let rs1 = rand(concl RULES_160) and rs2 = rand(concl RULES_161) in
  let small rs = prove(list_mk_comb(`(<=):num->num->bool`,
      [mk_comb(`LENGTH:(num list)list->num`,rs); `67`]),
    CONV_TAC(LAND_CONV len THENC NUM_REDUCE_CONV)) in
  let th = SPECL [`A:num->num`; rs1; rs2] RULED in
  let at k th = EQ_MP (SYM (AP_THM (AP_TERM `RULES_AT (A:num->num)`
                 cw_cells.(k)) (rand(concl th)))) th in
  EQ_MP (SYM th) (end_itlist CONJ
    [at 160 RULES_160; at 161 RULES_161; small rs1; small rs2]);;

let CELLS_TABLES =
  let rs1 = rand(concl RULES_160) and rs2 = rand(concl RULES_161) in
  let th = prove
   (`INDEXED A /\ RULED A rs1 rs2 /\ LENGTH (data:num list) <= 200000 /\
     (!i. LENGTH data <= i /\ i < 345536 ==> A i = 0)
     ==> TABLES_IN A rs1 rs2`,
    STRIP_TAC THEN ASM_REWRITE_TAC[TABLES_IN; SLOTS_64] THEN CONJ_TAC THEN
    REPEAT STRIP_TAC THENL
     [SUBGOAL_THEN `(A:num->num) (204100 + s) = 0`
       (fun th -> REWRITE_TAC[th; ARITH]);
      SUBGOAL_THEN `(A:num->num) (204200 + t) = 0`
       (fun th -> REWRITE_TAC[th; ARITH])] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC) in
  let th = INST [rs1,`rs1:(num list)list`; rs2,`rs2:(num list)list`;
                 cw_list,`data:num list`] th in
  let le = EQT_ELIM (TRANS (AP_THM (AP_TERM `(<=):num->num->bool` cw_len)
                              `200000`)
             (NUM_LE_CONV (mk_binop `(<=):num->num->bool`
                             (rand(concl cw_len)) `200000`))) in
  let z = ASSUME (rand(rand(rand(lhand(concl th))))) in
  MP th (CONJ CELLS_INDEXED (CONJ CELLS_RULED (CONJ le z)));;

(* what main gives for this data *)

let MAIN_DATA =
  let th = PART_MATCH (lhand o lhand) MAIN_WP (concl CELLS_TABLES) in
  let start = prove
   (`A 162 = k ==> k <= 160000 ==> A 162 <= 160000`,SIMP_TAC[]) in
  let c = cw_cells.(162) in
  let start = MP (MP (INST [rand(concl c),`k:num`] start) c)
    (EQT_ELIM (NUM_LE_CONV (mk_binop `(<=):num->num->bool`
                              (rand(concl c)) `160000`))) in
  GEN_ALL (DISCH_ALL
    (MP th (end_itlist CONJ [CELLS_TABLES; start; ITEMS_160; ITEMS_161])));;

type_invention_error := false;;
