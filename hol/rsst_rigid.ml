(* ========================================================================= *)
(* RSST: more checks by evaluation in the logic on the good configurations:  *)
(* all regions of a free completion but the infinite one are triangles, and  *)
(* the neighbours of a vertex of K that are in K determine where its other   *)
(* neighbours are (GOOD_RIGID).                                              *)
(* ========================================================================= *)

needs "rsst_good.ml";;
needs "rsst_surgery.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* A list of different elements as a cycle.                                  *)
(* ------------------------------------------------------------------------- *)

let NEXT_FROM_EL = prove
 (`!l (h:B) i. PAIRWISE (\x y. ~(x = y)) l /\ i < LENGTH l
     ==> NEXT_FROM h l (EL i l) =
         if i + 1 = LENGTH l then h else EL (i + 1) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[LENGTH; LT] THEN REWRITE_TAC[GSYM LT] THEN
  GEN_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[PAIRWISE; EL; HD; TL; NEXT_FROM; LT_SUC] THEN STRIP_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; ONE; SUC_INJ; EL; TL] THEN
    ASM_CASES_TAC `t:B list = []` THEN ASM_REWRITE_TAC[LENGTH] THEN
    ASM_REWRITE_TAC[GSYM LENGTH_EQ_NIL; EL] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LENGTH_EQ_NIL];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(h:B = EL i t)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ALL_EL]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `SUC i + 1 = SUC (i + 1)`; SUC_INJ; EL; TL]);;

let NEXT_IN_EL = prove
 (`!(l:B list) i. PAIRWISE (\x y. ~(x = y)) l /\ i < LENGTH l
     ==> NEXT_IN l (EL i l) = EL ((i + 1) MOD LENGTH l) l`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NEXT_IN; NEXT_FROM_EL] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[MOD_REFL; EL];
    ASM_SIMP_TAC[MOD_LT; ARITH_RULE
      `i < n /\ ~(i + 1 = n) ==> i + 1 < n`]]);;

let CYCLE_NEXT_IN = prove
 (`!l:B list. PAIRWISE (\x y. ~(x = y)) l
              ==> CYCLE (NEXT_IN l) {x | MEM x l}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CYCLE; IN_ELIM_THM] THEN
  SUBGOAL_THEN `!k i. i < LENGTH (l:B list)
    ==> FPOW (NEXT_IN l) k (EL i l) = EL ((i + k) MOD LENGTH l) l`
  ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[FPOW; ADD_CLAUSES; MOD_LT] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(LENGTH (l:B list) = 0)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NEXT_IN_EL; MOD_LT_EQ] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC[ADD1]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[MEM_EXISTS_EL] THEN X_GEN_TAC `x:B` THEN
    DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `(i + 1) MOD LENGTH (l:B list)` THEN
    ASM_SIMP_TAC[NEXT_IN_EL; MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MEM_EXISTS_EL] THEN MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC)
    (X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `(LENGTH (l:B list) - i) + j` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `i + (LENGTH (l:B list) - i) + j = 1 * LENGTH l + j`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[MOD_MULT_ADD] THEN ASM_SIMP_TAC[MOD_LT]);;

(* ------------------------------------------------------------------------- *)
(* The checks.  CORNERS: if y is after x in row v then x is after v in row y;*)
(* for a vertex of the ring (h = 0) not for the last and the first.  EXITS:  *)
(* the elements > r that are before one <= r.                                *)
(* ------------------------------------------------------------------------- *)

let CORNERS = define
 `(CORNERS (rows:(num list)list) v h [] <=> T) /\
  (CORNERS rows v h (CONS x t) <=>
     (if t = [] then h = 0 \/ NEXT_IN (EL (h - 1) rows) v = x
      else NEXT_IN (EL (HD t - 1) rows) v = x) /\ CORNERS rows v h t)`;;

let EXITS = define
 `(EXITS r h [] = []) /\
  (EXITS r h (CONS (x:num) t) =
     if r < x then if r < (if t = [] then h else HD t) then EXITS r h t
                   else CONS x (EXITS r h t)
     else EXITS r h t)`;;

let LOW = define
 `(LOW r [] = []) /\
  (LOW r (CONS (x:num) t) =
     if r < x then LOW r t else CONS x (LOW r t))`;;

(* no neighbour of a in l is larger than r, unless a is after it *)

let ALONE = new_definition
 `ALONE r rows l a <=>
    ALL (\y. if r < y then if NEXT_IN l y = a then T
                           else if MEM y (EL (a - 1) rows) then F else T
             else T) l`;;

let INNER_OK = new_definition
 `INNER_OK r rows l <=>
    LENGTH (EXITS r (HD l) l) <= 1 /\ EX (\x. r < x) l \/
    LENGTH (EXITS r (HD l) l) = 2 /\ LENGTH (LOW r l) = 2 /\
    ALL (ALONE r rows l) (EXITS r (HD l) l)`;;

let RIGID_ROW = new_definition
 `RIGID_ROW r rows u l <=>
    3 <= LENGTH l /\ PAIRWISE (\x y. ~(x = y)) l /\
    CORNERS rows u (if r < u then HD l else 0) l /\
    (if r < u then INNER_OK r rows l
     else HD l = RING_SUCC r u /\ r < HD (TL l))`;;

let RIGID_ROWS = define
 `(RIGID_ROWS r rows k [] <=> T) /\
  (RIGID_ROWS r rows k (CONS l t) <=>
     RIGID_ROW r rows k l /\ RIGID_ROWS r rows (k + 1) t)`;;

let RIGID = new_definition
 `RIGID (C:num#(num#num)list#(num list)list) <=>
    RIGID_ROWS (FST C) (SND (SND C)) 1 (SND (SND C))`;;

(* ------------------------------------------------------------------------- *)
(* The evaluation, in the same way as for FREE_OK.                           *)
(* ------------------------------------------------------------------------- *)

let CORNERS_RULES = prove
 (`CORNERS x v h [] /\ CORNERS x v 0 [z] /\
   (m + 1 = y ==> EL m x = CONS g s ==> NEXT_FROM g (CONS g s) v = z
    ==> CORNERS x v y [z]) /\
   (m + 1 = y ==> EL m x = CONS g s ==> NEXT_FROM g (CONS g s) v = z
    ==> CORNERS x v h (CONS y t) ==> CORNERS x v h (CONS z (CONS y t)))`,
  REWRITE_TAC[CORNERS; NOT_CONS_NIL; HD] THEN CONJ_TAC THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ADD_SUB; NEXT_IN] THEN
  DISCH_THEN SUBST1_TAC THEN SIMP_TAC[HD]);;

let EXITS_RULES = prove
 (`EXITS r h [] = [] /\
   ((r < x <=> F) ==> EXITS r h t = e ==> EXITS r h (CONS x t) = e) /\
   ((r < x <=> T) ==> (r < h <=> T) ==> EXITS r h [x] = []) /\
   ((r < x <=> T) ==> (r < h <=> F) ==> EXITS r h [x] = [x]) /\
   ((r < x <=> T) ==> (r < y <=> T) ==> EXITS r h (CONS y t) = e
    ==> EXITS r h (CONS x (CONS y t)) = e) /\
   ((r < x <=> T) ==> (r < y <=> F) ==> EXITS r h (CONS y t) = e
    ==> EXITS r h (CONS x (CONS y t)) = CONS x e)`,
  REWRITE_TAC[EXITS] THEN REPEAT CONJ_TAC THEN
  SIMP_TAC[EXITS; NOT_CONS_NIL; HD]);;

let EX_RULES = prove
 (`((r < x <=> T) ==> EX (\x. r < x) (CONS x t)) /\
   (EX (\x. r < x) t ==> EX (\x. r < x) (CONS x t))`,
  SIMP_TAC[EX]);;

let RIGID_RULES = prove
 (`(EXITS r h (CONS h t) = [] ==> EX (\x. r < x) (CONS h t)
    ==> INNER_OK r x (CONS h t)) /\
   (EXITS r h (CONS h t) = [a] ==> EX (\x. r < x) (CONS h t)
    ==> INNER_OK r x (CONS h t)) /\
   (EXITS r h (CONS h t) = [a;b] ==> LENGTH (LOW r (CONS h t)) = 2
    ==> ALONE r x (CONS h t) a ==> ALONE r x (CONS h t) b
    ==> INNER_OK r x (CONS h t)) /\
   ((r < u <=> T) ==> PAIRWISE (\x y. ~(x = y)) (CONS h (CONS b (CONS c t)))
    ==> CORNERS x u h (CONS h (CONS b (CONS c t)))
    ==> INNER_OK r x (CONS h (CONS b (CONS c t)))
    ==> RIGID_ROW r x u (CONS h (CONS b (CONS c t)))) /\
   ((r < u <=> F) ==> PAIRWISE (\x y. ~(x = y)) (CONS h (CONS b (CONS c t)))
    ==> CORNERS x u 0 (CONS h (CONS b (CONS c t)))
    ==> RING_SUCC r u = h ==> (r < b <=> T)
    ==> RIGID_ROW r x u (CONS h (CONS b (CONS c t)))) /\
   RIGID_ROWS r x k [] /\
   (k + 1 = m ==> RIGID_ROW r x k l ==> RIGID_ROWS r x m tt
    ==> RIGID_ROWS r x k (CONS l tt))`,
  REPLICATE_TAC 3 (CONJ_TAC THENL
   [REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[INNER_OK; HD; LENGTH; ALL] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC]) THEN
  REWRITE_TAC[RIGID_ROW; RIGID_ROWS; HD; TL; LENGTH;
              ARITH_RULE `3 <= SUC(SUC(SUC n))`] THEN
  SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN SIMP_TAC[]);;

let PAIRWISE_RULES = prove
 (`PAIRWISE (\x y:num. ~(x = y)) [] /\
   ((MEM h t <=> F) ==> PAIRWISE (\x y:num. ~(x = y)) t
    ==> PAIRWISE (\x y. ~(x = y)) (CONS h t))`,
  REWRITE_TAC[PAIRWISE] THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

let NEXT_HERE = prove
 (`(y = x <=> T) ==> NEXT_FROM (h:num) (CONS y (CONS z t)) x = z`,
  SIMP_TAC[NEXT_FROM; NOT_CONS_NIL; HD]);;

let RIGID_THM = prove
 (`RIGID_ROWS r x 1 x ==> RIGID (r,X,x)`,
  REWRITE_TAC[RIGID]);;

let rigid_compset =
  let cs = good_compset() in
  let low = prove
   (`(LOW r (CONS (x:num) t) = if r < x then LOW r t else CONS x (LOW r t))`,
    REWRITE_TAC[LOW]) in
  Compute.add_thms [CONJUNCT1 LOW; low; ALONE] cs; cs;;

let RIGID_PROVE =
  let num = mk_small_numeral and int = dest_small_numeral in
  let [r;x;xn;u;v;m;h;y;z;a;b;c;g;k;s;t;e;l;tt] =
    [`r:num`; `x:(num list)list`; `x:num`; `u:num`; `v:num`; `m:num`; `h:num`;
     `y:num`; `z:num`; `a:num`; `b:num`; `c:num`; `g:num`; `k:num`;
     `s:num list`; `t:num list`; `e:num list`; `l:num list`;
     `tt:(num list)list`] in
  let [c_nil;c_zero;c_last;c_cons] = CONJUNCTS CORNERS_RULES
  and [e_nil;e_low;e_in1;e_out1;e_in;e_out] = CONJUNCTS EXITS_RULES
  and [x_yes;x_no] = CONJUNCTS EX_RULES
  and [r0;r1;r2;r_in;r_ring;r_nil;r_cons] = CONJUNCTS RIGID_RULES
  and [p_nil;p_cons] = CONJUNCTS PAIRWISE_RULES in
  let plus = `(+):num->num->num` and less = `(<):num->num->bool`
  and one = `1` and zero = `0` and mem_tm = `MEM:num->num list->bool`
  and succ_tm = `RING_SUCC` and low_tm = `LENGTH (LOW r l) = 2`
  and alone_tm = `ALONE`
  and tt_tm = `T` and xs = `X:(num#num)list` in
  let conv = Compute.WEAK_CBV_CONV rigid_compset in
  let mps = List.fold_left MP in
  let rec next hh pp tm =
    let a,b = dest_cons tm in
    let eq = NUM_EQ_CONV (mk_eq(a,pp)) in
    if rand(concl eq) = tt_tm then
      if is_comb b then
        let z',t' = dest_cons b in
        MP (INST [a,y; pp,xn; hh,h; z',z; t',t] NEXT_HERE) eq
      else MP (INST [a,y; pp,xn; hh,h] good_next1) eq
    else
      let th = next hh pp b in
      mps (INST [a,y; pp,xn; hh,h; b,t; rand(concl th),z] good_next2)
          [eq; th] in
  let rec distinct tm =
    if not (is_comb tm) then p_nil else
    let a,b = dest_cons tm in
    mps (INST [a,h; b,t] p_cons)
        [NUM_MEM_CONV (list_mk_comb(mem_tm,[a;b])); distinct b] in
  fun tm ->
    let rr,xrows = dest_pair tm in
    let xss,rows = dest_pair xrows in
    let ri = int rr in
    let hyp = ASSUME (mk_eq(x,rows)) in
    let value th =
      let f = rator(lhand(concl th)) in TRANS (AP_TERM f hyp) th in
    let look = Array.of_list (map value (ROW_EL_CONVS rows)) in
    let nn = Array.length look in
    let nums = Array.init (nn + 2) num in
    let adds = Array.init (nn + 1) (fun k ->
      NUM_ADD_CONV (mk_binop plus nums.(k) one)) in
    let lts = Array.init (nn + 1) (fun k ->
      NUM_LT_CONV (mk_binop less rr nums.(k))) in
    let inner a = int a > ri and lt a = lts.(int a) in
    let corner vv yy =
      let j = int yy - 1 in
      let lk = look.(j) in
      let g',s' = dest_cons (rand(concl lk)) in
      let th = next g' vv (rand(concl lk)) in
      INST [nums.(j),m; g',g; s',s; vv,v; yy,y; rand(concl th),z],
      [adds.(j); lk; th] in
    let rec corners vv hh tm =
      let a',b' = dest_cons tm in
      if is_comb b' then
        let y',t' = dest_cons b' in
        let ins,ths = corner vv y' in
        MP (mps (INST [hh,h; t',t] (ins c_cons)) ths) (corners vv hh b')
      else if hh = zero then INST [vv,v; a',z] c_zero
      else let ins,ths = corner vv hh in mps (ins c_last) ths in
    let rec exits hh tm =
      if not (is_comb tm) then INST [rr,r; hh,h] e_nil else
      let a',b' = dest_cons tm in
      if is_comb b' then
        let y',t' = dest_cons b' in
        let th = exits hh b' in
        let e' = rand(concl th) in
        if not (inner a') then
          mps (INST [rr,r; hh,h; a',xn; b',t; e',e] e_low) [lt a'; th]
        else mps (INST [rr,r; hh,h; a',xn; y',y; t',t; e',e]
                    (if inner y' then e_in else e_out)) [lt a'; lt y'; th]
      else if not (inner a') then
        mps (INST [rr,r; hh,h; a',xn; b',t; b',e] e_low)
            [lt a'; INST [rr,r; hh,h] e_nil]
      else mps (INST [rr,r; hh,h; a',xn]
                  (if inner hh then e_in1 else e_out1)) [lt a'; lt hh] in
    let rec ex tm =
      let a',b' = dest_cons tm in
      if inner a' then MP (INST [rr,r; a',xn; b',t] x_yes) (lt a')
      else MP (INST [rr,r; a',xn; b',t] x_no) (ex b') in
    let alone hh t' a' =
      let row = mk_cons hh t' in
      let th = EQT_ELIM(conv (list_mk_comb(alone_tm,[rr;rows;row;a']))) in
      let eq = AP_THM (AP_THM (AP_TERM (mk_comb(alone_tm,rr)) hyp) row) a' in
      EQ_MP (SYM eq) th in
    let inner_ok tm =
      let h',t' = dest_cons tm in
      let th = exits h' tm in
      match dest_list (rand(concl th)) with
        [] -> mps (INST [rr,r; h',h; t',t] r0) [th; ex tm]
      | [a'] -> mps (INST [rr,r; h',h; t',t; a',a] r1) [th; ex tm]
      | [a';b'] ->
          mps (INST [rr,r; h',h; t',t; a',a; b',b] r2)
              [th; EQT_ELIM(conv (vsubst [rr,r; tm,l] low_tm));
               alone h' t' a'; alone h' t' b']
      | _ -> failwith "RIGID_PROVE" in
    let row ui tm =
      let uu = nums.(ui) in
      let h',t1 = dest_cons tm in
      let b',t2 = dest_cons t1 in
      let c',t3 = dest_cons t2 in
      let ins = INST [rr,r; uu,u; h',h; b',b; c',c; t3,t] in
      if ui > ri then
        mps (ins r_in) [lts.(ui); distinct tm; corners uu h' tm; inner_ok tm]
      else
        mps (ins r_ring) [lts.(ui); distinct tm; corners uu zero tm;
          conv (list_mk_comb(succ_tm,[rr;uu])); lt b'] in
    let rec all ki tm =
      if not (is_comb tm) then INST [rr,r; nums.(ki),k] r_nil else
      let a',b' = dest_cons tm in
      mps (INST [rr,r; nums.(ki),k; nums.(ki+1),m; a',l; b',tt] r_cons)
        [adds.(ki); row ki a'; all (ki + 1) b'] in
    let th = PROVE_HYP (REFL rows) (INST [rows,x] (all 1 rows)) in
    MP (INST [rr,r; xss,xs; rows,x] RIGID_THM) th;;

let GOOD_RIGID_OK =
  good_all `RIGID` (map RIGID_PROVE rsst_configurations);;

(* ------------------------------------------------------------------------- *)
(* What the check means.                                                     *)
(* ------------------------------------------------------------------------- *)

let RIGID_ROWS_EL = prove
 (`!r rows l k. RIGID_ROWS r rows k l
     ==> !i. i < LENGTH l ==> RIGID_ROW r rows (k + i) (EL i l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[RIGID_ROWS; LENGTH; CONJUNCT1 LT] THEN
  GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[EL; HD; TL; ADD_CLAUSES; LT_SUC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `(k + 1) + i = SUC (k + i)`]);;

let RIGID_ROW_C = prove
 (`!C u. RIGID C /\ 1 <= u /\ u <= LENGTH (ROWS C)
         ==> RIGID_ROW (RING_SIZE C) (ROWS C) u (ROW C u)`,
  REWRITE_TAC[RIGID; GSYM ROWS; GSYM RING_SIZE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ROW] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u - 1` o MATCH_MP RIGID_ROWS_EL) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= u ==> 1 + u - 1 = u`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let CORNERS_EL = prove
 (`!rows v h l. CORNERS rows v h l
     ==> !i. i < LENGTH l
             ==> if i + 1 = LENGTH l
                 then h = 0 \/ NEXT_IN (EL (h - 1) rows) v = EL i l
                 else NEXT_IN (EL (EL (i + 1) l - 1) rows) v = EL i l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[CORNERS; LENGTH; CONJUNCT1 LT] THEN
  ASM_CASES_TAC `t:num list = []` THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THEN
  ASM_REWRITE_TAC[EL; HD; TL; ARITH_RULE `0 + 1 = SUC 0`; SUC_INJ; LENGTH;
    ARITH_RULE `SUC i + 1 = SUC (i + 1)`; LT_SUC; CONJUNCT1 LT] THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[LENGTH_EQ_NIL]);;

let EXITS_MEM = prove
 (`!r h x l. MEM x (EXITS r h l) ==> MEM x l`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[EXITS] THEN REPEAT COND_CASES_TAC THEN
  REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]);;

let EXITS_DISTINCT = prove
 (`!r h l. PAIRWISE (\x y. ~(x = y)) l
           ==> PAIRWISE (\x y. ~(x = y)) (EXITS r h l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[EXITS; PAIRWISE] THEN STRIP_TAC THEN
  REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[PAIRWISE] THEN
  UNDISCH_TAC `ALL (\y. ~(h':num = y)) t` THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  MESON_TAC[EXITS_MEM]);;

let EXITS_NEXT = prove
 (`!r h x l. PAIRWISE (\x y. ~(x = y)) l
     ==> (MEM x (EXITS r h l) <=>
          MEM x l /\ r < x /\ ~(r < NEXT_FROM h l x))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[EXITS; PAIRWISE; MEM; NEXT_FROM] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `x:num = h'` THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
    SUBGOAL_THEN `~MEM (x:num) t` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM] THEN
    ASM_MESON_TAC[EXITS_MEM];
    REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[MEM] THEN ASM_MESON_TAC[]]);;

let LOW_MEM = prove
 (`!r x l. MEM x (LOW r l) <=> MEM x l /\ ~(r < x)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[LOW; MEM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM] THEN ASM_MESON_TAC[]);;

let LENGTH_1_2 = prove
 (`(!l:B list. LENGTH l <= 1 <=> l = [] \/ ?a. l = [a]) /\
   (!l:B list. LENGTH l = 2 <=> ?a b. l = [a;b])`,
  REWRITE_TAC[ARITH_RULE `n <= 1 <=> n = 0 \/ n = SUC 0`;
              ARITH_RULE `2 = SUC(SUC 0)`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let FINITE_MEM = prove
 (`!l:B list. FINITE {x | MEM x l}`,
  REWRITE_TAC[GSYM IN_SET_OF_LIST; SET_RULE `{x:B | x IN s} = s`;
              FINITE_SET_OF_LIST]);;

(* the gaps in a cycle S between the elements of I *)

let GAPS = new_definition
 `GAPS (R:B->B->bool) J f S <=>
    ?a. a IN S /\ a IN J /\
        ((!x. x IN S /\ x IN J ==> x = a \/ f x IN J) \/
         ?b. b IN S /\ b IN J /\ ~(a = b) /\ ~(f a IN J) /\ ~(f b IN J) /\
             (!x. x IN S ==> x IN J \/ x = f a \/ x = f b) /\
             (!x. x IN S /\ x IN J ==> x = a \/ x = b \/ f x IN J) /\
             (!y. y IN S /\ y IN J /\ R a y ==> f y = a) /\
             (!y. y IN S /\ y IN J /\ R b y ==> f y = b))`;;

let INNER_OK_GAPS = prove
 (`!r rows l.
     INNER_OK r rows l /\ PAIRWISE (\x y. ~(x = y)) l
     ==> GAPS (\a y. MEM y (EL (a - 1) rows)) {x | r < x} (NEXT_IN l)
              {x | MEM x l}`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  REWRITE_TAC[INNER_OK] THEN
  SUBGOAL_THEN `!x. MEM x (EXITS r (HD l) l) <=>
                    MEM x l /\ r < x /\ ~(r < NEXT_IN l x)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NEXT_IN; EXITS_NEXT]; ALL_TAC] THEN
  SUBGOAL_THEN `PAIRWISE (\x y. ~(x = y)) (EXITS r (HD l) l)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[EXITS_DISTINCT]; ALL_TAC] THEN
  REWRITE_TAC[GAPS; IN_ELIM_THM] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_binary "<=" o concl)) THEN
    REWRITE_TAC[LENGTH_1_2] THEN STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM EX_MEM]) THEN
      REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `a:num` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `a:num` THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[MEM] THEN MESON_TAC[];
      EXISTS_TAC `a:num` THEN
      FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[MEM] THEN MESON_TAC[]]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LENGTH_1_2]) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [LENGTH_1_2]) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num` (X_CHOOSE_THEN `b:num`
    STRIP_ASSUME_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `c:num` (X_CHOOSE_THEN `d:num`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!x y. MEM x l /\ MEM y l /\ NEXT_IN l x = NEXT_IN l y
                      ==> x:num = y` ASSUME_TAC THENL
   [MP_TAC(ISPEC `l:num list` CYCLE_NEXT_IN) THEN
    ASM_REWRITE_TAC[CYCLE; IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`NEXT_IN (l:num list)`; `{x:num | MEM x l}`] CYCLE_INJ) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FINITE_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. MEM x l ==> MEM (NEXT_IN l x) (l:num list)`
  ASSUME_TAC THENL
   [MP_TAC(ISPEC `l:num list` CYCLE_NEXT_IN) THEN
    ASM_SIMP_TAC[CYCLE; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. MEM x l /\ ~(r < x) <=> x = c \/ x = d:num`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM LOW_MEM] THEN ASM_REWRITE_TAC[MEM]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[PAIRWISE; ALL]) THEN
  SUBGOAL_THEN `!x. MEM x l /\ r < x /\ ~(r < NEXT_IN l x) <=>
                    x = a \/ x = b:num` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th] THEN NO_TAC) ORELSE
    ASM_MESON_TAC[MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `ALONE r rows l a /\ ALONE r rows l b` MP_TAC THENL
   [ASM_MESON_TAC[ALL]; ALL_TAC] THEN
  REWRITE_TAC[ALONE; GSYM ALL_MEM] THEN STRIP_TAC THEN
  EXISTS_TAC `a:num` THEN
  SUBGOAL_THEN `MEM a l /\ r < a /\ ~(r < NEXT_IN l a) /\
                MEM b l /\ r < b /\ ~(r < NEXT_IN l b)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISJ2_TAC THEN EXISTS_TAC `b:num` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `~(a:num = b)` ASSUME_TAC THENL
   [UNDISCH_TAC `PAIRWISE (\x y. ~(x = y)) (EXITS r (HD l) l)` THEN
    ASM_REWRITE_TAC[PAIRWISE; ALL]; ALL_TAC] THEN
  SUBGOAL_THEN `~(NEXT_IN l a = NEXT_IN l (b:num)) /\
    (NEXT_IN l a = c \/ NEXT_IN l a = d) /\
    (NEXT_IN l b = c \/ NEXT_IN l b = d)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [DISCH_TAC THEN UNDISCH_TAC `~(a:num = b)` THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th] THEN
      ASM_SIMP_TAC[] THEN NO_TAC);
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `x:num` THEN DISCH_TAC THEN ASM_CASES_TAC `r < x:num` THEN
     ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC]) THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `x:num` THEN STRIP_TAC THEN
     ASM_CASES_TAC `r < NEXT_IN l x:num` THEN ASM_REWRITE_TAC[] THEN
     ASM_MESON_TAC[]; ALL_TAC]) THEN
  CONJ_TAC THEN X_GEN_TAC `y:num` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `y:num` o check
    (fun th -> can (find_term is_cond) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[]);;

let GAPS_CONG = prove
 (`!R R' J J' (f:B->B) S.
     (!x. x IN S ==> f x IN S) /\ (!x. x IN S ==> (x IN J <=> x IN J')) /\
     (!a y. a IN S ==> (R a y <=> R' a y)) /\ GAPS R J f S
     ==> GAPS R' J' f S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GAPS] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `a:B`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))))) THEN
  DISCH_THEN(fun th -> EXISTS_TAC `a:B` THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN MP_TAC th) THEN
  MATCH_MP_TAC MONO_OR THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:B` THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[]; ASM_MESON_TAC[]; ASM_REWRITE_TAC[]; ASM_MESON_TAC[];
    ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[];
    ASM_MESON_TAC[]]);;

let CARD_MEM = prove
 (`!l:B list. PAIRWISE (\x y. ~(x = y)) l ==> CARD {x | MEM x l} = LENGTH l`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[MEM; EMPTY_GSPEC; CARD_CLAUSES; LENGTH; PAIRWISE] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  REWRITE_TAC[SET_RULE
    `{x:B | x = h \/ MEM x t} = h INSERT {x | MEM x t}`] THEN
  ASM_SIMP_TAC[CARD_CLAUSES; FINITE_MEM; IN_ELIM_THM] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[]);;

let RIGID_CORNER = prove
 (`!C v x. FREE_OK C /\ RIGID C /\ MEM x (ROW C v) /\
           ~(v <= RING_SIZE C /\ x = RING_PRED (RING_SIZE C) v)
           ==> MEM (NEXT_IN (ROW C v) x) (ROW C v) /\
               NEXT_IN (ROW C (NEXT_IN (ROW C v) x)) v = x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP MEM_ROW) THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `v:num`] RIGID_ROW_C)
  THEN ASM_REWRITE_TAC[RIGID_ROW] THEN STRIP_TAC THEN
  SUBGOAL_THEN `CYCLE (NEXT_IN (ROW C v)) {x | MEM x (ROW C v)}`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CYCLE_NEXT_IN]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. MEM y (ROW C v) ==> MEM (NEXT_IN (ROW C v) y) (ROW C v)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CYCLE]) THEN
    SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `!y. MEM y (ROW C v) ==> EL (y - 1) (ROWS C) = ROW C y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `v:num`; `y:num`]
      FREE_OK_EDGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ROW]; ALL_TAC] THEN
  UNDISCH_TAC `MEM x (ROW C v)` THEN REWRITE_TAC[MEM_EXISTS_EL] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `NEXT_IN (ROW C v) x = EL ((i + 1) MOD LENGTH (ROW C v))
                                         (ROW C v)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NEXT_IN_EL]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP CORNERS_EL) THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. j < LENGTH (ROW C v) ==> MEM (EL j (ROW C v)) (ROW C v)`
  ASSUME_TAC THENL [SIMP_TAC[MEM_EL]; ALL_TAC] THEN
  ASM_CASES_TAC `i + 1 < LENGTH (ROW C v)` THENL
   [ASM_SIMP_TAC[MOD_LT; ARITH_RULE `a < b ==> ~(a = b)`]; ALL_TAC] THEN
  SUBGOAL_THEN `i + 1 = LENGTH (ROW C v)` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[MOD_REFL; EL]] THEN
  SUBGOAL_THEN `MEM (HD (ROW C v)) (ROW C v)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT1 EL)] THEN MATCH_MP_TAC MEM_EL THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(HD (ROW C v) = 0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `v:num`;
      `HD (ROW C v)`] FREE_OK_EDGE) THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `RING_SIZE C < v` THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `EL (HD (ROW C v) - 1) (ROWS C) = ROW C (HD (ROW C v))`
    SUBST1_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[]]; ALL_TAC] THEN
  DISCH_THEN(K ALL_TAC) THEN
  SUBGOAL_THEN `v <= RING_SIZE C` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM NOT_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `HD (ROW C v) = RING_SUCC (RING_SIZE C) v` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> is_cond (concl th))) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= RING_SIZE C` ASSUME_TAC THENL
   [MP_TAC(SPEC `C:num#(num#num)list#(num list)list` FREE_OK_THM) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `p = RING_PRED (RING_SIZE C) v` THEN
  SUBGOAL_THEN `RING_SUCC (RING_SIZE C) p = v /\ 1 <= p /\ p <= RING_SIZE C`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "p" THEN REWRITE_TAC[RING_SUCC; RING_PRED] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `MEM p (ROW C v)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `p:num`]
      FREE_OK_RING) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `p:num`; `v:num`]
      FREE_OK_EDGE) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `EL i (ROW C v) = p` MP_TAC THENL
   [ALL_TAC;
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (fun th -> is_neg (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]] THEN
  MP_TAC(ISPECL [`NEXT_IN (ROW C v)`; `{x | MEM x (ROW C v)}`] CYCLE_INJ) THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CYCLE]) THEN
  REWRITE_TAC[IN_ELIM_THM; FINITE_MEM] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NEXT_IN_EL; MOD_REFL; EL] THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `v:num`]
    FREE_OK_RING) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let IN_FREE_VERT = prove
 (`!C u. u IN VERT (FREE C) <=> 1 <= u /\ u <= LENGTH (ROWS C)`,
  REWRITE_TAC[VERT; FREE; IN_ELIM_THM]);;

let CYCLE_PRED = prove
 (`!(f:B->B) s x. CYCLE f s /\ x IN s ==> ?y. y IN s /\ f y = x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:B->B`; `s:B->bool`; `x:B`; `x:B`] CYCLE_REACH) THEN
  ASM_REWRITE_TAC[FPOW] THEN DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN
  EXISTS_TAC `FPOW (f:B->B) k x` THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC FPOW_IN THEN
  ASM_MESON_TAC[CYCLE]);;

let CYCLE_TWO = prove
 (`!(f:B->B) s x y. CYCLE f s /\ x IN s /\ f x = y /\ f y = x ==> s = {x,y}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CYCLE_CLOSED] THEN STRIP_TAC THEN
  CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]);;

let RIGID_THMS = prove
 (`!C. FREE_OK C /\ RIGID C
       ==> ROTATION (FREE C) /\
           (!u. u IN VERT (FREE C)
                ==> DEG (FREE C) u = LENGTH (ROW C u) /\
                    3 <= LENGTH (ROW C u)) /\
           (!u v. ADJ (FREE C) u v /\
                  ~(u IN RING C /\ v = RING_SUCC (RING_SIZE C) u)
                  ==> TRI (FREE C) u v (NEXT (FREE C) v u)) /\
           (!v. v IN RING C
                ==> RING_PRED (RING_SIZE C) v IN RING C /\
                    RING_SUCC (RING_SIZE C) (RING_PRED (RING_SIZE C) v) = v /\
                    ADJ (FREE C) v (RING_PRED (RING_SIZE C) v) /\
                    NEXT (FREE C) v (RING_PRED (RING_SIZE C) v) =
                      RING_SUCC (RING_SIZE C) v) /\
           (!i. i IN RING C
                ==> NEXT (FREE C) i (RING_SUCC (RING_SIZE C) i) IN INNER C) /\
           (!u. u IN INNER C
                ==> GAPS (ADJ (FREE C)) (INNER C) (NEXT (FREE C) u)
                         {v | ADJ (FREE C) u v})`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `C:num#(num#num)list#(num list)list` FREE_OK_THM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u. u IN VERT (FREE C) ==>
    RIGID_ROW (RING_SIZE C) (ROWS C) u (ROW C u)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[IN_FREE_VERT; RIGID_ROW_C]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. u IN VERT (FREE C) ==>
    3 <= LENGTH (ROW C u) /\ PAIRWISE (\x y. ~(x = y)) (ROW C u)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(fun th ->
      FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
    SIMP_TAC[RIGID_ROW]; ALL_TAC] THEN
  SUBGOAL_THEN `!u. CYCLE (NEXT (FREE C) u) {v | ADJ (FREE C) u v}`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_CASES_TAC `u IN VERT (FREE C)` THENL
     [SUBGOAL_THEN `NEXT (FREE C) u = NEXT_IN (ROW C u)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; NEXT_FREE]; REWRITE_TAC[ADJ_FREE]] THEN
      MATCH_MP_TAC CYCLE_NEXT_IN THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `{v | ADJ (FREE C) u v} = {}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN
        ASM_MESON_TAC[]; REWRITE_TAC[CYCLE; NOT_IN_EMPTY]]]; ALL_TAC] THEN
  SUBGOAL_THEN `!u v. ADJ (FREE C) u v /\
      ~(u IN RING C /\ v = RING_SUCC (RING_SIZE C) u)
      ==> ADJ (FREE C) v (NEXT (FREE C) v u) /\
          NEXT (FREE C) (NEXT (FREE C) v u) v = u`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `v:num`; `u:num`]
      RIGID_CORNER) THEN
    ASM_REWRITE_TAC[GSYM ADJ_FREE; GSYM NEXT_FREE] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
    SUBGOAL_THEN `1 <= v` ASSUME_TAC THENL
     [ASM_MESON_TAC[IN_FREE_VERT]; ALL_TAC] THEN
    UNDISCH_TAC `~(u IN RING C /\ v = RING_SUCC (RING_SIZE C) u)` THEN
    ASM_REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC; RING_PRED] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!u. ~ADJ (FREE C) u u` ASSUME_TAC THENL
   [X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(u IN RING C /\ u = RING_SUCC (RING_SIZE C) u)`
    ASSUME_TAC THENL
     [REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `y = NEXT (FREE C) u u` THEN
    SUBGOAL_THEN `ADJ (FREE C) u y /\ NEXT (FREE C) y u = u`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `u IN VERT (FREE C) /\ ~(u IN RING C)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
      MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`; `u:num`]
        FREE_OK_EDGE) THEN
      ASM_REWRITE_TAC[GSYM ADJ_FREE] THEN
      UNDISCH_TAC `u IN RING C` THEN
      REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`NEXT (FREE C) u`; `{v | ADJ (FREE C) u v}`; `u:num`]
      CYCLE_PRED) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:num` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `z:num = y` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`z:num`; `u:num`] o
        check (fun th -> free_in `RING_SUCC` (concl th) &&
                         is_forall (concl th))) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `p /\ (q ==> r) ==> (p ==> q) ==> r`) THEN
      CONJ_TAC THENL [ALL_TAC; MESON_TAC[]] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `~(u IN RING C)` THEN
      REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN
      UNDISCH_TAC `2 <= RING_SIZE C` THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`NEXT (FREE C) u`; `{v | ADJ (FREE C) u v}`; `u:num`;
      `y:num`] CYCLE_TWO) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o AP_TERM `CARD:(num->bool)->num`) THEN
    ASM_SIMP_TAC[ADJ_FREE; CARD_MEM] THEN
    MATCH_MP_TAC(ARITH_RULE `m <= 2 /\ 3 <= n ==> ~(n = m)`) THEN
    ASM_SIMP_TAC[] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ROTATION (FREE C)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ROTATION_CYCLE] THEN CONJ_TAC THENL
     [REWRITE_TAC[VERT; FREE] THEN MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `0..LENGTH (ROWS C)` THEN
      REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_NUMSEG; IN_ELIM_THM] THEN
      ARITH_TAC; ASM_MESON_TAC[]]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[DEG; ADJ_FREE; CARD_MEM]; ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN RING C ==>
     RING_PRED (RING_SIZE C) v IN RING C /\
     RING_SUCC (RING_SIZE C) (RING_PRED (RING_SIZE C) v) = v /\
     ADJ (FREE C) v (RING_PRED (RING_SIZE C) v) /\
     NEXT (FREE C) v (RING_PRED (RING_SIZE C) v) =
       RING_SUCC (RING_SIZE C) v` ASSUME_TAC THENL
   [X_GEN_TAC `v:num` THEN REWRITE_TAC[RING; IN_ELIM_THM] THEN STRIP_TAC THEN
    ABBREV_TAC `p = RING_PRED (RING_SIZE C) v` THEN
    SUBGOAL_THEN `RING_SUCC (RING_SIZE C) p = v /\ 1 <= p /\ p <= RING_SIZE C`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "p" THEN REWRITE_TAC[RING_SUCC; RING_PRED] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ALL_TAC; EXPAND_TAC "p" THEN
      ASM_SIMP_TAC[NEXT_FREE; FREE_OK_RING]] THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `p:num`]
      FREE_OK_RING) THEN
    ASM_REWRITE_TAC[GSYM ADJ_FREE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `q /\ p /\ r ==> p /\ q /\ r`) THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`u:num`; `v:num`] THEN STRIP_TAC THEN
    ABBREV_TAC `w = NEXT (FREE C) v u` THEN
    SUBGOAL_THEN `ADJ (FREE C) v w /\ NEXT (FREE C) w v = u`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `~(v IN RING C /\ w = RING_SUCC (RING_SIZE C) v)`
    ASSUME_TAC THENL
     [STRIP_TAC THEN
      SUBGOAL_THEN `u = RING_PRED (RING_SIZE C) v` MP_TAC THENL
       [MP_TAC(ISPECL [`FREE C`; `v:num`; `u:num`;
          `RING_PRED (RING_SIZE C) v`] NEXT_INJ) THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
        ASM_MESON_TAC[]]; ALL_TAC] THEN
    REWRITE_TAC[TRI] THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `i IN VERT (FREE C) /\ ~(RING_SIZE C < i)`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [RING]) THEN
      REWRITE_TAC[IN_FREE_VERT; IN_ELIM_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `RIGID_ROW (RING_SIZE C) (ROWS C) i (ROW C i)` MP_TAC THENL
     [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[RIGID_ROW]] THEN
    STRIP_TAC THEN REWRITE_TAC[NEXT_FREE] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    ONCE_REWRITE_TAC[GSYM(CONJUNCT1 EL)] THEN
    SUBGOAL_THEN `NEXT_IN (ROW C i) (EL 0 (ROW C i)) = EL 1 (ROW C i)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[NEXT_IN_EL; ADD_CLAUSES; ARITH_RULE `3 <= n ==> 0 < n`] THEN
      ASM_SIMP_TAC[MOD_LT; ARITH_RULE `3 <= n ==> 1 < n`]; ALL_TAC] THEN
    REWRITE_TAC[INNER; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[ONE; EL]; ALL_TAC] THEN
    SUBGOAL_THEN `ADJ (FREE C) i (EL 1 (ROW C i))` MP_TAC THENL
     [REWRITE_TAC[ADJ_FREE] THEN MATCH_MP_TAC MEM_EL THEN ASM_ARITH_TAC;
      ASM_MESON_TAC[IN_FREE_VERT]];
    X_GEN_TAC `u:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `u IN VERT (FREE C) /\ RING_SIZE C < u`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [INNER]) THEN
      REWRITE_TAC[IN_FREE_VERT; IN_ELIM_THM] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC GAPS_CONG THEN
    EXISTS_TAC `\a y. MEM y (EL (a - 1) (ROWS C))` THEN
    EXISTS_TAC `{x | RING_SIZE C < x}` THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[CYCLE];
      X_GEN_TAC `x:num` THEN REWRITE_TAC[INNER; IN_ELIM_THM] THEN
      ASM_MESON_TAC[IN_FREE_VERT];
      MAP_EVERY X_GEN_TAC [`a:num`; `y:num`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
      SUBGOAL_THEN `1 <= a /\ a <= LENGTH (ROWS C)` ASSUME_TAC THENL
       [ASM_MESON_TAC[IN_FREE_VERT]; ASM_REWRITE_TAC[ADJ_FREE; ROW]];
      SUBGOAL_THEN `NEXT (FREE C) u = NEXT_IN (ROW C u)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; NEXT_FREE]; REWRITE_TAC[ADJ_FREE]] THEN
      MATCH_MP_TAC INNER_OK_GAPS THEN ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `RIGID_ROW (RING_SIZE C) (ROWS C) u (ROW C u)` MP_TAC THENL
       [ASM_SIMP_TAC[]; ASM_REWRITE_TAC[RIGID_ROW] THEN SIMP_TAC[]]]]);;

let GOOD_RIGID = prove
 (`!C. MEM C GOOD
       ==> ROTATION (FREE C) /\
           (!u. u IN VERT (FREE C)
                ==> DEG (FREE C) u = LENGTH (ROW C u) /\
                    3 <= LENGTH (ROW C u)) /\
           (!u v. ADJ (FREE C) u v /\
                  ~(u IN RING C /\ v = RING_SUCC (RING_SIZE C) u)
                  ==> TRI (FREE C) u v (NEXT (FREE C) v u)) /\
           (!v. v IN RING C
                ==> RING_PRED (RING_SIZE C) v IN RING C /\
                    RING_SUCC (RING_SIZE C) (RING_PRED (RING_SIZE C) v) = v /\
                    ADJ (FREE C) v (RING_PRED (RING_SIZE C) v) /\
                    NEXT (FREE C) v (RING_PRED (RING_SIZE C) v) =
                      RING_SUCC (RING_SIZE C) v) /\
           (!i. i IN RING C
                ==> NEXT (FREE C) i (RING_SUCC (RING_SIZE C) i) IN INNER C) /\
           (!u. u IN INNER C
                ==> GAPS (ADJ (FREE C)) (INNER C) (NEXT (FREE C) u)
                         {v | ADJ (FREE C) u v})`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RIGID_THMS THEN
  ASM_SIMP_TAC[GOOD_FREE_OK; GOOD_RIGID_OK]);;

type_invention_error := false;;
