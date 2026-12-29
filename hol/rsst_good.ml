(* ========================================================================= *)
(* RSST: what is checked by evaluation in the logic on the 633 good          *)
(* configurations: the rows describe free completions (GOOD_FREE), and the   *)
(* contracts with 4 edges have a triad (3.6).                                *)
(* ========================================================================= *)

needs "rsst.ml";;

type_invention_error := true;;

(* the next vertex and the previous one on the ring *)

let RING_SUCC = new_definition
 `RING_SUCC r u = if u = r then 1 else u + 1`;;
let RING_PRED = new_definition
 `RING_PRED r u = if u = 1 then r else u - 1`;;

let ROW_OK = new_definition
 `ROW_OK r rows u l <=>
    ALL (\v. if v = 0 then F else if LENGTH rows < v then F else
             if MEM u (EL (v - 1) rows)
             then if r < u then T else if r < v then T else
                  if v = RING_SUCC r u then T else u = RING_SUCC r v
             else F) l /\
    (if r < u then T else
     if MEM (RING_SUCC r u) l
     then NEXT_IN l (RING_PRED r u) = RING_SUCC r u else F)`;;

let ROWS_OK = define
 `(ROWS_OK r rows k [] <=> T) /\
  (ROWS_OK r rows k (CONS l t) <=>
     ROW_OK r rows k l /\ ROWS_OK r rows (k + 1) t)`;;

let FREE_OK = new_definition
 `FREE_OK (C:num#(num#num)list#(num list)list) <=>
    2 <= FST C /\ FST C < LENGTH (SND (SND C)) /\
    ROWS_OK (FST C) (SND (SND C)) 1 (SND (SND C))`;;

(* ------------------------------------------------------------------------- *)
(* The check means what it should.                                           *)
(* ------------------------------------------------------------------------- *)

let ROWS_OK_EL = prove
 (`!r rows l k. ROWS_OK r rows k l
     ==> !i. i < LENGTH l ==> ROW_OK r rows (k + i) (EL i l)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ROWS_OK; LENGTH; CONJUNCT1 LT] THEN
  GEN_TAC THEN STRIP_TAC THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[EL; HD; TL; ADD_CLAUSES; LT_SUC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k + 1`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ARITH_RULE `(k + 1) + i = SUC (k + i)`]);;

let FREE_OK_ROW = prove
 (`!C u. FREE_OK C /\ 1 <= u /\ u <= LENGTH (ROWS C)
         ==> ROW_OK (RING_SIZE C) (ROWS C) u (ROW C u)`,
  REWRITE_TAC[FREE_OK; GSYM ROWS; GSYM THICK; GSYM RING_SIZE] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ROW] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u - 1` o MATCH_MP ROWS_OK_EL) THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= u ==> 1 + u - 1 = u`] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let ADJ_FREE = prove
 (`!C u v. ADJ (FREE C) u v <=> MEM v (ROW C u)`,
  REWRITE_TAC[ADJ; FREE]);;

let NEXT_FREE = prove
 (`!C u v. NEXT (FREE C) u v = NEXT_IN (ROW C u) v`,
  REWRITE_TAC[NEXT; FREE]);;

let MEM_ROW = prove
 (`!C u v. MEM v (ROW C u) ==> 1 <= u /\ u <= LENGTH (ROWS C)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ROW] THEN COND_CASES_TAC THEN
  ASM_REWRITE_TAC[MEM]);;

let FREE_OK_EDGE = prove
 (`!C u v. FREE_OK C /\ MEM v (ROW C u)
     ==> 1 <= v /\ v <= LENGTH (ROWS C) /\ MEM u (ROW C v) /\
         (u <= RING_SIZE C /\ v <= RING_SIZE C
          ==> v = RING_SUCC (RING_SIZE C) u \/ u = RING_SUCC (RING_SIZE C) v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`] FREE_OK_ROW)
  THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP MEM_ROW th]) THEN
  ASM_REWRITE_TAC[ROW_OK] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[GSYM ALL_MEM] THEN
  DISCH_THEN(MP_TAC o SPEC `v:num`) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `v = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `LENGTH (ROWS C) < v` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `1 <= v /\ v <= LENGTH (ROWS C)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `MEM u (EL (v - 1) (ROWS C))` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ROW] THEN ASM_REWRITE_TAC[GSYM NOT_LE] THEN
  ASM_CASES_TAC `u <= RING_SIZE C` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `v <= RING_SIZE C` THEN ASM_REWRITE_TAC[] THEN
  MESON_TAC[]);;

let RING_NEXT_SUCC = prove
 (`!C i. RING_NEXT C i = RING_SUCC (RING_SIZE C) (i + 1)`,
  REWRITE_TAC[RING_NEXT; RING_SUCC; ARITH_RULE `(i + 1) + 1 = i + 2`]);;

let FREE_OK_RING = prove
 (`!C u. FREE_OK C /\ 1 <= u /\ u <= RING_SIZE C
     ==> MEM (RING_SUCC (RING_SIZE C) u) (ROW C u) /\
         NEXT_IN (ROW C u) (RING_PRED (RING_SIZE C) u) =
         RING_SUCC (RING_SIZE C) u`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`] FREE_OK_ROW)
  THEN
  SUBGOAL_THEN `u <= LENGTH (ROWS C)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FREE_OK]) THEN
    REWRITE_TAC[GSYM ROWS; GSYM RING_SIZE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ROW_OK] THEN DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  ASM_REWRITE_TAC[GSYM NOT_LE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let FREE_OK_THM = prove
 (`!C. FREE_OK C
      ==> 2 <= RING_SIZE C /\ RING_SIZE C < LENGTH (ROWS C) /\
          (!u v. ADJ (FREE C) u v
                 ==> ADJ (FREE C) v u /\ u IN VERT (FREE C) /\
                     v IN VERT (FREE C)) /\
          (!u v. ADJ (FREE C) u v /\ u IN RING C /\ v IN RING C
                 ==> ?i. i < RING_SIZE C /\
                         (u = i + 1 /\ v = RING_NEXT C i \/
                          v = i + 1 /\ u = RING_NEXT C i)) /\
          (!i. i < RING_SIZE C
               ==> ADJ (FREE C) (i + 1) (RING_NEXT C i) /\
                   RING_NEXT C i IN RING C /\
                   (i + 1,RING_NEXT C i) IN OUTER C)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FREE_OK]) THEN
  REWRITE_TAC[GSYM ROWS; GSYM RING_SIZE] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (K ALL_TAC))) THEN
  ASM_REWRITE_TAC[ADJ_FREE] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[VERT; FREE; IN_ELIM_THM]
    THEN ASM_MESON_TAC[MEM_ROW; FREE_OK_EDGE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[RING; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`; `v:num`]
      FREE_OK_EDGE) THEN
    ASM_REWRITE_TAC[RING_NEXT_SUCC] THEN STRIP_TAC THENL
     [EXISTS_TAC `u - 1`; EXISTS_TAC `v - 1`] THEN
    ASM_SIMP_TAC[SUB_ADD] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(MESON[]
   `(!i:num. P i ==> Q i /\ R i) /\ (!i. P i ==> S i)
    ==> !i. P i ==> Q i /\ R i /\ S i`) THEN CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN DISCH_TAC THEN REWRITE_TAC[RING_NEXT_SUCC] THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i + 1`]
      FREE_OK_RING) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[RING; IN_ELIM_THM; RING_SUCC] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. i < RING_SIZE C
     ==> FPOW (FACE (FREE C)) i (1,2) = (i + 1,RING_NEXT C i)` MP_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[OUTER; REGION; IN_ELIM_THM; IN_UNIV] THEN MESON_TAC[]] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[FPOW; RING_NEXT; PAIR_EQ; ADD_CLAUSES] THEN
    DISCH_TAC THEN COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[FPOW; th; FACE; NEXT_FREE]) THEN
  SUBGOAL_THEN `RING_NEXT C i = i + 2` SUBST1_TAC THENL
   [REWRITE_TAC[RING_NEXT] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `i + 2`]
    FREE_OK_RING) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `RING_PRED (RING_SIZE C) (i + 2) = i + 1` SUBST1_TAC THENL
   [REWRITE_TAC[RING_PRED] THEN COND_CASES_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  REWRITE_TAC[PAIR_EQ; RING_NEXT_SUCC; ARITH_RULE `SUC i + 1 = i + 2`]);;

(* ------------------------------------------------------------------------- *)
(* Triads: a sufficient check of a vertex v of K, three different neighbours *)
(* a, b, c that are ends of edges in X, and an edge p q in X that v does not *)
(* face since p or q is not a neighbour.                                     *)
(* ------------------------------------------------------------------------- *)

let ENDS = define
 `(ENDS [] = []) /\
  (ENDS (CONS (e:num#num) t) = CONS (FST e) (CONS (SND e) (ENDS t)))`;;

let TRIAD_OK = new_definition
 `TRIAD_OK (C:num#(num#num)list#(num list)list) v a b c p q <=>
    if FST C < v then if v <= LENGTH (SND (SND C)) then
    (if a = b then F else if b = c then F else if a = c then F else
     if MEM a (ENDS (FST (SND C))) then if MEM b (ENDS (FST (SND C))) then
     if MEM c (ENDS (FST (SND C))) then
     (let l = EL (v - 1) (SND (SND C)) in
      if MEM a l then if MEM b l then if MEM c l then
      if LENGTH l = 5
      then if MEM (p,q) (FST (SND C))
           then if MEM p l then if MEM q l then F else T else T
           else F
      else T else F else F else F) else F else F else F) else F else F`;;

let MEM_ENDS = prove
 (`!X a. MEM a (ENDS X) ==> ?w. EDGE_SET X a w`,
  REWRITE_TAC[EDGE_SET] THEN LIST_INDUCT_TAC THEN REWRITE_TAC[ENDS; MEM] THEN
  X_GEN_TAC `a:num` THEN STRIP_TAC THENL
   [EXISTS_TAC `SND (h:num#num)`; EXISTS_TAC `FST (h:num#num)`; ALL_TAC] THEN
  ASM_REWRITE_TAC[PAIR] THEN ASM_MESON_TAC[]);;

let CARD_3 = prove
 (`!a b c:num. ~(a = b) /\ ~(b = c) /\ ~(a = c) ==> CARD {a,b,c} = 3`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN CONV_TAC NUM_REDUCE_CONV);;

let TRIAD_OK_THM = prove
 (`!C v a b c p q.
     FREE_OK C /\ TRIAD_OK C v a b c p q ==> TRIAD C (EDGE_SET (THICK C)) v`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[TRIAD_OK; GSYM ROWS; GSYM RING_SIZE; GSYM THICK] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ASM_CASES_TAC `RING_SIZE C < v` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `v <= LENGTH (ROWS C)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `EL (v - 1) (ROWS C) = ROW C v` SUBST1_TAC THENL
   [REWRITE_TAC[ROW] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[])
   [`a:num = b`; `b:num = c`; `a:num = c`; `MEM a (ENDS (THICK C))`;
    `MEM b (ENDS (THICK C))`; `MEM c (ENDS (THICK C))`;
    `MEM a (ROW C v)`; `MEM b (ROW C v)`; `MEM c (ROW C v)`] THEN
  DISCH_TAC THEN REWRITE_TAC[TRIAD; INNER; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `CARD {a:num,b,c}` THEN CONJ_TAC
    THENL
     [MATCH_MP_TAC EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC CARD_3 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CARD_SUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM; ADJ_FREE]
        THEN ASM_MESON_TAC[MEM_ENDS];
        MATCH_MP_TAC FINITE_SUBSET THEN
        EXISTS_TAC `set_of_list (ROW C v)` THEN
        REWRITE_TAC[FINITE_SET_OF_LIST; SUBSET; IN_SET_OF_LIST; IN_ELIM_THM;
                    ADJ_FREE] THEN MESON_TAC[]]];
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`p:num`; `q:num`] THEN
    SUBGOAL_THEN `MEM (p,q) (THICK C) /\ ~(MEM p (ROW C v) /\ MEM q (ROW C v))`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[EDGE_SET; TRIANGLE; TRI; ADJ_FREE] THEN
    ASM_MESON_TAC[FREE_OK_EDGE]]);;

(* ------------------------------------------------------------------------- *)
(* Evaluation.                                                               *)
(* ------------------------------------------------------------------------- *)

let NUM_MEM_CONV =
  let nil = prove(`MEM (x:num) [] <=> F`,REWRITE_TAC[MEM])
  and yes,no = (CONJ_PAIR o prove)
   (`((x:num = h <=> T) ==> (MEM x (CONS h t) <=> T)) /\
     ((x:num = h <=> F) ==> (MEM x (CONS h t) <=> MEM x t))`,
    SIMP_TAC[MEM]) in
  let x = `x:num` and h = `h:num` and t = `t:num list` and tt = `T` in
  let rec conv a l =
    if not (is_comb l) then INST [a,x] nil else
    let b,l' = dest_cons l in
    let th = NUM_EQ_CONV (mk_eq(a,b)) in
    let inst = INST [a,x; b,h; l',t] in
    if rand(concl th) = tt then MP (inst yes) th
    else TRANS (MP (inst no) th) (conv a l') in
  fun tm -> let l,r = dest_comb tm in conv (rand l) r;;

(* EL k l for all k, first those of the tail *)

let ROW_EL_CONVS =
  let zero = prove(`EL 0 (CONS (h:num list) t) = h`,REWRITE_TAC[EL; HD])
  and succ = prove
   (`SUC m = n ==> EL m t = r ==> EL n (CONS (h:num list) t) = r`,
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EL; TL]) in
  let vh = `h:num list` and vt = `t:(num list)list` and vm = `m:num`
  and vn = `n:num` and vr = `r:num list` and suc = `SUC` in
  let rec go l =
    if not (is_comb l) then [] else
    let h,t = dest_cons l in
    INST [h,vh; t,vt] zero ::
    List.mapi (fun k th ->
      let m = mk_small_numeral k in
      let sth = NUM_SUC_CONV (mk_comb(suc,m)) in
      MP (MP (INST [h,vh; t,vt; m,vm; rand(concl sth),vn; rand(concl th),vr]
                succ) sth) th) (go t) in
  go;;

let good_compset() =
  let cs = Compute.bool_compset () in
  let cond_all = prove
   (`(ALL (P:B->bool) [] <=> T) /\
     (ALL P (CONS h t) <=> if P h then ALL P t else F)`,
    REWRITE_TAC[ALL] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[])
  and el = prove
   (`EL n (CONS (h:B) t) = if n = 0 then h else EL (n - 1) t`,
    SPEC_TAC(`n:num`,`n:num`) THEN INDUCT_TAC THEN
    REWRITE_TAC[EL; HD; TL; NOT_SUC; SUC_SUB1])
  and mem_pair = prove
   (`(MEM (x:num#num) (CONS h t) <=> if x = h then T else MEM x t)`,
    REWRITE_TAC[MEM] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[])
  and next = prove
   (`(NEXT_FROM (h:B) [] x = h) /\
     (NEXT_FROM h (CONS y []) x = if y = x then h else h) /\
     (NEXT_FROM h (CONS y (CONS z t)) x =
        if y = x then z else NEXT_FROM h (CONS z t) x)`,
    REWRITE_TAC[NEXT_FROM; NOT_CONS_NIL; HD]) in
  Compute.add_thms
    [mem_pair; CONJUNCT1 cond_all; CONJUNCT2 cond_all; el;
     CONJUNCT1 next; CONJUNCT1(CONJUNCT2 next); CONJUNCT2(CONJUNCT2 next);
     FST; SND; CONJUNCT1 LENGTH; CONJUNCT2 LENGTH;
     HD; PAIR_EQ; LET_DEF; LET_END_DEF; NEXT_IN; RING_SUCC; RING_PRED; ROW_OK;
     CONJUNCT1 ROWS_OK; CONJUNCT2 ROWS_OK; FREE_OK; CONJUNCT1 ENDS;
     CONJUNCT2 ENDS; TRIAD_OK] cs;
  List.iter (fun (t,n,c) -> Compute.add_conv (t,n,c) cs)
   [`MEM:num->num list->bool`,2,NUM_MEM_CONV;
    `(+):num->num->num`,2,NUM_ADD_CONV; `(-):num->num->num`,2,NUM_SUB_CONV;
    `(<):num->num->bool`,2,NUM_LT_CONV; `(<=):num->num->bool`,2,NUM_LE_CONV;
    `(=):num->num->bool`,2,NUM_EQ_CONV; `SUC`,1,NUM_SUC_CONV];
  cs;;

let GOOD_CONV = Compute.WEAK_CBV_CONV (good_compset());;

(* FREE_OK by one inference per edge (evaluation takes 10 times as long).    *)
(* The rows in which neighbours are looked up are a variable x, with         *)
(* x = rows as hypothesis until the end.                                     *)

let EDGES_OK = new_definition
 `EDGES_OK r rows u l <=>
    ALL (\v. if v = 0 then F else if LENGTH rows < v then F else
             if MEM u (EL (v - 1) rows)
             then if r < u then T else if r < v then T else
                  if v = RING_SUCC r u then T else u = RING_SUCC r v
             else F) l`;;

let good_nil,good_cons = (CONJ_PAIR o prove)
 (`EDGES_OK r x u [] /\
   (m + 1 = v ==> LENGTH x = n ==> (m < n <=> T) ==> EL m x = e ==>
    (MEM u e <=> T) ==>
    r < u \/ r < v \/ v = RING_SUCC r u \/ u = RING_SUCC r v ==>
    EDGES_OK r x u t ==> EDGES_OK r x u (CONS v t))`,
  REWRITE_TAC[EDGES_OK; ALL] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ADD_SUB] THEN DISCH_TAC THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ARITH_RULE `~(m + 1 = 0)`;
    ARITH_RULE `n < m + 1 <=> ~(m < n)`] THEN MESON_TAC[]);;

let good_inner,good_ring = (CONJ_PAIR o prove)
 (`((r < u <=> T) ==> EDGES_OK r x u l ==> ROW_OK r x u l) /\
   (RING_SUCC r u = s ==> RING_PRED r u = p ==> NEXT_FROM s t p = s ==>
    (s = p <=> F) ==> EDGES_OK r x u (CONS s t)
    ==> ROW_OK r x u (CONS s t))`,
  REWRITE_TAC[ROW_OK; EDGES_OK] THEN CONJ_TAC THENL
   [SIMP_TAC[]; ALL_TAC] THEN
  REPLICATE_TAC 2 (DISCH_THEN SUBST1_TAC) THEN REPEAT DISCH_TAC THEN
  ASM_REWRITE_TAC[MEM; NEXT_IN; HD; NEXT_FROM; COND_ID] THEN
  ASM_MESON_TAC[]);;

let good_next1,good_next2 = (CONJ_PAIR o prove)
 (`((y = x <=> T) ==> NEXT_FROM (h:num) [y] x = h) /\
   ((y = x <=> F) ==> NEXT_FROM h t x = z ==> NEXT_FROM h (CONS y t) x = z)`,
  SIMP_TAC[NEXT_FROM]);;

let good_rows_nil,good_rows = (CONJ_PAIR o prove)
 (`ROWS_OK r x k [] /\
   (k + 1 = m ==> ROW_OK r x k l ==> ROWS_OK r x m t
    ==> ROWS_OK r x k (CONS l t))`,
  REWRITE_TAC[ROWS_OK] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SIMP_TAC[ROWS_OK]);;

let GOOD_FREE_OK_CONV =
  let split = prove
   (`FREE_OK (r,X,x) <=> 2 <= r /\ r < LENGTH x /\ ROWS_OK r x 1 x`,
    REWRITE_TAC[FREE_OK]) in
  let num = mk_small_numeral and int = dest_small_numeral in
  let [r;x;u;v;m;n;k;s;p;h;y;z;e;l;t;ll;tt] =
    [`r:num`; `x:(num list)list`; `u:num`; `v:num`; `m:num`; `n:num`; `k:num`;
     `s:num`; `p:num`; `h:num`; `y:num`; `z:num`; `e:num list`; `l:num list`;
     `t:num list`; `l:num list`; `t:(num list)list`] in
  let plus = `(+):num->num->num` and less = `(<):num->num->bool`
  and le2 = `(<=) 2` and one = `1` and xx = `x:num`
  and xsv = `X:(num#num)list` and len_tm = `LENGTH:(num list)list->num`
  and mem_tm = `MEM:num->num list->bool`
  and succ_tm = `RING_SUCC` and pred_tm = `RING_PRED`
  and edge_tm = `r < u \/ r < v \/ v = RING_SUCC r u \/ u = RING_SUCC r v` in
  let add1 k = NUM_ADD_CONV (mk_binop plus k one) in
  let lt a b = NUM_LT_CONV (mk_binop less a b) in
  let eq a b = NUM_EQ_CONV (mk_eq(a,b)) in
  let mps = List.fold_left MP in
  let rec next hh pp tm =
    let a,b = dest_cons tm in
    if is_comb b then
      let th = next hh pp b in
      mps (INST [a,y; pp,xx; hh,h; b,t; hh,z] good_next2) [eq a pp; th]
    else mps (INST [a,y; pp,xx; hh,h] good_next1) [eq a pp] in
  fun tm ->
    let rr,xrows = dest_pair (rand tm) in
    let xs,rows = dest_pair xrows in
    let ri = int rr in
    let hyp = ASSUME (mk_eq(x,rows)) in
    let value th =
      let f = rator(lhand(concl th)) in TRANS (AP_TERM f hyp) th in
    let len0 = GOOD_CONV (mk_comb(len_tm,rows)) in
    let len = value len0 in
    let nn = rand(concl len) in
    let look = Array.of_list (map value (ROW_EL_CONVS rows)) in
    let succ a = GOOD_CONV (list_mk_comb(succ_tm,[rr;a]))
    and pred a = GOOD_CONV (list_mk_comb(pred_tm,[rr;a])) in
    let ring = Array.init (ri + 1) (fun a ->
      if a = 0 then TRUTH,TRUTH else succ (num a),pred (num a)) in
    let edge ui uu vv =
      let vi = int vv in
      let goal = vsubst [rr,r; uu,u; vv,v] edge_tm in
      let g1,g = dest_disj goal in
      if ui > ri then DISJ1 (EQT_ELIM(lt rr uu)) g else
      let g2,g' = dest_disj g in
      let th =
        if vi > ri then DISJ1 (EQT_ELIM(lt rr vv)) g' else
        let g3,g4 = dest_disj g' in
        let su = fst ring.(ui) in
        DISJ2 g2 (if rand(concl su) = vv then DISJ1 (SYM su) g4
                  else DISJ2 g3 (SYM (fst ring.(vi)))) in
      DISJ2 g1 th in
    let rec edges ui uu tm =
      if not (is_comb tm) then INST [rr,r; uu,u] good_nil else
      let vv,tl = dest_cons tm in
      let th = edges ui uu tl in
      let mm = num (int vv - 1) in
      let lk = look.(int vv - 1) in
      let ee = rand(concl lk) in
      mps (INST [rr,r; uu,u; vv,v; mm,m; nn,n; ee,e; tl,t] good_cons)
        [add1 mm; len; lt mm nn; lk;
         NUM_MEM_CONV (list_mk_comb(mem_tm,[uu;ee]));
         edge ui uu vv; th] in
    let row ui uu tm =
      let th = edges ui uu tm in
      if ui > ri then mps (INST [rr,r; uu,u; tm,l] good_inner) [lt rr uu; th]
      else
        let su,pr = ring.(ui) in
        let ss = rand(concl su) and pp = rand(concl pr) in
        let hd,tl = dest_cons tm in
        mps (INST [rr,r; uu,u; ss,s; pp,p; tl,t] good_ring)
          [su; pr; next ss pp tl; eq ss pp; th] in
    let rec all ki kk tm =
      if not (is_comb tm) then INST [rr,r; kk,k] good_rows_nil else
      let a,b = dest_cons tm in
      let kth = add1 kk in
      let m1 = rand(concl kth) in
      mps (INST [rr,r; kk,k; m1,m; a,ll; b,tt] good_rows)
        [kth; row ki kk a; all (ki + 1) m1 b] in
    let th1 = PROVE_HYP (REFL rows) (INST [rows,x] (all 1 one rows)) in
    let th0 = INST [rr,r; xs,xsv; rows,x] split in
    let lt2 = EQ_MP (AP_TERM (rator(lhand(rand(rand(concl th0)))))
                             (SYM len0)) (EQT_ELIM(lt rr nn)) in
    TRANS th0 (EQT_INTRO(CONJ (EQT_ELIM(NUM_LE_CONV (mk_comb(le2,rr))))
                              (CONJ lt2 th1)));;

let good_ok =
  map (fun c -> EQT_ELIM(GOOD_FREE_OK_CONV (mk_comb(`FREE_OK`,c))))
      rsst_configurations;;

(* P holds for all of GOOD, from the theorems |- P c *)

let good_all p ths =
  let ty = type_of(hd rsst_configurations) in
  let nil = prove(`ALL (P:B->bool) []`,REWRITE_TAC[ALL])
  and cons = prove(`P (h:B) /\ ALL P t ==> ALL P (CONS h t)`,REWRITE_TAC[ALL])
  and all = prove(`(l:B list) = m ==> ALL P m ==> !x. MEM x l ==> P x`,
                  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[GSYM ALL_MEM]) in
  let inst = INST_TYPE [ty,`:B`] in
  let v = mk_var("P",mk_fun_ty ty bool_ty)
  and h = mk_var("h",ty) and t = mk_var("t",mk_type("list",[ty])) in
  let nil = INST [p,v] (inst nil) and cons = INST [p,v] (inst cons) in
  let step c th thl =
    MP (INST [c,h; rand(concl thl),t] cons) (CONJ th thl) in
  let th = itlist2 step rsst_configurations ths nil in
  MP (INST [p,v] (MATCH_MP (inst all) GOOD)) th;;

let GOOD_FREE_OK = good_all `FREE_OK` good_ok;;

let GOOD_FREE = prove
 (`!C. MEM C GOOD
      ==> 2 <= RING_SIZE C /\ RING_SIZE C < LENGTH (ROWS C) /\
          (!u v. ADJ (FREE C) u v
                 ==> ADJ (FREE C) v u /\ u IN VERT (FREE C) /\
                     v IN VERT (FREE C)) /\
          (!u v. ADJ (FREE C) u v /\ u IN RING C /\ v IN RING C
                 ==> ?i. i < RING_SIZE C /\
                         (u = i + 1 /\ v = RING_NEXT C i \/
                          v = i + 1 /\ u = RING_NEXT C i)) /\
          (!i. i < RING_SIZE C
               ==> ADJ (FREE C) (i + 1) (RING_NEXT C i) /\
                   RING_NEXT C i IN RING C /\
                   (i + 1,RING_NEXT C i) IN OUTER C)`,
  GEN_TAC THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP FREE_OK_THM o
                          MATCH_MP GOOD_FREE_OK));;

(* ------------------------------------------------------------------------- *)
(* (3.6), with the triads found in OCaml.                                    *)
(* ------------------------------------------------------------------------- *)

let good_triad =
  let num = dest_small_numeral in
  let row l = map num (dest_list l) in
  fun c ->
    let r,xrows = dest_pair c in
    let x,rows = dest_pair xrows in
    let r = num r and rows = map row (dest_list rows)
    and x = map (fun e -> let a,b = dest_pair e in num a,num b)
                (dest_list x) in
    let ends = setify (flat (map (fun (a,b) -> [a;b]) x)) in
    let off l (a,b) = not (mem a l && mem b l) in
    let rec go v = function
        [] -> failwith "good_triad"
      | l::t ->
          let n = intersect ends l in
          if v > r && length n >= 3 && (length l <> 5 || exists (off l) x)
          then let a,b = try find (off l) x with Failure _ -> hd x in
               v::el 0 n::el 1 n::el 2 n::[a;b]
          else go (v + 1) t in
    map mk_small_numeral (go 1 rows);;

let RSST_3_6 =
  let p = `\C. LENGTH (THICK C) = 4 ==> ?v. TRIAD C (EDGE_SET (THICK C)) v` in
  let len = GEN_REWRITE_CONV (LAND_CONV o LAND_CONV o RAND_CONV) [THICK] THENC
            LAND_CONV GOOD_CONV in
  let one c free =
    let goal = mk_comb(p,c) in
    let th = BETA_CONV goal in
    let th1 = len (rand(concl th)) in
    let hyp = lhand(rand(concl th1)) in
    if hyp = `F` then EQ_MP (SYM (TRANS th th1)) (prove(rand(concl th1),
      DISCH_THEN(CONTR_TAC))) else
    let w = good_triad c in
    let ok = EQT_ELIM(GOOD_CONV (list_mk_comb(`TRIAD_OK`,c::w))) in
    let th2 = MATCH_MP TRIAD_OK_THM (CONJ free ok) in
    let body = rand(rand(concl th)) in
    EQ_MP (SYM th) (DISCH (lhand(rand(concl th))) (EXISTS (body,hd w) th2)) in
  let all = good_all p (map2 one rsst_configurations good_ok) in
  prove
   (`!C. MEM C GOOD /\ LENGTH (THICK C) = 4
         ==> ?v. TRIAD C (EDGE_SET (THICK C)) v`,
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(BETA_RULE(MATCH_MP all (ASSUME `MEM C GOOD`))) THEN
    ASM_REWRITE_TAC[]);;

type_invention_error := false;;
