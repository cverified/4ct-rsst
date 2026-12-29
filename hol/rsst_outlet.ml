(* ========================================================================= *)
(* The discharging rules as bounds for the degrees at places around w: what  *)
(* goes from a neighbour of w to w (INLETS) and back (OUTLETS).  Every rule  *)
(* is translated by a proof (ou_rule), by walking through triangles.         *)
(* ========================================================================= *)

needs "rsst_wheel.ml";;

type_invention_error := true;;

let PREV_EQ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u a c.
     ROTATION G /\ ADJ G u a /\ NEXT G u a = c ==> PREV G u c = a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PREV] THEN MATCH_MP_TAC SELECT_UNIQUE THEN
  X_GEN_TAC `y:A` THEN REWRITE_TAC[] THEN EQ_TAC THENL
   [STRIP_TAC THEN MATCH_MP_TAC(ISPECL [wG; `u:A`] NEXT_INJ) THEN
    ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* a triangle turned both ways: NEXT G u a = c and PREV G u c = a *)

let STEPS_TO = new_definition
 `STEPS_TO (G:(A->bool)#(A->A->bool)#(A->A->A)) u a c <=>
    NEXT G u a = c /\ PREV G u c = a`;;

let TRI_STEPS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) x y z.
     ROTATION G /\ TRI G x y z
     ==> STEPS_TO G y x z /\ STEPS_TO G z y x /\ STEPS_TO G x z y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP TRI_ENDS) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN REWRITE_TAC[TRI] THEN
  STRIP_TAC THEN REWRITE_TAC[STEPS_TO] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  MATCH_MP_TAC PREV_EQ THEN ASM_REWRITE_TAC[]);;

(* w, the spokes and the hats *)

let STEPS_HAT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i.
     TIGHT G /\ ADJ G w v
     ==> (STEPS_TO G (SPOKE G w v (i + 1)) w (SPOKE G w v i) /\
          STEPS_TO G (SPOKE G w v i) (SPOKE G w v (i + 1)) w /\
          STEPS_TO G w (SPOKE G w v i) (SPOKE G w v (i + 1))) /\
         STEPS_TO G (SPOKE G w v (i + 1)) (SPOKE G w v i) (FAN G w v i 1) /\
         STEPS_TO G (FAN G w v i 1) (SPOKE G w v (i + 1)) (SPOKE G w v i) /\
         STEPS_TO G (SPOKE G w v i) (FAN G w v i 1) (SPOKE G w v (i + 1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [wG; `w:A`; `SPOKE G w (v:A) (i + 1)`; `SPOKE G w (v:A) i`]
      TRI_STEPS) THEN
    ASM_SIMP_TAC[SPOKE_TRI; TIGHT_ROTATION];
    MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`; `FAN G w (v:A) i 1`;
      `SPOKE G w (v:A) i`] TRI_STEPS) THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `i:num`; `0`] FAN_TRI) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ADD_CLAUSES] THEN
    SUBGOAL_THEN `FAN G w (v:A) i 0 = SPOKE G w v i` SUBST1_TAC THENL
     [REWRITE_TAC[FAN; FPOW]; ASM_SIMP_TAC[TIGHT_ROTATION]]]);;

(* around a spoke of known degree *)

let STEPS_FAN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v i j.
     TIGHT G /\ ADJ G w v
     ==> STEPS_TO G (FAN G w v i (j + 1)) (SPOKE G w v (i + 1))
                    (FAN G w v i j) /\
         STEPS_TO G (FAN G w v i j) (FAN G w v i (j + 1))
                    (SPOKE G w v (i + 1)) /\
         STEPS_TO G (SPOKE G w v (i + 1)) (FAN G w v i j)
                    (FAN G w v i (j + 1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [wG; `SPOKE G w (v:A) (i + 1)`; `FAN G w (v:A) i (j + 1)`;
    `FAN G w (v:A) i j`] TRI_STEPS) THEN
  ASM_SIMP_TAC[TIGHT_ROTATION; FAN_TRI]);;

(* the place (j,m): 5 for w, 0 the spokes, 1 the hats, 2, 3, 4 the others *)

let SPOT = new_definition
 `SPOT (G:(A->bool)#(A->A->bool)#(A->A->A)) w v b j m =
    if j = 5 then w else
    if j = 0 then SPOKE G w v (b + m + 1) else
    if j = 1 then FAN G w v (b + m + 1) 1 else FAN G w v (b + m) j`;;

let OUTLET_OK = new_definition
 `OUTLET_OK (G:(A->bool)#(A->A->bool)#(A->A->A)) w v b (j,m,lo,hi) <=>
    lo <= DEG G (SPOT G w v b j m) /\
    (hi = 12 \/ DEG G (SPOT G w v b j m) <= hi)`;;

let OUTLETS_OK = new_definition
 `OUTLETS_OK (G:(A->bool)#(A->A->bool)#(A->A->A)) w v b items <=>
    ALL (OUTLET_OK G w v b) items`;;

let OBEYS_ALL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) m items s t.
     OBEYS G (m,items) s t <=>
     ALL (\(i,lo,hi). let d = DEG G (EL i (V_SEQ (TURN m G) s t)) in
                      lo <= d /\ (hi = 12 \/ d <= hi)) items`,
  REWRITE_TAC[OBEYS; FST; SND; GSYM ALL_MEM; FORALL_PAIR_THM]);;

(* ------------------------------------------------------------------------- *)
(* The vertices v_0, ..., v_16 of a rule as places around w.                 *)
(* ------------------------------------------------------------------------- *)

let rec EL_AT_CONV tm =
  if lhand tm = `0` then REWRITE_CONV[EL; HD] tm else
  (LAND_CONV num_CONV THENC REWR_CONV(CONJUNCT2 EL) THENC
   RAND_CONV(GEN_REWRITE_CONV I [TL]) THENC EL_AT_CONV) tm;;

let V_SEQ_EL =
  let th = CONV_RULE(DEPTH_CONV let_CONV) (SPEC_ALL V_SEQ) in
  map (fun k -> let tm = mk_comb(`EL:num->(A)list->A`,mk_small_numeral k) in
                CONV_RULE(RAND_CONV EL_AT_CONV) (AP_TERM tm th))
      (0--16);;

(* the known steps STEPS_TO G u a c, the vertices with the names (j,m): the  *)
(* unconditional ones for the spokes b + m, and those around the spoke       *)
(* b + m + 1 of degree e + 3                                                 *)

let ou_hyp = `TIGHT (G:(A->bool)#(A->A->bool)#(A->A->A)) /\ ADJ G w v`;;

let ou_norm = CONV_RULE(TOP_DEPTH_CONV(NUM_ADD_CONV ORELSEC
  GEN_REWRITE_CONV I [GSYM ADD_ASSOC]));;

let ou_num = mk_small_numeral;;

let ou_free = List.concat (map (fun m ->
  let i = mk_binop `(+):num->num->num` `b:num` (ou_num m) in
  CONJUNCTS(ou_norm(MP (SPECL [wG; `w:A`; `v:A`; i]
    STEPS_HAT) (ASSUME ou_hyp)))) (1--11));;

let ou_free_all = map (CONV_RULE(REWR_CONV STEPS_TO)) ou_free;;

let ou_fan m d =            (* hypothesis: the spoke b + m + 1 has degree d *)
  let i = mk_binop `(+):num->num->num` `b:num` (ou_num m) in
  let e = d - 3 in
  let last = ou_norm (SPECL [wG; `w:A`; `v:A`; i; ou_num e] FAN_LAST) in
  let deg = mk_eq(lhand(rand(rand(lhand(concl last)))),ou_num d) in
  let last = MP last (CONJ (CONJUNCT1(ASSUME ou_hyp))
                 (CONJ (CONJUNCT2(ASSUME ou_hyp)) (ASSUME deg))) in
  let ends = [el 2 (CONJUNCTS last); el 3 (CONJUNCTS last)] in
  let fan j = CONJUNCTS(REWRITE_RULE ends (ou_norm
    (MP (SPECL [wG; `w:A`; `v:A`; i; ou_num j] STEPS_FAN)
        (ASSUME ou_hyp)))) in
  map (CONV_RULE(REWR_CONV STEPS_TO)) (List.concat (map fan (1--(e - 1))));;

(* a term made of steps is a place                                           *)

let ou_table ths = List.concat (map (fun th ->
  map (fun t -> lhand(concl t),t) (CONJUNCTS th)) ths);;

let rec ou_eval tab tm =
  if not (is_comb tm && is_comb (rator tm)) ||
     not (mem (fst(strip_comb tm)) [`NEXT:(A->bool)#(A->A->bool)#(A->A->A)
       ->A->A->A`; `PREV:(A->bool)#(A->A->bool)#(A->A->A)->A->A->A`])
  then REFL tm else
  let th = MK_COMB(AP_TERM (rator(rator tm)) (ou_eval tab (lhand tm)),
                   ou_eval tab (rand tm)) in
  TRANS th (assoc (rand(concl th)) tab);;

let ou_SPOT,ou_OK =
  let ord vs th = GENL vs (SPEC_ALL th) in
  let vs = [wG; `w:A`; `v:A`; `b:num`; `j:num`; `m:num`] in
  ord vs SPOT,ord (vs @ [`lo:num`; `hi:num`]) OUTLET_OK;;

let ou_spot tm =
  let index t = dest_small_numeral(rand t) in
  let j,m = match strip_comb tm with
      Var("w",_),[] -> 5,4
    | Const("SPOKE",_),l -> 0,index (last l) - 1
    | Const("FAN",_),l ->
        let j = dest_small_numeral (last l) and k = index (el 3 l) in
        if j = 1 then 1,k - 1 else j,k
    | _ -> failwith "ou_spot" in
  let th = SPECL [wG; `w:A`; `v:A`; `b:num`; ou_num j; ou_num m] ou_SPOT in
  let th = CONV_RULE(RAND_CONV(REWRITE_CONV[ARITH])) (ou_norm th) in
  if rand(concl th) = tm then (j,m),SYM th else failwith "ou_spot: other";;

let OU_CONJ = TAUT `(a <=> b) ==> (b ==> (c <=> d)) ==>
                    (a /\ c <=> b /\ d)`;;

let OU_DEG = ARITH_RULE `n <= d /\ (n = 12 \/ d <= n) /\ n < 12 ==> d = n`;;

let OU_LAMBDA =
  let tm = `(\(i,lo,hi). let d = DEG (G:(A->bool)#(A->A->bool)#(A->A->A))
                             (EL i (V_SEQ (TURN m G) s t)) in
                         lo <= d /\ (hi = 12 \/ d <= hi)) (i,lo,hi)` in
  (GEN_BETA_CONV THENC let_CONV) tm;;

(* one rule: inward from the spoke b + 5 to w or outward                     *)

let ou_rule inward rule =
  let flag,items = dest_pair rule in
  let turn = CONV_RULE(RAND_CONV(REWRITE_CONV[]))
                      (ISPECL [flag;wG] TURN) in
  let sp = `SPOKE G w v (b + 5):A` in
  let s,t = if inward then sp,`w:A` else `w:A`,sp in
  let ob = SPECL [wG; flag; items; s; t] OBEYS_ALL in
  let vs = map (fun th -> CONV_RULE(RAND_CONV(TOP_DEPTH_CONV
      (REWR_CONV turn)))
    (INST [s,`s:A`; t,`t:A`] (INST [mk_comb(mk_comb(`TURN:bool->
      (A->bool)#(A->A->bool)#(A->A->A)->A->A->A`,flag),wG),`f:A->A->A`] th)))
    V_SEQ_EL in
  let rec go tab = function
      [] -> failwith "ou_rule"
    | (i,lo,hi)::rest ->
        let v = el i vs in
        let ev = TRANS v (ou_eval tab (rand(concl v))) in
        let (j,m),sth = ou_spot (rand(concl ev)) in
        let pos = TRANS ev sth in
        let inst = INST [ou_num i,`i:num`; ou_num lo,`lo:num`;
          ou_num hi,`hi:num`; flag,`m:bool`; s,`s:A`; t,`t:A`] OU_LAMBDA in
        let left = CONV_RULE(RAND_CONV(SUBS_CONV
          [AP_TERM `DEG (G:(A->bool)#(A->A->bool)#(A->A->A))` pos])) inst in
        let ok = SPECL [wG; `w:A`; `v:A`; `b:num`; ou_num j; ou_num m;
          ou_num lo; ou_num hi] ou_OK in
        let here = TRANS left (SYM ok) in
        let item = mk_pair(ou_num j,mk_pair(ou_num m,
                     mk_pair(ou_num lo,ou_num hi))) in
        if rest = [] then here,[item] else
        let tab',deg =
          if lo = hi && j = 0 && lo < 9 then
            let fan = ou_fan m lo in
            let b = rand(concl here) in
            let bod = EQ_MP ok (ASSUME b) in
            let d = MATCH_MP OU_DEG (CONJ (CONJUNCT1 bod) (CONJ
              (CONJUNCT2 bod) (EQT_ELIM(NUM_LT_CONV
                 (mk_binop `(<):num->num->bool` (ou_num lo) `12`))))) in
            let d = CONV_RULE(LAND_CONV(RAND_CONV
                      (REWR_CONV (SYM sth)))) d in
            ou_table fan @ tab,Some d
          else tab,None in
        let more,its = go tab' rest in
        let more = match deg with Some d -> PROVE_HYP d more | None -> more in
        MATCH_MP (MATCH_MP OU_CONJ here) (DISCH (rand(concl here)) more),
        item::its in
  let its = map (fun p -> let i,q = dest_pair p in
                          let lo,hi = dest_pair q in
    dest_small_numeral i,dest_small_numeral lo,dest_small_numeral hi)
    (dest_list items) in
  let th,its' = go (ou_table ou_free_all) its in
  let out = mk_list(its',`:num#num#num#num`) in
  let all = GEN_REWRITE_CONV TOP_DEPTH_CONV [ALL; AND_CLAUSES] in
  let ob = CONV_RULE(RAND_CONV all) ob in
  let ok = SPECL [wG; `w:A`; `v:A`; `b:num`; out]
    (GENL [wG; `w:A`; `v:A`; `b:num`; `items:(num#num#num#num)list`]
      (SPEC_ALL OUTLETS_OK)) in
  let ok = CONV_RULE(RAND_CONV all) ok in
  out,TRANS ob (TRANS th (SYM ok));;

(* all rules                                                                 *)

let ou_rules inward = unzip (map (ou_rule inward)
                              (dest_list(rand(concl RULES))));;

let in_lists,in_ths = ou_rules true;;
let out_lists,out_ths = ou_rules false;;

let INLETS = new_definition
 (mk_eq(`INLETS:((num#num#num#num)list)list`,
        mk_list(in_lists,`:(num#num#num#num)list`)));;

let OUTLETS = new_definition
 (mk_eq(`OUTLETS:((num#num#num#num)list)list`,
        mk_list(out_lists,`:(num#num#num#num)list`)));;

let FILTER_SAME = prove
 (`(!(P:A->bool) (Q:B->bool).
      LENGTH (FILTER P []) = LENGTH (FILTER Q [])) /\
   (!(P:A->bool) (Q:B->bool) x l y m.
      (P x <=> Q y) /\ LENGTH (FILTER P l) = LENGTH (FILTER Q m)
      ==> LENGTH (FILTER P (CONS x l)) = LENGTH (FILTER Q (CONS y m)))`,
  REWRITE_TAC[LIST_FILTER; LENGTH] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH]);;

(* what goes from the spoke b + 5 to w, and what goes back                   *)

let FLOW_IN,FLOW_OUT =
  let tac def ths =
    REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[FLOW; RULES; def] THEN
    MAP_EVERY (fun th ->
      MATCH_MP_TAC(CONJUNCT2 FILTER_SAME) THEN CONJ_TAC THENL
       [CONV_TAC(LAND_CONV BETA_CONV) THEN MP_TAC(ASSUME ou_hyp) THEN
        DISCH_THEN(fun h -> ACCEPT_TAC(PROVE_HYP h th)); ALL_TAC]) ths THEN
    REWRITE_TAC[CONJUNCT1 FILTER_SAME] in
  prove
   (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v b.
       TIGHT G /\ ADJ G w v
       ==> FLOW G (SPOKE G w v (b + 5)) w =
           LENGTH (FILTER (OUTLETS_OK G w v b) INLETS)`,
    tac INLETS in_ths),
  prove
   (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v b.
       TIGHT G /\ ADJ G w v
       ==> FLOW G w (SPOKE G w v (b + 5)) =
           LENGTH (FILTER (OUTLETS_OK G w v b) OUTLETS)`,
    tac OUTLETS out_ths);;

(* ------------------------------------------------------------------------- *)
(* The mirror image has the same charges.                                    *)
(* ------------------------------------------------------------------------- *)

let V_SEQ_CONG = prove
 (`!(R:A->A->bool) f g s t.
     (!u a. R u a ==> f u a = g u a /\ R u (f u a) /\ R (f u a) u /\
                      R (f u a) a /\ R a (f u a)) /\
     R s t /\ R t s
     ==> V_SEQ f s t = V_SEQ g s t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!u a:A. R u a ==> f u a :A = g u a /\ R u (g u a) /\ R (g u a) u /\
                      R (g u a) a /\ R a (g u a)`
  MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_forall o concl)) THEN DISCH_TAC THEN
  MAP_EVERY (fun (u,a) ->
    FIRST_ASSUM(MP_TAC o SPECL [u; a] o check (is_forall o concl)) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC])
   (let g u a = mk_comb(mk_comb(`g:A->A->A`,u),a) in
    let s = `s:A` and t = `t:A` in
    let v2 = g s t and v3 = g t s in
    let v4 = g s v2 and v5 = g v3 s and v6 = g v2 t in
    let v8 = g v4 v2 and v9 = g v3 v5 and v12 = g s v4 and v15 = g v6 t in
    [s,t; t,s; s,v2; v3,s; v2,t; t,v3; v4,v2; v3,v5; s,v4; v5,s; v6,t;
     v8,v2; v3,v9; s,v12; v15,t]) THEN
  CONV_TAC(BINOP_CONV(REWR_CONV V_SEQ THENC DEPTH_CONV let_CONV)) THEN
  ASM_REWRITE_TAC[]);;

let MIRROR_PREV = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u a.
     TIGHT G /\ ADJ G u a ==> PREV (MIRROR G) u a = NEXT G u a`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP TIGHT_ROTATION o MATCH_MP TIGHT_MIRROR) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN DISCH_TAC THEN
  MATCH_MP_TAC PREV_EQ THEN ASM_REWRITE_TAC[MIRROR_PARTS] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ];
    MATCH_MP_TAC PREV_EQ THEN ASM_REWRITE_TAC[]]);;

let MIRROR_OBEYS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) m items s t.
     TIGHT G /\ ADJ G s t
     ==> (OBEYS (MIRROR G) (m,items) s t <=> OBEYS G (~m,items) s t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `V_SEQ (TURN m (MIRROR (G:(A->bool)#(A->A->bool)#(A->A->A))))
                  s t = V_SEQ (TURN (~m) G) s t` ASSUME_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[OBEYS; FST; SND; DEG; MIRROR_PARTS]] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
  BOOL_CASES_TAC `m:bool` THEN REWRITE_TAC[TURN; MIRROR_PARTS] THEN
  MATCH_MP_TAC(ISPEC `ADJ (G:(A->bool)#(A->A->bool)#(A->A->A))` V_SEQ_CONG)
  THEN ASM_REWRITE_TAC[] THEN
  (CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC ADJ_ROTATE THEN ASM_REWRITE_TAC[]])
  THEN REPEAT GEN_TAC THEN DISCH_TAC THEN ASM_SIMP_TAC[MIRROR_PREV] THEN
  MP_TAC(ISPECL [wG; `u:A`; `a:A`] NEXT_TRI) THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[TRI_ENDS]);;

(* the rules come in pairs of mirror images; three rules are their own       *)

let SPOKE_BASE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v.
     TIGHT G /\ ADJ G w v ==> ?b. SPOKE G w v (b + 5) = v`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `5 * DEG G (w:A) - 5` THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`] NEXT_PERIOD) THEN
  ASM_SIMP_TAC[TIGHT_ROTATION] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ARITH_RULE `0 < d ==> 5 * d - 5 + 5 = 5 * d`] THEN
  SUBGOAL_THEN `v = SPOKE G w (v:A) 0` (fun th -> GEN_REWRITE_TAC RAND_CONV
    [th]) THENL [REWRITE_TAC[SPOKE; FPOW]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPOKE_EQ; MOD_0] THEN ONCE_REWRITE_TAC[MULT_SYM] THEN
  REWRITE_TAC[MOD_MULT]);;

let ou_alone =
  let rec go = function
      a::b::t when snd(dest_pair a) = snd(dest_pair b) -> go t
    | a::t -> snd(dest_pair a)::go t
    | [] -> [] in
  go (dest_list(rand(concl RULES)));;

let ALONE_SAME = map (fun items ->
  let both = map (fun m -> snd(ou_rule true (mk_pair(m,items)))) [`F`; `T`] in
  let same th = CONV_RULE(RAND_CONV(REWRITE_CONV[OUTLETS_OK; ALL])) th in
  let a = same (hd both) and b = same (el 1 both) in
  let eq = CONJ_ACI_RULE(mk_eq(rand(concl a),rand(concl b))) in
  TRANS a (TRANS eq (SYM b))) ou_alone;;

let FILTER_SWAP = prove
 (`(P a <=> Q b) /\ (P b <=> Q a) /\
   LENGTH (FILTER P l) = LENGTH (FILTER Q l)
   ==> LENGTH (FILTER P (CONS (a:A) (CONS b l))) =
       LENGTH (FILTER Q (CONS a (CONS b l)))`,
  STRIP_TAC THEN ASM_CASES_TAC `(Q:A->bool) a` THEN
  ASM_CASES_TAC `(Q:A->bool) b` THEN
  ASM_REWRITE_TAC[LIST_FILTER; LENGTH] THEN ASM_MESON_TAC[]);;

let FILTER_KEEP = prove
 (`(P a <=> Q a) /\ LENGTH (FILTER P l) = LENGTH (FILTER Q l)
   ==> LENGTH (FILTER P (CONS (a:A) l)) = LENGTH (FILTER Q (CONS a l))`,
  STRIP_TAC THEN ASM_CASES_TAC `(Q:A->bool) a` THEN
  ASM_REWRITE_TAC[LIST_FILTER; LENGTH] THEN ASM_MESON_TAC[]);;

let MIRROR_FLOW = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) s t.
     TIGHT G /\ ADJ G s t ==> FLOW (MIRROR G) s t = FLOW G s t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m items. OBEYS (MIRROR G) (m,items) s (t:A) <=>
                          OBEYS G (~m,items) s t` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MIRROR_OBEYS]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ G (t:A) s` ASSUME_TAC THENL
   [ASM_MESON_TAC[TIGHT_ROTATION; ROTATION_ADJ]; ALL_TAC] THEN
  MP_TAC(ISPECL [wG; `t:A`; `s:A`] SPOKE_BASE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `b:num`) THEN
  MAP_EVERY (fun th -> MP_TAC(DISCH_ALL
     (INST [`t:A`,`w:A`; `s:A`,`v:A`] th))) ALONE_SAME THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[FLOW; RULES] THEN
  (let here = CONV_TAC(BINOP_CONV BETA_CONV) THEN ASM_REWRITE_TAC[] in
   let rec go = function
      a::b::l when snd(dest_pair a) = snd(dest_pair b) ->
        MATCH_MP_TAC FILTER_SWAP THEN
        CONJ_TAC THENL [here; CONJ_TAC THENL [here; go l]]
    | a::l -> MATCH_MP_TAC FILTER_KEEP THEN CONJ_TAC THENL [here; go l]
    | [] -> ALL_TAC in
   go (dest_list(rand(concl RULES)))) THEN
  REWRITE_TAC[LIST_FILTER]);;

let MIRROR_CHARGE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w.
     TIGHT G ==> CHARGE (MIRROR G) w = CHARGE G w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CHARGE; DEG; MIRROR_PARTS] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC ISUM_EQ THEN REWRITE_TAC[IN_ELIM_THM] THEN
  X_GEN_TAC `v:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ADJ G (v:A) w` ASSUME_TAC THENL
   [ASM_MESON_TAC[TIGHT_ROTATION; ROTATION_ADJ]; ASM_SIMP_TAC[MIRROR_FLOW]]);;

type_invention_error := false;;
