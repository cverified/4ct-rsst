(* ========================================================================= *)
(* Evaluation in the logic: the data in the machine code program             *)
(* build/m/verified.hol are the tables of the 633 good configurations        *)
(* (GOOD_DATA).  The numbering of the edges is read from                     *)
(* build/m/verified.edges; if it is wrong the check fails.                   *)
(* ========================================================================= *)

needs "tables.ml";;

type_invention_error := true;;

(* lists by their tails: SUFL y k l says that l is what remains of y after   *)
(* k elements                                                                *)

let SUFL = new_definition
 `SUFL (y:B list) k l <=> !i. EL (k + i) y = EL i l`;;

let tb_sufl0,tb_sufl1,tb_sufl2 = (tb_three o prove)
 (`SUFL (y:B list) 0 y /\
   (SUFL (y:B list) k (CONS h t) ==> EL k y = h) /\
   (SUFL (y:B list) k (CONS h t) ==> k + 1 = n ==> SUFL y n t)`,
  REWRITE_TAC[SUFL; ADD_CLAUSES] THEN CONJ_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[EL; HD; ADD_CLAUSES];
    DISCH_TAC THEN DISCH_THEN(SUBST1_TAC o SYM) THEN GEN_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC i`) THEN
    REWRITE_TAC[EL; TL; ARITH_RULE `k + SUC i = (k + 1) + i`]]);;

let tb_next0,tb_next1 = (CONJ_PAIR o prove)
 (`NEXT_FROM (h:num) [u] u = h /\
   NEXT_FROM (h:num) (CONS u (CONS z t)) u = z`,
  REWRITE_TAC[NEXT_FROM; NOT_CONS_NIL; HD]);;

let tb_append0,tb_append = (CONJ_PAIR o prove)
 (`APPEND ([]:num list) r = r /\
   (APPEND (t:num list) r = s ==> APPEND (CONS h t) r = CONS h s)`,
  SIMP_TAC[APPEND]);;

let tb_data0,tb_data = (CONJ_PAIR o prove)
 (`DATA [] [0] /\
   (RING_SIZE C = r ==> CONF_OK C l1 l2 ==> LENGTH l1 = m ==>
    LENGTH l2 = n ==> DATA Cs l ==> APPEND l2 l = s2 ==>
    APPEND l1 (CONS n s2) = s1 ==>
    DATA (CONS C Cs) (CONS r (CONS m s1)))`,
  REWRITE_TAC[DATA] THEN REPEAT DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`l1:num list`; `l2:num list`; `l:num list`] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Facts about small numbers, proved once.                                   *)
(* ------------------------------------------------------------------------- *)

let tb_memo f =
  let h = Hashtbl.create 5000 in
  fun x -> try Hashtbl.find h x with Not_found ->
           let y = f x in Hashtbl.add h x y; y;;

let tb_nums = Array.init 1024 mk_small_numeral;;
let tb_num k = if k < 1024 then tb_nums.(k) else mk_small_numeral k;;

let tb_lt =
  let c = `(<):num->num->bool` in
  tb_memo (fun (a,b) -> NUM_LT_CONV (mk_binop c (tb_num a) (tb_num b)));;
let tb_le =
  let c = `(<=):num->num->bool` in
  tb_memo (fun (a,b) -> NUM_LE_CONV (mk_binop c (tb_num a) (tb_num b)));;
let tb_eq =
  tb_memo (fun (a,b) -> NUM_EQ_CONV (mk_eq(tb_num a,tb_num b)));;
let tb_plus =
  let c = `(+):num->num->num` in
  tb_memo (fun (a,b) -> NUM_ADD_CONV (mk_binop c (tb_num a) (tb_num b)));;
let tb_add1 k = tb_plus (k,1);;

let tb_byte =
  let plus = `(+):num->num->num` and times = `( * ) 256` in
  fun b x ->
    let th = AP_TERM (mk_comb(plus,b)) (NUM_MULT_CONV (mk_comb(times,x))) in
    TRANS th (NUM_ADD_CONV (rand(concl th)));;
let tb_byte1 = tb_memo (fun (b,x) -> tb_byte (tb_num b) (tb_num x));;

let tb_mps = List.fold_left MP;;

(* ------------------------------------------------------------------------- *)
(* One configuration.                                                        *)
(* ------------------------------------------------------------------------- *)

(* w |- BYTS w b0 b1 b2 b3 *)

let tb_bytes_of =
  let vs = [`w:num`; `b0:num`; `b1:num`; `b2:num`; `b3:num`; `x:num`;
            `y:num`] in
  tb_memo (fun w ->
    let b k = (w lsr (8 * k)) land 255 in
    let lt k = tb_lt (b k,256) in
    let t2 = tb_byte1 (b 2,b 3) in
    let x = rand(concl t2) in
    let t1 = tb_byte (tb_num (b 1)) x in
    let y = rand(concl t1) in
    let t0 = tb_byte (tb_num (b 0)) y in
    let ts = [rand(concl t0); tb_num (b 0); tb_num (b 1); tb_num (b 2);
              tb_num (b 3); x; y] in
    tb_mps (INST (zip ts vs) tb_bytes) [lt 0; lt 1; lt 2; lt 3; t2; t1; t0]);;

let tb_check_conf =
  let cv = `C:num#(num#num)list#(num list)list` in
  let nv s = mk_var(s,`:num`) and lv s = mk_var(s,`:num list`)
  and rv s = mk_var(s,`:(num list)list`)
  and pv s = mk_var(s,`:(num#num)list`) in
  let r = nv "r" and m = nv "m" and n = nv "n" and k = nv "k" and j = nv "j"
  and i = nv "i" and a = nv "a" and b = nv "b" and c = nv "c" and u = nv "u"
  and v = nv "v" and w = nv "w" and h = nv "h" and y1 = nv "y" and z = nv "z"
  and p = nv "p" and q = nv "q" and s = nv "s" and b0 = nv "b0"
  and b1 = nv "b1" and b2 = nv "b2" and b3 = nv "b3" in
  let t = lv "t" and l = lv "l" and ln = lv "n" and l1 = lv "l1"
  and l2 = lv "l2" in
  let x = rv "x" and y = rv "y" and tr = rv "t" in
  let es = pv "es" and xs = pv "X" and te = pv "t" in
  let t0 = `T0:num->num` and e = `e:num#num` and bv = `b:bool` in
  let qv = `Q:num->num->bool` in
  let nil = `[]:num list` in
  let nlist l = mk_list(map tb_num l,`:num`) in
  let bn = `:num` and bl = `:num list` and bp = `:num#num` in
  let suflb ty = let f = INST_TYPE [ty,`:B`] in
                 f tb_sufl0,f tb_sufl1,f tb_sufl2 in
  let sufl = suflb bl and suflp = suflb bp in
  let lengthb ty = INST_TYPE [ty,`:B`] tb_length,
                   prove(subst[mk_const("NIL",[ty,`:A`]),
                               mk_var("n",mk_type("list",[ty]))]
                         (mk_eq(mk_comb(mk_const("LENGTH",[ty,`:A`]),
                                        mk_var("n",mk_type("list",[ty]))),
                                `0`)),REWRITE_TAC[LENGTH]) in
  let len_n = lengthb bn and len_l = lengthb bl and len_p = lengthb bp in
  let hv ty = mk_var("h",ty) and tv ty = mk_var("t",mk_type("list",[ty])) in
  (* EL k y = h for all k *)
  let elements (s0,s1,s2) ty l =
    let yv = mk_var("y",mk_type("list",[ty]))
    and hh = hv ty and tt = tv ty in
    let rec go ki th tm =
      if not (is_comb tm) then [] else
      let a,b = dest_cons tm in
      let ins = [l,yv; a,hh; b,tt; tb_num ki,k; tb_num (ki + 1),n] in
      MP (INST ins s1) th ::
      go (ki + 1) (tb_mps (INST ins s2) [th; tb_add1 ki]) b in
    Array.of_list (go 0 (INST [l,yv] s0) l) in
  let length (step,nl) ty =
    let hh = hv ty and tt = tv ty in
    let rec go tm =
      if not (is_comb tm) then nl,0 else
      let a,b = dest_cons tm in
      let th,i0 = go b in
      tb_mps (INST [a,hh; b,tt; tb_num i0,i; tb_num (i0 + 1),n] step)
             [th; tb_add1 i0],i0 + 1 in
    go in
  let true_tm = `T` in
  let dart_nil = INST [`DART1 C T0 m y v`,`P:num->bool`]
                      (INST_TYPE [bn,`:B`] tb_all_nil) in
  let dart_p = `DART1 C T0 m y` and eb_p = `EB m` and eb2_p = `EB2 C es m` in
  let es_nil = INST [`ES C`,`P:num#num->bool`]
                    (INST_TYPE [bp,`:B`] tb_all_nil) in
  let thick_nil = INST
    [`\(a,b). THICK_OK C a b /\ THICK_OK C b a`,`P:num#num->bool`]
    (INST_TYPE [bp,`:B`] tb_all_nil) in
  let succ_c = `RING_SUCC` and pred_c = `RING_PRED` in
  fun conf free words1 edges1 words2 edges2 ->
    let rr,xrows = dest_pair conf in
    let xx,rows = dest_pair xrows in
    let ri = dest_small_numeral rr in
    let rr = tb_num ri in
    let conf = mk_pair(rr,mk_pair(xx,rows)) in
    let cc = [conf,cv; rr,r] in
    let refl = REFL conf in
    let inst0 = INST [conf,cv; rr,r; xx,xs; rows,x] in
    let rsize = MP (inst0 tb_ring_size) refl
    and rthick = MP (inst0 tb_thick) refl
    and rrows = MP (inst0 tb_rows) refl in
    let row = map (map dest_small_numeral o dest_list) (dest_list rows) in
    let rowi = Array.of_list ([] :: row) in
    let nn = Array.length rowi - 1 in
    let lenr,_ = length len_l bl rows in
    let rowth =
      let els = elements sufl bl rows in
      let less = `(<):num->num->bool` in
      Array.init (nn + 1) (fun vi ->
        if vi = 0 then TRUTH else
        let mi = vi - 1 in
        let lt = TRANS (AP_TERM (mk_comb(less,tb_num mi)) lenr)
                       (tb_lt (mi,nn)) in
        let el = els.(mi) in
        tb_mps (INST ([xx,xs; rows,x; tb_num vi,v; tb_num mi,m;
                       rand(concl el),l] @ cc) tb_row)
               [refl; tb_add1 mi; lt; el]) in
    let rowtm v = rand(concl rowth.(v)) in
    (* the darts: member, next vertex *)
    let memt = Hashtbl.create 200 and nxt = Hashtbl.create 200
    and nxi = Hashtbl.create 200 in
    for vi = 1 to nn do
      let lt = rowtm vi in
      let hh = lhand lt in
      let rec mem ui tm =
        let a,b = dest_cons tm in
        let ai = dest_small_numeral a in
        if ai = ui then INST [a,u; b,t] tb_mem1
        else MP (INST [tb_num ui,u; a,v; b,t] tb_mem2) (mem ui b) in
      let rec next ui tm =
        let a,b = dest_cons tm in
        let ai = dest_small_numeral a in
        if ai = ui then
          if is_comb b then
            let c,d = dest_cons b in INST [hh,h; a,u; c,z; d,t] tb_next1
          else INST [hh,h; a,u] tb_next0
        else
          let th = next ui b in
          tb_mps (INST [hh,h; a,y1; tb_num ui,`x:num`; b,t;
                        rand(concl th),z] good_next2) [tb_eq (ai,ui); th] in
      List.iter (fun ui ->
        let uu = tb_num ui and vv = tb_num vi in
        Hashtbl.add memt (vi,ui)
          (tb_mps (INST ([vv,v; uu,u; lt,l] @ cc) tb_mem)
                  [rowth.(vi); mem ui lt]);
        let th = next ui lt in
        let ww = rand(concl th) in
        Hashtbl.add nxi (vi,ui) (dest_small_numeral ww);
        Hashtbl.add nxt (vi,ui)
          (tb_mps (INST ([vv,v; uu,u; hh,h; rand lt,t; ww,w] @ cc) tb_next)
                  [rowth.(vi); th])) rowi.(vi)
    done;
    let ring_succ = Array.init (ri + 1) (fun k -> if k = 0 then TRUTH else
      GOOD_CONV (list_mk_comb(succ_c,[rr;tb_num k])))
    and ring_pred = Array.init (ri + 1) (fun k -> if k = 0 then TRUTH else
      GOOD_CONV (list_mk_comb(pred_c,[rr;tb_num k]))) in
    let value th = dest_small_numeral (rand(concl th)) in
    let bytes w = List.map (fun k -> (w lsr (8 * k)) land 255) [0;1;2;3] in
    (* ALLI Q k l for a table *)
    let alli qtm entry words ltm =
      let rec go ki ws tm =
        match ws with
          [] -> INST [qtm,qv; tb_num ki,k] tb_alli_nil
        | wi::wt ->
            let ww,tl = dest_cons tm in
            let bth = tb_bytes_of wi in
            let bs = bytes wi in
            let ths = map (entry ki) bs in
            tb_mps (INST (zip (map tb_num bs) [b0;b1;b2;b3] @
                          [ww,w; qtm,qv; tb_num ki,k; tb_num (ki + 1),n;
                           tl,t]) tb_alli)
              (bth :: ths @ [tb_add1 ki; go (ki + 1) wt tl]) in
      go 0 words ltm in
    let mklist ws = mk_list(map mk_small_numeral ws,bn) in
    let eb mi mm ji bi =
      if bi = 127 then INST [mm,m; tb_num ji,j] tb_eb127
      else if bi < 64 then
        tb_mps (INST [mm,m; tb_num ji,j; tb_num bi,b] tb_eb1)
               [tb_lt (ji,bi); tb_lt (bi,mi)]
      else
        let ci = bi - 64 in
        tb_mps (INST [mm,m; tb_num ji,j; tb_num bi,b; tb_num ci,c] tb_eb2)
               [tb_plus (ci,64); tb_lt (ji,ci); tb_lt (ci,mi)] in
    let nums l = CONJ (EQT_ELIM (tb_le (2,l))) (EQT_ELIM (tb_le (l,61))) in
    (* table 1 *)
    let m1 = List.length words1 in
    let mm = tb_num m1 in
    let l1t = mklist words1 in
    let len1,_ = length len_n bn l1t in
    let num1 = Hashtbl.create 200 in
    List.iteri (fun k (a,b) -> Hashtbl.add num1 (a,b) k;
                               Hashtbl.add num1 (b,a) k) edges1;
    let yt = mk_list(nil :: map (fun vi ->
      nlist (map (fun ui -> Hashtbl.find num1 (vi,ui)) rowi.(vi)))
      (1--nn),bl) in
    let ells = elements sufl bl yt in
    let ixt = Hashtbl.create 200 in
    for vi = 1 to nn do
      let lt = rowtm vi and el = ells.(vi) in
      let nt = rand(concl el) in
      let rec look ui lt nt =
        let v1,tl = dest_cons lt and a1,tn = dest_cons nt in
        let vi1 = dest_small_numeral v1 in
        if vi1 = ui then INST [v1,u; tl,t; a1,a; tn,l] tb_look1 else
        let th = look ui tl tn in
        tb_mps (INST [tb_num ui,u; v1,v; tl,t; a1,b; tn,l;
                      rand(concl th),a] tb_look2) [tb_eq (vi1,ui); th] in
      List.iter (fun ui ->
        let th = look ui lt nt in
        Hashtbl.add ixt (vi,ui)
         (tb_mps (INST ([tb_num vi,v; tb_num ui,u; lt,l; nt,ln; yt,y;
                         rand(concl th),a] @ cc) tb_ix)
                 [rowth.(vi); el; th])) rowi.(vi)
    done;
    let suf = mk_comb(mk_comb(mk_comb(`SUF`,t0),`0`),l1t) in
    let tval =
      let rec go ki th tm =
        if not (is_comb tm) then [] else
        let ww,tl = dest_cons tm in
        let ins = [ww,w; tl,t; tb_num ki,k; tb_num (ki + 1),n] in
        MP (INST ins tb_suf1) th ::
        go (ki + 1) (tb_mps (INST ins tb_suf2) [th; tb_add1 ki]) tl in
      Array.of_list (go 0 (ASSUME suf) l1t) in
    let wa1 = Array.of_list words1 in
    let enth = tb_memo (fun (ji,bi) ->
      let bs = bytes wa1.(ji) in
      let q = index bi bs in
      let bth = tb_bytes_of wa1.(ji) in
      tb_mps (INST (zip (map tb_num bs) [b0;b1;b2;b3] @
                    [tb_num ji,j; rand(concl tval.(ji)),w]) (el q tb_en))
             [tval.(ji); bth]) in
    let linked = tb_memo (fun (ai,bi) ->
      let ins = [tb_num ai,a; tb_num bi,b] in
      if ai < bi then tb_mps (INST ins tb_link1) [tb_lt (ai,bi); enth (ai,bi)]
      else tb_mps (INST ins tb_link2) [tb_lt (bi,ai); enth (bi,ai)]) in
    let darts vi =
      let ins0 = [tb_num vi,v; yt,y; mm,m] @ cc in
      let rec go tm =
        if not (is_comb tm) then INST ins0 dart_nil else
        let uu,tl = dest_cons tm in
        let ui = dest_small_numeral uu in
        let th = go tl in
        let i1 = Hashtbl.find ixt (vi,ui) and i2 = Hashtbl.find ixt (ui,vi) in
        let ai = value i1 in
        if vi <= ri && value ring_pred.(vi) = ui then
          tb_mps (INST ([uu,u; tl,t; tb_num ai,a] @ ins0) tb_wrap)
            [rsize; tb_le (vi,ri); ring_pred.(vi); i1; i2; tb_lt (ai,m1); th]
        else
          let nx = Hashtbl.find nxt (vi,ui) in
          let wi = value nx in
          let i3 = Hashtbl.find ixt (vi,wi) in
          let bi = value i3 in
          tb_mps (INST ([uu,u; tl,t; tb_num ai,a; tb_num bi,b; tb_num wi,w]
                        @ ins0) tb_dart)
            [nx; i1; i2; i3; tb_lt (ai,m1); linked (ai,bi); th] in
      go (rowtm vi) in
    let dp = INST ([yt,y; mm,m] @ cc) (REFL dart_p) in
    let dp = rand(concl dp) in
    let allrows =
      let rec go ki tm =
        if not (is_comb tm)
        then INST [dp,qv; tb_num ki,k] tb_allrows_nil else
        let a,tl = dest_cons tm in
        tb_mps (INST [dp,qv; tb_num ki,k; tb_num (ki + 1),n; a,l; tl,tr]
                     tb_allrows)
               [darts ki; tb_add1 ki; go (ki + 1) tl] in
      go 1 rows in
    let ringix =
      let rec go ni =
        if ni = 0 then INST ([yt,y] @ cc) tb_ringix0 else
        let th = go (ni - 1) in
        let su = ring_succ.(ni) in
        let si = value su in
        tb_mps (INST ([yt,y; tb_num (ni - 1),i; tb_num ni,n; tb_num si,s]
                      @ cc) tb_ringix)
          [th; tb_add1 (ni - 1); rsize; su; Hashtbl.find ixt (ni,si)] in
      go ri in
    let ebtab = alli (mk_comb(rator eb_p,mm)) (eb m1 mm) words1 l1t in
    let conf1 = GEN t0
     (tb_mps (INST ([rows,x; l1t,l; mm,m; yt,y] @ cc) tb_conf1)
        [free; rsize; rrows; len1; nums m1; ebtab; ringix;
         DISCH suf allrows]) in
    let sizes = CONJ (EQT_ELIM (tb_lt (0,ri)))
      (CONJ (EQT_ELIM (tb_le (ri,14))) (EQT_ELIM (tb_le (ri,m1)))) in
    if xx = mk_const("NIL",[bp,`:A`]) then
      let th = tb_mps (INST ([l1t,l1; mm,m] @ cc) tb_done1)
                      [rsize; sizes; len1; conf1; rthick] in
      th,rsize,len1,snd len_n
    else
    (* table 2 *)
    let thick = map (fun e -> let a,b = dest_pair e in
      dest_small_numeral a,dest_small_numeral b) (dest_list xx) in
    let xxt = tb_memo (fun (ui,vi) ->
      let uu = tb_num ui and vv = tb_num vi in
      let ne (p1,q1) (ui,vi) =
        let ins = [tb_num ui,u; tb_num vi,v; tb_num p1,p; tb_num q1,q] in
        if p1 <> ui then MP (INST ins tb_ne1) (tb_eq (ui,p1))
        else MP (INST ins tb_ne2) (tb_eq (vi,q1)) in
      let rec go l tm =
        match l with
          [] -> INST [uu,u; vv,v] tb_xx1
        | (p1,q1)::l ->
            let tl = rand tm in
            if (p1,q1) = (ui,vi) || (q1,p1) = (ui,vi) then
              let t1,t2 = CONJ_PAIR (INST [uu,u; vv,v; tl,xs] tb_xx3) in
              if p1 = ui then t1 else t2
            else
              let th = go l tl in
              let sw = [tb_num ui,u; tb_num vi,v; tb_num q1,p;
                        tb_num p1,q] in
              let ne2 = if q1 <> ui then MP (INST sw tb_ne1) (tb_eq (ui,q1))
                        else MP (INST sw tb_ne2) (tb_eq (vi,p1)) in
              tb_mps (INST [uu,u; vv,v; tb_num p1,p; tb_num q1,q; tl,xs;
                            rand(concl th),bv] tb_xx2)
                     [ne (p1,q1) (ui,vi); ne2; th] in
      let th = go thick xx in
      tb_mps (INST ([xx,xs; uu,u; vv,v; rand(concl th),bv] @ cc) tb_xx0)
             [rthick; th]) in
    let isthick ui vi = mem (ui,vi) thick || mem (vi,ui) thick in
    let m2 = List.length words2 in
    let mm = tb_num m2 in
    let l2t = mklist words2 in
    let len2,_ = length len_n bn l2t in
    let est = mk_list(map (fun (a,b) -> mk_pair(tb_num a,tb_num b)) edges2,
                      bp) in
    let lene,_ = length len_p bp est in
    let ea = Array.of_list edges2 in
    let eel = elements suflp bp est in
    let se ji ui vi =
      let a,b = ea.(ji) in
      let ins = [est,es; tb_num ji,j; tb_num a,u; tb_num b,v] in
      if (a,b) = (ui,vi) then MP (INST ins tb_se1) eel.(ji)
      else if (b,a) = (ui,vi) then MP (INST ins tb_se2) eel.(ji)
      else failwith "tb_check_conf: edge" in
    let nx v u = try Hashtbl.find nxi (v,u) with Not_found -> 0 in
    let finite (u1,v1,w1) = nx v1 u1 = w1 && nx w1 v1 = u1 &&
                            nx u1 w1 = v1 && (u1 > ri || v1 > ri || w1 > ri) in
    let ft (u1,v1,w1) =
      let big,rule = if u1 > ri then u1,el 0 tb_ft else
                     if v1 > ri then v1,el 1 tb_ft else w1,el 2 tb_ft in
      let f = Hashtbl.find in
      tb_mps (INST ([tb_num u1,u; tb_num v1,v; tb_num w1,w] @ cc) rule)
        [rsize; tb_lt (ri,big); f memt (u1,v1); f memt (v1,w1);
         f memt (w1,u1); f nxt (v1,u1); f nxt (w1,v1); f nxt (u1,w1)] in
    let ent ji bi =
      let ci = if bi < 64 then bi else bi - 64 in
      let a,b0' = ea.(ji) and c0,d = ea.(ci) in
      let cands = flat (map (fun (p1,q1) -> flat (map (fun (p2,q2) ->
        if q1 = p2 then [(p1,q1,q2),true; (q2,q1,p1),false] else [])
        [c0,d; d,c0])) [a,b0'; b0',a]) in
      let good ((u1,v1,w1) as tr,_) = finite tr &&
        (if bi < 64 then not (isthick u1 v1 || isthick v1 w1 || isthick w1 u1)
         else isthick w1 u1) in
      let (u1,v1,w1 as tr),first = find good cands in
      let s1,s2 = if first then se ji u1 v1,se ci v1 w1
                  else se ci u1 v1,se ji v1 w1 in
      let ins = [est,es; tb_num u1,u; tb_num v1,v; tb_num w1,w;
                 tb_num ji,j; tb_num bi,b; tb_num ci,c] @ cc in
      if bi < 64 then
        tb_mps (INST ins (el (if first then 0 else 1) tb_ent))
          [ft tr; xxt (u1,v1); xxt (v1,w1); xxt (w1,u1); tb_lt (bi,64);
           s1; s2]
      else
        tb_mps (INST ins (el (if first then 2 else 3) tb_ent))
          [ft tr; xxt (w1,u1); tb_plus (ci,64); s1; s2] in
    let eb2 ji bi =
      let ins = [est,es; mm,m; tb_num ji,j; tb_num bi,b] @ cc in
      if bi = 127 then INST ins tb_ebb127
      else tb_mps (INST ins tb_ebb) [eb m2 mm ji bi; ent ji bi] in
    let q2 = rand(concl(INST ([est,es; mm,m] @ cc) (REFL eb2_p))) in
    let tab2 = alli q2 eb2 words2 l2t in
    let esall =
      let rec go l tm =
        match l with
          [] -> INST cc es_nil
        | (a,b)::l ->
            let tl = rand tm in
            tb_mps (INST ([tb_num a,u; tb_num b,v; tl,te] @ cc) tb_es)
              [Hashtbl.find memt (a,b); xxt (a,b); go l tl] in
      go edges2 est in
    let ringse =
      let rec go ni =
        if ni = 0 then INST ([est,es] @ cc) tb_ringse0 else
        let th = go (ni - 1) in
        let su = ring_succ.(ni) in
        let si = value su in
        tb_mps (INST ([est,es; tb_num (ni - 1),i; tb_num ni,n; tb_num si,s]
                      @ cc) tb_ringse)
          [th; tb_add1 (ni - 1); rsize; su; se (ni - 1) ni si] in
      go ri in
    let conf2 = tb_mps (INST ([l2t,l; mm,m; est,es] @ cc) tb_conf2)
      [free; rsize; len2; lene; nums m2; EQT_ELIM (tb_le (ri,m2)); tab2;
       ringse; esall] in
    let thickall =
      let rec go l tm =
        match l with
          [] -> INST cc thick_nil
        | (a1,b1)::l ->
            let tl = rand tm in
            let f = Hashtbl.find in
            let w1 = nx b1 a1 and z1 = nx a1 b1 in
            let yes k = mk_eq(lhand(concl(tb_lt (ri,k))),true_tm) in
            let big = if a1 > ri then DISJ1 (tb_lt (ri,a1)) (yes b1)
                      else DISJ2 (yes a1) (tb_lt (ri,b1)) in
            tb_mps (INST ([tb_num a1,a; tb_num b1,b; tb_num w1,w;
                           tb_num z1,z; tl,te] @ cc) tb_thick_ok)
              [f memt (a1,b1); f memt (b1,a1); rsize; big; f nxt (b1,a1);
               xxt (b1,w1); xxt (w1,a1); f nxt (a1,b1); xxt (a1,z1);
               xxt (z1,b1); go l tl] in
      go thick xx in
    let four =
      let th,k = length len_p bp xx in
      let c = `(<=):num->num->bool` in
      EQT_ELIM(TRANS (AP_THM (AP_TERM c th) (tb_num 4)) (tb_le (k,4))) in
    let th = tb_mps (INST ([l1t,l1; l2t,l2; mk_small_numeral m1,m; mm,n;
                            lhand xx,e; rand xx,xs] @ cc) tb_done2)
      [rsize; sizes; len1; conf1; rthick; four; EQT_ELIM (tb_le (ri,m2));
       free; thickall; len2; conf2] in
    th,rsize,len1,len2;;

(* ------------------------------------------------------------------------- *)
(* The words of the program and the numbering of the edges:                  *)
(* [place in GOOD, words of table 1, edges, words of table 2, edges]         *)
(* ------------------------------------------------------------------------- *)

let tb_input,tb_words =
  let words file =
    let c = open_in file in
    let line () = int_of_string (input_line c) in
    let _ = line () in
    let _ = line () in
    let skip = line () in
    for i = 1 to skip do ignore (line ()) done;
    let n = line () in
    let a = Array.init n (fun _ -> line ()) in
    close_in c; a in
  let lines file =
    let c = open_in file in
    let rec go acc =
      match (try Some(input_line c) with End_of_file -> None) with
        None -> close_in c; List.rev acc
      | Some l ->
          let l = if l = "" then [] else String.split_on_char ' ' l in
          go (List.map int_of_string l :: acc) in
    go [] in
  let rec pairs l =
    match l with a::b::l -> (a,b) :: pairs l | _ -> [] in
  let a = words "../build/m/verified.hol" in
  let sub k n = Array.to_list (Array.sub a k n) in
  let rec go p l =
    match l with
      (k::e1)::e2::l ->
        let m1 = a.(p + 1) in
        let m2 = a.(p + 2 + m1) in
        (k,sub (p + 2) m1,pairs e1,sub (p + 3 + m1) m2,pairs e2) ::
        go (p + 3 + m1 + m2) l
    | _ -> [] in
  go 0 (lines "../build/m/verified.edges"),a;;

(* ------------------------------------------------------------------------- *)
(* All of them: DATA Cs l, for the words l of the program.                   *)
(* ------------------------------------------------------------------------- *)

let tb_append_conv =
  let t = `t:num list` and r = `r:num list` and s = `s:num list`
  and h = `h:num` in
  let rec go a l =
    if not (is_comb a) then INST [l,r] tb_append0 else
    let x,b = dest_cons a in
    let th = go b l in
    MP (INST [b,t; l,r; rand(concl th),s; x,h] tb_append) th in
  go;;

let TABLE_DATA =
  let ty = type_of(hd rsst_configurations) in
  let cv = mk_var("C",ty) and csv = mk_var("Cs",mk_type("list",[ty])) in
  let nl s = mk_var(s,`:num list`) and nv s = mk_var(s,`:num`) in
  let conf = Array.of_list rsst_configurations
  and free = Array.of_list good_ok in
  let cons = `CONS:num->num list->num list` in
  let step (k,w1,e1,w2,e2) th =
    let ok,size,len1,len2 = tb_check_conf conf.(k) free.(k) w1 e1 w2 e2 in
    let c = rand(lhand(concl size)) in
    let l1,l2 = rand(rator(concl ok)),rand(concl ok) in
    let m = rand(concl len1) and n = rand(concl len2) in
    let l = rand(concl th) in
    let a2 = tb_append_conv l2 l in
    let s2 = rand(concl a2) in
    let a1 = tb_append_conv l1 (mk_comb(mk_comb(cons,n),s2)) in
    tb_mps (INST [c,cv; rand(concl size),nv "r"; l1,nl "l1"; l2,nl "l2";
                  m,nv "m"; n,nv "n"; rand(rator(concl th)),csv; l,nl "l";
                  s2,nl "s2"; rand(concl a1),nl "s1"] tb_data)
           [size; ok; len1; len2; th; a2; a1] in
  itlist step tb_input tb_data0;;

let GOOD_REDUCED =
  let ty = type_of(hd rsst_configurations) in
  let cs = rand(rator(concl TABLE_DATA)) in
  let p = `REDUCED` in
  let hyp = mk_comb(mk_comb(mk_const("ALL",[ty,`:A`]),p),cs) in
  let cons = prove(`ALL (P:B->bool) (CONS h t) <=> P h /\ ALL P t`,
                   REWRITE_TAC[ALL]) in
  let cons = INST [p,mk_var("P",type_of p)] (INST_TYPE [ty,`:B`] cons) in
  let hv = mk_var("h",ty) and tv = mk_var("t",type_of cs) in
  let rec split th tm =
    if not (is_comb tm) then [] else
    let h,t = dest_cons tm in
    let a,b = CONJ_PAIR(EQ_MP (INST [h,hv; t,tv] cons) th) in
    a :: split b t in
  let ths = Array.make (length tb_input) TRUTH in
  List.iter2 (fun (k,_,_,_,_) th -> ths.(k) <- th) tb_input
             (split (ASSUME hyp) cs);
  DISCH hyp (good_all p (Array.to_list ths));;

type_invention_error := false;;
