(* ========================================================================= *)
(* The configurations in the data of the program for (4.4): a list tris of   *)
(* words i + 32 j + 1024 k + 32768 d (slot k comes after j around i; d is    *)
(* 0 if slot k is known, 15 for a vertex of the ring, otherwise its degree   *)
(* minus 4), and a list pairs of words i + 32 j (not equal, not adjacent).   *)
(* CONF_SEEN is checked by evaluation (conf_seen); CONF_APPEARS says what it *)
(* is good for.                                                              *)
(* ========================================================================= *)

needs "rsst_place.ml";;
needs "rsst_rigid.ml";;

type_invention_error := true;;

let SLOT_I = new_definition `SLOT_I t = t MOD 32`;;
let SLOT_J = new_definition `SLOT_J t = (t DIV 32) MOD 32`;;
let SLOT_K = new_definition `SLOT_K t = (t DIV 1024) MOD 32`;;
let KIND = new_definition `KIND t = t DIV 32768`;;

(* the slots are known when they are used, and get a value only once *)

let STEADY = define
 `(STEADY kn [] <=> T) /\
  (STEADY kn (CONS t l) <=>
     if MEM (SLOT_I t) kn then if MEM (SLOT_J t) kn then
     if KIND t = 0 then if MEM (SLOT_K t) kn then STEADY kn l else F
     else if MEM (SLOT_K t) kn then F else STEADY (CONS (SLOT_K t) kn) l
     else F else F)`;;

let WRITTEN = define
 `(WRITTEN [] = [0;1]) /\
  (WRITTEN (CONS t l) =
     if KIND t = 0 then WRITTEN l else CONS (SLOT_K t) (WRITTEN l))`;;

(* od: the vertices for the slots *)

let CONF_KIND = new_definition
 `CONF_KIND r rows od t <=>
    if KIND t = 0 then T else
    if r < EL (SLOT_K t) od
    then KIND t + 4 = LENGTH (EL (EL (SLOT_K t) od - 1) rows:num list) /\
         KIND t < 8
    else KIND t = 15`;;

let SLOT_TRI = new_definition
 `SLOT_TRI (od:num list) t =
    (EL (SLOT_J t) od,EL (SLOT_I t) od,EL (SLOT_K t) od)`;;

(* row l of the vertex u: the triangles of K at u are in tt, and every edge  *)
(* of K at u is in a triangle of K                                           *)

let CONF_CORNER = new_definition
 `CONF_CORNER r rows (tt:(num#num#num)list) u l v <=>
    if r < v then
      if r < NEXT_IN l v then
        MEM (v,u,NEXT_IN l v) tt \/ MEM (u,NEXT_IN l v,v) tt \/
        MEM (NEXT_IN l v,v,u) tt
      else r < NEXT_IN (EL (v - 1) rows) u
    else T`;;

let CONF_ROWS = define
 `(CONF_ROWS r rows od ks tt k [] <=> T) /\
  (CONF_ROWS r rows od ks tt k (CONS (l:num list) t) <=>
     (if r < k then EX (\s. EL s od = k) ks /\
                    ALL (CONF_CORNER r rows tt k l) l
      else T) /\ CONF_ROWS r rows od ks tt (k + 1) t)`;;

(* the pairs: every two slots with vertices of K are adjacent there or in    *)
(* the list; zs has the slots with their vertices                            *)

let NAMED = define
 `(NAMED r od [] = []) /\
  (NAMED r od (CONS s l) =
     if r < EL s od then CONS (s:num,EL s od:num) (NAMED r od l)
     else NAMED r od l)`;;

let CONF_NEAR = new_definition
 `CONF_NEAR (l:num list) pairs j (i,u) <=>
    if i < j then if MEM u l then T else MEM (i + 32 * j) pairs else T`;;

let CONF_APART = new_definition
 `CONF_APART (rows:(num list)list) pairs zs (j,v) <=>
    ALL (CONF_NEAR (EL (v - 1) rows) pairs j) zs`;;

let CONF_SEEN = new_definition
 `CONF_SEEN (C:num#(num#num)list#(num list)list) (dx,dy,tris,pairs) od <=>
    LENGTH od <= 32 /\ PAIRWISE (\x y. ~(x = y)) od /\
    ALL (\u. ~(u = 0) /\ u <= LENGTH (SND (SND C))) od /\
    ALL (\s. s < LENGTH od) (WRITTEN tris) /\
    FST C < EL 0 od /\ FST C < EL 1 od /\
    dx + 4 = LENGTH (EL (EL 0 od - 1) (SND (SND C))) /\ dx < 8 /\
    dy + 4 = LENGTH (EL (EL 1 od - 1) (SND (SND C))) /\ dy < 8 /\
    STEADY [1;0] tris /\
    ALL (CONF_KIND (FST C) (SND (SND C)) od) tris /\
    CONF_ROWS (FST C) (SND (SND C)) od (WRITTEN tris)
              (MAP (SLOT_TRI od) tris) 1 (SND (SND C)) /\
    (let zs = NAMED (FST C) od (WRITTEN tris) in
     ALL (CONF_APART (SND (SND C)) pairs zs) zs) /\
    ALL (\p. p < 1024) pairs`;;

(* ------------------------------------------------------------------------- *)
(* What a match says: sl s is the vertex in slot s.                          *)
(* ------------------------------------------------------------------------- *)

let SLOTS_HOLD = new_definition
 `SLOTS_HOLD (G:(A->bool)#(A->A->bool)#(A->A->A)) mir sl (dx,dy,tris,pairs) <=>
    CLASS (DEG G (sl 0)) = dx /\ CLASS (DEG G (sl 1)) = dy /\
    (!s. MEM s (WRITTEN tris) ==> sl s IN VERT G) /\
    (!t. MEM t tris
         ==> (if mir then TRI G (sl (SLOT_K t)) (sl (SLOT_I t)) (sl (SLOT_J t))
              else TRI G (sl (SLOT_J t)) (sl (SLOT_I t)) (sl (SLOT_K t))) /\
             (~(KIND t = 0) /\ ~(KIND t = 15)
              ==> CLASS (DEG G (sl (SLOT_K t))) = KIND t)) /\
    (!p. MEM p pairs /\ MEM (p MOD 32) (WRITTEN tris) /\
         MEM (p DIV 32) (WRITTEN tris)
         ==> ~(sl (p MOD 32) = sl (p DIV 32)) /\
             ~ADJ G (sl (p MOD 32)) (sl (p DIV 32)) /\
             ~ADJ G (sl (p DIV 32)) (sl (p MOD 32)))`;;

let CLASS_LOW = prove
 (`!d k. 5 <= d /\ CLASS d = k /\ k < 8 ==> d = k + 4`,
  REWRITE_TAC[CLASS] THEN ARITH_TAC);;

let CONF_ROWS_EL = prove
 (`!r rows od ks tt l k.
     CONF_ROWS r rows od ks tt k l
     ==> !i. i < LENGTH l /\ r < k + i
             ==> EX (\s. EL s od = k + i) ks /\
                 ALL (CONF_CORNER r rows tt (k + i) (EL i l)) (EL i l)`,
  REPLICATE_TAC 5 GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[CONF_ROWS; LENGTH; CONJUNCT1 LT] THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (ANTE_RES_THEN ASSUME_TAC)) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[ADD_CLAUSES; EL; HD] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[LT_SUC; EL; TL; ARITH_RULE `k + SUC i = (k + 1) + i`] THEN
    ASM_REWRITE_TAC[]]);;

let CONF_ROW = prove
 (`!C e od u. CONF_SEEN C e od /\ u IN INNER C
             ==> (?s. MEM s (WRITTEN (FST(SND(SND e)))) /\ EL s od = u) /\
                 (!v. MEM v (ROW C u)
                      ==> CONF_CORNER (RING_SIZE C) (ROWS C)
                            (MAP (SLOT_TRI od) (FST(SND(SND e)))) u
                            (ROW C u) v)`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[CONF_SEEN; INNER; IN_ELIM_THM; RING_SIZE; ROWS; ROW] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CONF_ROWS_EL) THEN
  DISCH_THEN(MP_TAC o SPEC `u - 1`) THEN
  SUBGOAL_THEN `1 + u - 1 = u /\ 1 <= u /\ u - 1 < LENGTH (p2:(num list)list)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM EX_MEM; GSYM ALL_MEM] THEN MESON_TAC[]);;

let STEADY_SLOTS = prove
 (`!l kn. STEADY kn l
          ==> !t. MEM t l
                  ==> !s. s = SLOT_I t \/ s = SLOT_J t \/ s = SLOT_K t
                          ==> MEM s kn \/ MEM s (WRITTEN l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; STEADY] THEN GEN_TAC THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN
  DISCH_THEN(ANTE_RES_THEN (LABEL_TAC "*")) THEN
  ASM_REWRITE_TAC[WRITTEN; MEM] THEN X_GEN_TAC `t':num` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST_ALL_TAC MP_TAC) THENL
   [ASM_MESON_TAC[];
    DISCH_THEN(fun th -> USE_THEN "*" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[MEM] THEN MESON_TAC[];
    ASM_MESON_TAC[];
    DISCH_THEN(fun th -> USE_THEN "*" (MP_TAC o C MATCH_MP th)) THEN
    REWRITE_TAC[MEM] THEN MESON_TAC[]]);;

let WRITTEN_START = prove
 (`!l. MEM 0 (WRITTEN l) /\ MEM 1 (WRITTEN l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[WRITTEN; MEM] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[MEM]);;

let WRITTEN_KIND = prove
 (`!l s. MEM s (WRITTEN l)
         ==> s = 0 \/ s = 1 \/ ?t. MEM t l /\ ~(KIND t = 0) /\ s = SLOT_K t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[WRITTEN; MEM] THEN GEN_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[MEM] THENL
   [DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN MESON_TAC[];
    DISCH_THEN(DISJ_CASES_THEN2 ASSUME_TAC MP_TAC) THENL
     [REPEAT DISJ2_TAC THEN EXISTS_TAC `h:num` THEN ASM_REWRITE_TAC[];
      DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN MESON_TAC[]]]);;

let EL_DISTINCT = prove
 (`!l:num list. PAIRWISE (\x y. ~(x = y)) l
     ==> !i j. i < LENGTH l /\ j < LENGTH l /\ EL i l = EL j l ==> i = j`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[PAIRWISE; LENGTH; CONJUNCT1 LT] THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN STRIP_TAC THEN
  INDUCT_TAC THEN INDUCT_TAC THEN
  ASM_REWRITE_TAC[EL; HD; TL; LT_SUC; SUC_INJ; NOT_SUC] THEN
  ASM_MESON_TAC[MEM_EL]);;

(* the slot of a vertex *)

let SLOT_MAP = prove
 (`!C dx dy tris pairs od (sl:num->A).
     CONF_SEEN C (dx,dy,tris,pairs) od
     ==> ?f. !s. MEM s (WRITTEN tris) ==> f (EL s od) = sl s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONF_SEEN] THEN STRIP_TAC THEN
  EXISTS_TAC `\u. (sl:num->A) (@s. MEM s (WRITTEN tris) /\
                                   EL s (od:num list) = u)` THEN
  X_GEN_TAC `s:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `t:num` THEN REWRITE_TAC[] THEN
  EQ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN STRIP_TAC THEN
  FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP EL_DISTINCT) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ALL (\s. s < LENGTH (od:num list)) (WRITTEN tris)` THEN
  REWRITE_TAC[GSYM ALL_MEM] THEN ASM_MESON_TAC[]);;

(* the facts about the slots as facts about f *)

let SENSED = new_definition
 `SENSED mir (G:(A->bool)#(A->A->bool)#(A->A->A)) x y z <=>
    if mir then TRI G z y x else TRI G x y z`;;

let SENSED_FACTS = prove
 (`!mir (G:(A->bool)#(A->A->bool)#(A->A->A)) x y z.
     SENSED mir G x y z
     ==> SENSED mir G y z x /\ SENSED mir G z x y /\
         ((ADJ G x y /\ ADJ G y z /\ ADJ G z x) \/
          (ADJ G y x /\ ADJ G z y /\ ADJ G x z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SENSED; TRI] THEN COND_CASES_TAC THEN
  MESON_TAC[]);;

let CONF_TRIPLES = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) mir sl f C dx dy tris pairs od.
     CONF_SEEN C (dx,dy,tris,pairs) od /\
     SLOTS_HOLD G mir sl (dx,dy,tris,pairs) /\
     (!s. MEM s (WRITTEN tris) ==> f (EL s od) = sl s)
     ==> !x y z. MEM (x,y,z) (MAP (SLOT_TRI od) tris)
                 ==> SENSED mir G (f x) (f y) (f z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CONF_SEEN; SLOTS_HOLD] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[MEM_MAP; SLOT_TRI; PAIR_EQ] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!s. s = SLOT_I t \/ s = SLOT_J t \/ s = SLOT_K t
                    ==> f (EL s (od:num list)) = (sl:num->A) s`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`tris:num list`; `[1;0]`] STEADY_SLOTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `t:num`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `s:num`) THEN
    ASM_REWRITE_TAC[MEM] THEN MESON_TAC[WRITTEN_START]; ALL_TAC] THEN
  ASM_SIMP_TAC[SENSED] THEN ASM_MESON_TAC[]);;

(* the pairs *)

let PAIR_WORD = prove
 (`!i j. i < 32 /\ j < 32
         ==> (i + 32 * j) MOD 32 = i /\ (i + 32 * j) DIV 32 = j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`i + 32 * j`; `32`; `j:num`; `i:num`] DIVMOD_UNIQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ARITH_TAC; SIMP_TAC[]]);;

let MEM_NAMED = prove
 (`!l r od s. MEM s l /\ r < EL s od ==> MEM (s,EL s od) (NAMED r od l)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[NAMED; MEM] THEN REPEAT GEN_TAC THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[MEM];
    COND_CASES_TAC THEN REWRITE_TAC[MEM] THEN ASM_SIMP_TAC[]]);;

(* the parts of CONF_SEEN that are needed *)

let ENTRY_PARTS = prove
 (`!C dx dy tris pairs od.
     CONF_SEEN C (dx,dy,tris,pairs) od
     ==> (!s. MEM s (WRITTEN tris) ==> s < 32) /\
         (!u. u IN INNER C ==> ?s. MEM s (WRITTEN tris) /\ EL s od = u) /\
         (!u v. u IN INNER C /\ MEM v (ROW C u)
                ==> CONF_CORNER (RING_SIZE C) (ROWS C)
                      (MAP (SLOT_TRI od) tris) u (ROW C u) v) /\
         (!i j. MEM i (WRITTEN tris) /\ MEM j (WRITTEN tris) /\ i < j /\
                RING_SIZE C < EL i od /\ RING_SIZE C < EL j od
                ==> MEM (EL i od) (EL (EL j od - 1) (ROWS C)) \/
                    MEM (i + 32 * j) pairs) /\
         (!t. MEM t tris ==> CONF_KIND (RING_SIZE C) (ROWS C) od t) /\
         dx + 4 = LENGTH (EL (EL 0 od - 1) (ROWS C)) /\ dx < 8 /\
         dy + 4 = LENGTH (EL (EL 1 od - 1) (ROWS C)) /\ dy < 8`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(GEN `u:num` (SPECL [`C:num#(num#num)list#(num list)list`;
    `dx:num,dy:num,tris:num list,pairs:num list`; `od:num list`; `u:num`]
    CONF_ROW)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CONF_SEEN]) THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[GSYM RING_SIZE; GSYM ROWS; GSYM ALL_MEM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[LTE_TRANS]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`WRITTEN tris`; `RING_SIZE C`; `od:num list`; `i:num`]
    MEM_NAMED) THEN
  MP_TAC(SPECL [`WRITTEN tris`; `RING_SIZE C`; `od:num list`; `j:num`]
    MEM_NAMED) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
  REWRITE_TAC[CONF_APART; GSYM ALL_MEM] THEN DISCH_TAC THEN
  DISCH_THEN(ANTE_RES_THEN MP_TAC) THEN
  ASM_REWRITE_TAC[CONF_NEAR] THEN MESON_TAC[]);;

let CONF_PAIRS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) mir sl f C dx dy tris pairs od.
     CONF_SEEN C (dx,dy,tris,pairs) od /\
     SLOTS_HOLD G mir sl (dx,dy,tris,pairs) /\
     (!s. MEM s (WRITTEN tris) ==> f (EL s od) = sl s)
     ==> !u v. u IN INNER C /\ v IN INNER C /\ ~(u = v) /\
               ~MEM u (ROW C v) /\ ~MEM v (ROW C u)
               ==> ~(f u = f v) /\ ~ADJ G (f u) (f v)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC STRIP_ASSUME_TAC) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP ENTRY_PARTS) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(?i. MEM i (WRITTEN tris) /\ EL i od = u) /\
    (?j. MEM j (WRITTEN tris) /\ EL j od = (v:num))`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SLOTS_HOLD]) THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
  SUBGOAL_THEN `~(i:num = j)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `RING_SIZE C < u /\ RING_SIZE C < v /\
                EL (u - 1) (ROWS C) = ROW C u /\
                EL (v - 1) (ROWS C) = ROW C v` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `u IN INNER C` THEN UNDISCH_TAC `v IN INNER C` THEN
    REWRITE_TAC[INNER; IN_ELIM_THM; ROW] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i < 32 /\ j < 32` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:num->A) u = sl i /\ f v = (sl:num->A) j`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `MEM (i + 32 * j) pairs \/ MEM (j + 32 * i) pairs` MP_TAC THENL
   [DISJ_CASES_TAC(ARITH_RULE `i < j \/ j < i \/ i:num = j`) THENL
     [DISJ1_TAC; FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [DISJ2_TAC; ASM_MESON_TAC[]]] THEN
    FIRST_X_ASSUM(fun th ->
      if can (find_term (fun t -> t = `(+):num->num->num`)) (concl th) &&
         is_forall (concl th)
      then MP_TAC(SPECL [`i:num`; `j:num`] th) THEN
           MP_TAC(SPECL [`j:num`; `i:num`] th) else NO_TAC) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    DISCH_THEN(DISJ_CASES_THEN (fun h -> DISCH_THEN(fun th ->
      MP_TAC(REWRITE_RULE[h] (SPEC (lhand(concl h)) th))))) THEN
    ASM_SIMP_TAC[PAIR_WORD] THEN MESON_TAC[]]);;

let NEXT_FROM_MEM = prove
 (`!t (h:B) x. MEM x t ==> NEXT_FROM h t x = h \/ MEM (NEXT_FROM h t x) t`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM; NEXT_FROM] THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `h:B = x` THEN ASM_REWRITE_TAC[] THENL
   [COND_CASES_TAC THEN REWRITE_TAC[] THEN DISJ2_TAC THEN DISJ2_TAC THEN
    MP_TAC(ISPEC `t:B list` list_CASES) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[HD; MEM];
    ASM_MESON_TAC[]]);;

let NEXT_IN_MEM = prove
 (`!l x:B. MEM x l ==> MEM (NEXT_IN l x) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN GEN_TAC THEN
  REWRITE_TAC[NEXT_IN; HD] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`CONS (h:B) t`; `h:B`; `x:B`] NEXT_FROM_MEM) THEN
  ASM_REWRITE_TAC[MEM] THEN MESON_TAC[]);;

let CONF_APPEARS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) mir sl C dx dy tris pairs od.
     MEM C GOOD /\ CONF_SEEN C (dx,dy,tris,pairs) od /\ ROTATION G /\
     (!x. ~ADJ G x x) /\ (!x. x IN VERT G ==> 5 <= DEG G x) /\
     SLOTS_HOLD G mir sl (dx,dy,tris,pairs)
     ==> ?f. APPEARS C G f /\
             !u. u IN INNER C ==> ?s. MEM s (WRITTEN tris) /\ f u = sl s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`; `dx:num`; `dy:num`;
    `tris:num list`; `pairs:num list`; `od:num list`; `sl:num->A`]
    SLOT_MAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `f:num->A`) THEN
  EXISTS_TAC `f:num->A` THEN
  MP_TAC(ISPECL [wG; `mir:bool`; `sl:num->A`; `f:num->A`;
    `C:num#(num#num)list#(num list)list`; `dx:num`; `dy:num`;
    `tris:num list`; `pairs:num list`; `od:num list`] CONF_TRIPLES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  MP_TAC(ISPECL [wG; `mir:bool`; `sl:num->A`; `f:num->A`;
    `C:num#(num#num)list#(num list)list`; `dx:num`; `dy:num`;
    `tris:num list`; `pairs:num list`; `od:num list`] CONF_PAIRS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP ENTRY_PARTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP GOOD_FREE_OK) THEN
  SUBGOAL_THEN
   `!u. u IN INNER C ==> RING_SIZE C < u /\ EL (u - 1) (ROWS C) = ROW C u`
  ASSUME_TAC THENL
   [REWRITE_TAC[INNER; IN_ELIM_THM; ROW] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  (* the triangles *)
  SUBGOAL_THEN
   `!u v w. u IN INNER C /\ v IN INNER C /\ w IN INNER C /\
            MEM u (ROW C v) /\ NEXT_IN (ROW C v) u = w
            ==> SENSED mir G (f u) (f v) ((f:num->A) w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`v:num`; `u:num`] o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "CONF_CORNER")) (concl th))) THEN
    ASM_SIMP_TAC[CONF_CORNER] THEN
    ASM_MESON_TAC[SENSED_FACTS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!u v. u IN INNER C /\ v IN INNER C /\ MEM v (ROW C u)
          ==> ADJ G (f u) ((f:num->A) v)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`; `v:num`]
      FREE_OK_EDGE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `?w. w IN INNER C /\ (NEXT_IN (ROW C u) v = w \/ NEXT_IN (ROW C v) u = w)`
    STRIP_ASSUME_TAC THENL
     [ALL_TAC;
      ASM_MESON_TAC[SENSED_FACTS; ROTATION_ADJ];
      ASM_MESON_TAC[SENSED_FACTS; ROTATION_ADJ]] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:num`; `v:num`] o check (fun th ->
      can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "CONF_CORNER")) (concl th))) THEN
    ASM_SIMP_TAC[CONF_CORNER] THEN
    SUBGOAL_THEN
     `!a b. MEM b (ROW C a) /\ RING_SIZE C < NEXT_IN (ROW C a) b
            ==> NEXT_IN (ROW C a) b IN INNER C` MP_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[INNER; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[FREE_OK_EDGE; NEXT_IN_MEM]; ALL_TAC] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SLOTS_HOLD]) THEN STRIP_TAC THEN
  (* the degrees *)
  SUBGOAL_THEN
   `!u. u IN INNER C
        ==> f u IN VERT G /\ DEG G ((f:num->A) u) = LENGTH (ROW C u)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `?s. MEM s (WRITTEN tris) /\ EL s od = (u:num)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(f:num->A) u = sl(s:num)` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    SUBGOAL_THEN `?k. CLASS (DEG G ((sl:num->A) s)) = k /\ k < 8 /\
                      k + 4 = LENGTH (ROW C u)` STRIP_ASSUME_TAC THENL
     [ALL_TAC;
      FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th ->
        can (find_term ((=) `LENGTH (ROW C u)`)) (concl th))) THEN
      MATCH_MP_TAC CLASS_LOW THEN ASM_SIMP_TAC[]] THEN
    SUBGOAL_THEN `ROW C u = EL (EL s od - 1) (ROWS C) /\
                  RING_SIZE C < EL s od` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      is_eq(concl th) && lhand(concl th) = `ROW C u`)) THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP WRITTEN_KIND) THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN MP_TAC) THENL
     [DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `dx:num` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `dy:num` THEN
      REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
      DISCH_THEN(X_CHOOSE_THEN `t:num` STRIP_ASSUME_TAC)] THEN
    EXISTS_TAC `KIND t` THEN
    SUBGOAL_THEN `CONF_KIND (RING_SIZE C) (ROWS C) od t` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    UNDISCH_TAC `RING_SIZE C < EL s od` THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th ->
      concl th = `s = SLOT_K t`)) THEN
    DISCH_TAC THEN REWRITE_TAC[CONF_KIND] THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o CONJUNCT2 o C MATCH_MP
      (ASSUME `MEM (t:num) tris`)) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST_ALL_TAC THEN
    UNDISCH_TAC `15 < 8` THEN ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN
   `!u v. u IN INNER C /\ v IN INNER C
          ==> (f u = f v ==> u = v) /\
              (MEM v (ROW C u) <=> ADJ G (f u) ((f:num->A) v))`
  (LABEL_TAC "key") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `MEM u (ROW C v) <=> MEM v (ROW C u)` ASSUME_TAC THENL
     [ASM_MESON_TAC[FREE_OK_EDGE]; ALL_TAC] THEN
    ASM_CASES_TAC `MEM v (ROW C u)` THENL
     [SUBGOAL_THEN `ADJ G (f u) ((f:num->A) v)` ASSUME_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST_ALL_TAC THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `u:num = v` THENL
     [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `~((f:num->A) u = f v)`)) (concl th))) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[APPEARS] THEN REPEAT CONJ_TAC THENL
   [USE_THEN "key" (fun th -> MESON_TAC[th]);
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ADJ_FREE] THEN USE_THEN "key" (fun th -> MESON_TAC[th]);
    ASM_CASES_TAC `mir:bool` THENL [DISJ2_TAC; DISJ1_TAC] THEN
    REPEAT GEN_TAC THEN REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`u:num`; `v:num`; `w:num`] o
      check (fun th -> can (find_term (fun t -> is_const t &&
        fst(dest_const t) = "SENSED")) (concl th))) THEN
    ASM_REWRITE_TAC[SENSED] THEN DISCH_THEN MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t ->
      is_const t && fst(dest_const t) = "TRI")) (concl th))) THEN
    REWRITE_TAC[TRI; ADJ_FREE; NEXT_FREE] THEN
    ASM_MESON_TAC[FREE_OK_EDGE]]);;

(* ------------------------------------------------------------------------- *)
(* The evaluation.  All entries: [place in GOOD, slots, dx, dy, tris, pairs].*)
(* ------------------------------------------------------------------------- *)

let TRI_MEM_CONV =
  let nil = prove(`MEM (x:num,y:num,z:num) [] <=> F`,REWRITE_TAC[MEM])
  and [yes;n1;n2;n3] = (CONJUNCTS o prove)
   (`((x = a <=> T) ==> (y = b <=> T) ==> (z = c <=> T) ==>
      (MEM (x:num,y:num,z:num) (CONS (a,b,c) t) <=> T)) /\
     ((x = a <=> F) ==> (MEM (x,y,z) (CONS (a,b,c) t) <=> MEM (x,y,z) t)) /\
     ((y = b <=> F) ==> (MEM (x,y,z) (CONS (a,b,c) t) <=> MEM (x,y,z) t)) /\
     ((z = c <=> F) ==> (MEM (x,y,z) (CONS (a,b,c) t) <=> MEM (x,y,z) t))`,
    SIMP_TAC[MEM; PAIR_EQ]) in
  let vs = [`x:num`; `y:num`; `z:num`; `a:num`; `b:num`; `c:num`] in
  let t = `t:(num#num#num)list` and tt = `T` in
  let three tm = let a,r = dest_pair tm in let b,c = dest_pair r in [a;b;c] in
  fun tm ->
    let l,r = dest_comb tm in
    let xs = three (rand l) in
    let rec conv r =
      if not (is_comb r) then INST (zip xs (fst(chop_list 3 vs))) nil else
      let h,r' = dest_cons r in
      let hs = three h in
      let inst = INST ((r',t) :: zip (xs @ hs) vs) in
      let eq k = NUM_EQ_CONV (mk_eq(List.nth xs k,List.nth hs k)) in
      let no th n = TRANS (MP (inst n) th) (conv r') in
      let e1 = eq 0 in
      if rand(concl e1) <> tt then no e1 n1 else
      let e2 = eq 1 in
      if rand(concl e2) <> tt then no e2 n2 else
      let e3 = eq 2 in
      if rand(concl e3) <> tt then no e3 n3 else
      MP (MP (MP (inst yes) e1) e2) e3 in
    conv r;;

(* EL n l, for numerals n *)

let FAST_EL_CONV ty =
  let zero,succ = (CONJ_PAIR o prove)
   (`EL 0 (CONS (h:B) t) = h /\
     (SUC m = n ==> EL m t = r ==> EL n (CONS (h:B) t) = r)`,
    CONJ_TAC THENL [REWRITE_TAC[EL; HD]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EL; TL]) in
  let zero = INST_TYPE [ty,`:B`] zero and succ = INST_TYPE [ty,`:B`] succ in
  let h = mk_var("h",ty) and r = mk_var("r",ty)
  and t = mk_var("t",mk_type("list",[ty])) in
  let m = `m:num` and n = `n:num` and suc = `SUC` in
  let sucs = Array.init 64 (fun k ->
    NUM_SUC_CONV (mk_comb(suc,mk_small_numeral k))) in
  let rec conv k l =
    let a,b = dest_cons l in
    if k = 0 then INST [a,h; b,t] zero else
    let th = conv (k - 1) b and sth = sucs.(k - 1) in
    MP (MP (INST [a,h; b,t; rand(lhand(concl sth)),m; rand(concl sth),n;
                  rand(concl th),r] succ) sth) th in
  fun tm ->
    let l,r = dest_comb tm in
    let k = dest_small_numeral (rand l) in
    if k >= 64 then failwith "FAST_EL_CONV" else conv k r;;

let conf_compset =
  let cs = good_compset() in
  Compute.scrub_const cs `EL:num->B list->B`;
  let all_append = prove
   (`(MAP (f:B->C) [] = []) /\ (MAP f (CONS h t) = CONS (f h) (MAP f t))`,
    REWRITE_TAC[MAP])
  and ex = prove
   (`(EX (P:B->bool) [] <=> F) /\
     (EX P (CONS h t) <=> if P h then T else EX P t)`,
    REWRITE_TAC[EX] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[])
  and pw = prove
   (`(PAIRWISE (R:num->num->bool) [] <=> T) /\
     (PAIRWISE R (CONS h t) <=> if ALL (R h) t then PAIRWISE R t else F)`,
    REWRITE_TAC[PAIRWISE] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[])
  and rows = prove
   (`(CONF_ROWS r rows od ks tt k [] <=> T) /\
     (CONF_ROWS r rows od ks tt k (CONS l t) <=>
        if r < k then
          if EX (\s. EL s od = k) ks then
          if ALL (CONF_CORNER r rows tt k l) l
          then CONF_ROWS r rows od ks tt (k + 1) t else F else F
        else CONF_ROWS r rows od ks tt (k + 1) t)`,
    REWRITE_TAC[CONF_ROWS] THEN
    MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[])
     [`r < k`; `EX (\s. EL s (od:num list) = k) ks`;
      `ALL (CONF_CORNER r rows tt k l) l`])
  and corner = prove
   (`CONF_CORNER r rows tt u l v <=>
       if r < v then
         let w = NEXT_IN l v in
         if r < w then
           if MEM (v,u,w) tt then T else if MEM (u,w,v) tt then T else
           MEM (w,v,u) tt
         else r < NEXT_IN (EL (v - 1) rows) u
       else T`,
    REWRITE_TAC[CONF_CORNER] THEN CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
    MAP_EVERY (fun t -> ASM_CASES_TAC t THEN ASM_REWRITE_TAC[])
     [`r < (v:num)`; `r < NEXT_IN l (v:num)`;
      `MEM (v,u,NEXT_IN l v) (tt:(num#num#num)list)`;
      `MEM (u,NEXT_IN l v,v) (tt:(num#num#num)list)`]) in
  Compute.add_thms
    [CONJUNCT1 all_append; CONJUNCT2 all_append; CONJUNCT1 ex; CONJUNCT2 ex;
     CONJUNCT1 pw; CONJUNCT2 pw;
     CONJUNCT1 rows; CONJUNCT2 rows; corner; SLOT_I; SLOT_J; SLOT_K; KIND;
     CONJUNCT1 STEADY; CONJUNCT2 STEADY; CONJUNCT1 WRITTEN;
     CONJUNCT2 WRITTEN; CONF_KIND; SLOT_TRI; CONF_NEAR; CONF_APART;
     CONJUNCT1 NAMED; CONJUNCT2 NAMED; CONF_SEEN] cs;
  List.iter (fun (t,n,c) -> Compute.add_conv (t,n,c) cs)
   [`EL:num->num list->num`,2,FAST_EL_CONV `:num`;
    `EL:num->(num list)list->num list`,2,FAST_EL_CONV `:num list`;
    `MEM:num#num#num->(num#num#num)list->bool`,2,TRI_MEM_CONV;
    `( * ):num->num->num`,2,NUM_MULT_CONV;
    `(DIV):num->num->num`,2,NUM_DIV_CONV;
    `(MOD):num->num->num`,2,NUM_MOD_CONV];
  cs;;

let conf_entry (k,od,dx,dy,tris,pairs) =
  let nums l = mk_list(map mk_small_numeral l,`:num`) in
  let c = List.nth rsst_configurations k in
  let e = mk_pair(mk_small_numeral dx,mk_pair(mk_small_numeral dy,
            mk_pair(nums tris,nums pairs))) in
  EQT_ELIM(Compute.WEAK_CBV_CONV conf_compset
    (list_mk_comb(`CONF_SEEN`,[c; e; nums od])));;

(* the words of the program, and the entries in the order of the data *)

let conf_words =
  let c = open_in "../build/m/cartwheel.hol" in
  let line () = int_of_string (input_line c) in
  let _ = line () in
  let _ = line () in
  let skip = line () in
  for i = 1 to skip do ignore (line ()) done;
  let n = line () in
  let a = Array.init n (fun _ -> line ()) in
  close_in c; a;;

(* [dx, dy, where the list starts, its entries (with their places)] *)

let conf_lists =
  let c = open_in "../build/m/cartwheel.slots" in
  let slots () =
    List.map int_of_string (String.split_on_char ' ' (input_line c)) in
  let sub k n = Array.to_list (Array.sub conf_words k n) in
  let rec go dx dy p =
    if conf_words.(p) = 0 then [] else
    let n = conf_words.(p + 2) in
    let m = conf_words.(p + 3 + n) in
    let l = slots () in
    let q = p + conf_words.(p) in
    if q <> p + n + m + 4 then failwith "conf_lists" else
    let e = p,(hd l,tl l,dx,dy,sub (p + 3) n,sub (p + 4 + n) m) in
    e :: go dx dy q in
  let ds = [1;2;3;4;5;6;7;8] in
  let l = List.concat (List.map (fun dx -> List.map (fun dy ->
    let p = conf_words.(16 * dx + dy) in
    let es = go dx dy p in dx,dy,p,es) ds) ds) in
  close_in c; l;;

(* the theorems, by place in GOOD *)

let conf_seen =
  let a = Array.make 633 TRUTH in
  List.iter (fun (_,_,_,l) -> List.iter (fun (_,((k,_,_,_,_,_) as e)) ->
    a.(k) <- conf_entry e) l) conf_lists;
  a;;

type_invention_error := false;;
