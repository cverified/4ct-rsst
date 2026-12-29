(* ========================================================================= *)
(* RSST: deleting, contracting and adding edges of plane graphs.  That the   *)
(* result is plane is from PLANE_EVEN, without counting.                     *)
(* ========================================================================= *)

needs "rsst_plane.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Cyclic permutations: leaving out an element, joining two cycles.          *)
(* ------------------------------------------------------------------------- *)

let CYCLE = new_definition
 `CYCLE (f:B->B) s <=>
    (!x. x IN s ==> f x IN s) /\
    (!x y. x IN s /\ y IN s ==> ?k. FPOW f k x = y)`;;

let CYCLE_CLOSED = prove
 (`!(f:B->B) s. CYCLE f s <=>
     (!x. x IN s ==> f x IN s) /\
     (!p. p SUBSET s /\ ~(p = {}) /\ (!x. x IN p ==> f x IN p) ==> p = s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CYCLE] THEN
  MATCH_MP_TAC(TAUT `(a ==> (b <=> c)) ==> (a /\ b <=> a /\ c)`) THEN
  DISCH_TAC THEN EQ_TAC THEN DISCH_TAC THENL
   [X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
    MATCH_MP_TAC SUBSET_ANTISYM THEN ASM_REWRITE_TAC[SUBSET] THEN
    X_GEN_TAC `y:B` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
    DISCH_THEN(X_CHOOSE_TAC `x:B`) THEN
    SUBGOAL_THEN `?k. FPOW (f:B->B) k x = y` (CHOOSE_THEN
      (SUBST1_TAC o SYM)) THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC FPOW_IN THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`x:B`; `y:B`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `{z:B | ?k. FPOW f k x = z}`) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY] THEN
      REPEAT CONJ_TAC THENL
       [X_GEN_TAC `z:B` THEN DISCH_THEN(CHOOSE_THEN(SUBST1_TAC o SYM)) THEN
        SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC FPOW_IN THEN
        ASM_REWRITE_TAC[];
        MAP_EVERY EXISTS_TAC [`x:B`; `0`] THEN REWRITE_TAC[FPOW];
        MESON_TAC[FPOW]];
      ASM SET_TAC[]]]);;

let SKIP = new_definition
 `SKIP b (f:B->B) x = if f x = b then f b else f x`;;

let CYCLE_SKIP = prove
 (`!(f:B->B) s b. CYCLE f s /\ b IN s ==> CYCLE (SKIP b f) (s DELETE b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CYCLE_CLOSED] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:B->B) b = b ==> s = {b}` ASSUME_TAC THENL
   [DISCH_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM SET_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN REWRITE_TAC[IN_DELETE; SKIP] THEN STRIP_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `p:B->bool` THEN REWRITE_TAC[SKIP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `?x. x IN p /\ (f:B->B) x = b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TAUT `a /\ b <=> ~(a ==> ~b)`; GSYM NOT_FORALL_THM] THEN
    DISCH_TAC THEN SUBGOAL_THEN `p:B->bool = s` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
      ASM_MESON_TAC[]; ASM SET_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:B->B) b IN p` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(b:B) INSERT p = s` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_INSERT] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ASM SET_TAC[]]);;

let JOIN = new_definition
 `JOIN s a b f g (x:B) =
    if x = b then g a else if x = a then f b else
    if x IN s then f x else (g x:B)`;;

let CYCLE_JOIN = prove
 (`!(f:B->B) g s t a b.
     CYCLE f s /\ CYCLE g t /\ DISJOINT s t /\ b IN s /\ a IN t
     ==> CYCLE (JOIN s a b f g) (s UNION t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CYCLE_CLOSED; DISJOINT] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a:B = b)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `JOIN s a b f g (a:B) = f b /\ JOIN s a b f g b = g a /\
    (!x. x IN s /\ ~(x = b) ==> JOIN s a b f g x = f x) /\
    (!x. x IN t /\ ~(x = a) ==> JOIN s a b f g x = g x)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[JOIN] THEN CONJ_TAC THEN X_GEN_TAC `x:B` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[]) THEN ASM SET_TAC[];
    ABBREV_TAC `h = JOIN s a (b:B) f g`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:B` THEN MAP_EVERY ASM_CASES_TAC [`x:B = a`; `x:B = b`] THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `p:B->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(b:B) IN p /\ a IN p` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(!x:B. x IN p /\ x IN s ==> b IN p) /\
                  (!x:B. x IN p /\ x IN t ==> a IN p)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN X_GEN_TAC `x:B` THEN STRIP_TAC THEN
      ONCE_REWRITE_TAC[TAUT `p <=> ~p ==> F`] THEN DISCH_TAC THENL
       [SUBGOAL_THEN `p INTER s:B->bool = s` MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC; ASM SET_TAC[]];
        SUBGOAL_THEN `p INTER t:B->bool = t` MP_TAC THENL
         [FIRST_X_ASSUM MATCH_MP_TAC; ASM SET_TAC[]]] THEN
      (CONJ_TAC THENL [SET_TAC[]; ALL_TAC]) THEN
      (CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
      X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
      ASM_MESON_TAC[];
      ASM SET_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `p INTER s:B->bool = s /\ p INTER t:B->bool = t` MP_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    (CONJ_TAC THENL [SET_TAC[]; ALL_TAC]) THEN
    (CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC]) THEN
    X_GEN_TAC `y:B` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    ASM_MESON_TAC[];
    ASM SET_TAC[]]);;

let ROTATION_CYCLE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)).
     ROTATION G <=> FINITE (VERT G) /\
       (!u v. ADJ G u v ==> u IN VERT G /\ ~(u = v) /\ ADJ G v u) /\
       (!u. CYCLE (NEXT G u) {v | ADJ G u v})`,
  GEN_TAC THEN REWRITE_TAC[ROTATION; CYCLE; IN_ELIM_THM] THEN MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Even sets are even in every set of darts that is closed under FACE.       *)
(* ------------------------------------------------------------------------- *)

let ODD_UNION = prove
 (`!s t:B->bool. FINITE s /\ FINITE t /\ DISJOINT s t
     ==> (ODD (CARD (s UNION t)) <=> ~(ODD (CARD s) <=> ODD (CARD t)))`,
  REWRITE_TAC[DISJOINT] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[CARD_UNION; ODD_ADD]);;

let EVEN_CLOSED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) s D.
     ROTATION G /\ EVEN_EDGES G s /\ D SUBSET DARTS G /\
     (!d. d IN D ==> FACE G d IN D)
     ==> ~ODD (CARD {d | d IN D /\ EDGE d IN s})`,
  REWRITE_TAC[EVEN_EDGES] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n D. CARD D = n /\ D SUBSET DARTS G /\
     (!d. d IN D ==> FACE (G:(A->bool)#(A->A->bool)#(A->A->A)) d IN D)
     ==> ~ODD (CARD {d | d IN D /\ EDGE d IN s})`
   (fun th -> ASM_MESON_TAC[th]) THEN
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `E:A#A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (E:A#A->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[FINITE_SUBSET; ROTATION_FINITE_DARTS]; ALL_TAC] THEN
  ASM_CASES_TAC `E:A#A->bool = {}` THENL
   [ASM_REWRITE_TAC[NOT_IN_EMPTY; EMPTY_GSPEC; CARD_CLAUSES] THEN
    CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [GSYM MEMBER_NOT_EMPTY]) THEN
  DISCH_THEN(X_CHOOSE_TAC `d:A#A`) THEN
  SUBGOAL_THEN `(d:A#A) IN DARTS G` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `REGION G (d:A#A) SUBSET E` ASSUME_TAC THENL
   [REWRITE_TAC[REGION; SUBSET; IN_ELIM_THM; IN_UNIV] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SPEC_TAC(`k:num`,`k:num`) THEN MATCH_MP_TAC FPOW_IN THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CARD (E DIFF REGION G (d:A#A))`) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "n" THEN MATCH_MP_TAC CARD_PSUBSET THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `d:A#A`]
      REGION_REFL) THEN ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `E DIFF REGION G (d:A#A)`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `e:A#A` THEN REWRITE_TAC[IN_DIFF] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `REGION G (FACE G e) = REGION G (e:A#A)` ASSUME_TAC THENL
     [MATCH_MP_TAC REGION_EQ THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[REGION; IN_ELIM_THM; IN_UNIV] THEN EXISTS_TAC `SUC 0` THEN
      REWRITE_TAC[FPOW];
      ASM_MESON_TAC[REGION_EQ; REGION_REFL]]; ALL_TAC] THEN
  SUBGOAL_THEN `~ODD (CARD {e:A#A | e IN REGION G d /\ EDGE e IN s})`
  MP_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `REGION G (d:A#A) IN BDRY G s` MP_TAC THENL
     [REWRITE_TAC[BDRY; REGIONS; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[NOT_IN_EMPTY]]; ALL_TAC] THEN
  SUBGOAL_THEN `{e:A#A | e IN E /\ EDGE e IN s} =
    {e | e IN REGION G d /\ EDGE e IN s} UNION
    {e | e IN E DIFF REGION G d /\ EDGE e IN s}` SUBST1_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`{e:A#A | e IN REGION G d /\ EDGE e IN s}`;
    `{e:A#A | e IN E DIFF REGION G d /\ EDGE e IN s}`] ODD_UNION) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `E:A#A->bool` THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `E:A#A->bool` THEN
      ASM_REWRITE_TAC[] THEN SET_TAC[];
      SET_TAC[]];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Deleting an edge.                                                         *)
(* ------------------------------------------------------------------------- *)

let DEL = new_definition
 `DEL (G:(A->bool)#(A->A->bool)#(A->A->A)) a b =
    (VERT G,
     (\u v. ADJ G u v /\ ~(u = a /\ v = b) /\ ~(u = b /\ v = a)),
     (\u. if u = a then SKIP b (NEXT G a)
          else if u = b then SKIP a (NEXT G b) else NEXT G u))`;;

let DEL_PARTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     VERT (DEL G a b) = VERT G /\
     (!u v. ADJ (DEL G a b) u v <=>
            ADJ G u v /\ ~(u = a /\ v = b) /\ ~(u = b /\ v = a)) /\
     (!u. NEXT (DEL G a b) u =
          if u = a then SKIP b (NEXT G a)
          else if u = b then SKIP a (NEXT G b) else NEXT G u)`,
  REWRITE_TAC[DEL; VERT; ADJ; NEXT]);;

let ROTATION_DEL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     ROTATION G /\ ADJ G a b ==> ROTATION (DEL G a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ROTATION_CYCLE; DEL_PARTS] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `u:A` THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{v | ADJ G a v /\ ~(v = b)} = {v:A | ADJ G a v} DELETE b`
    SUBST1_TAC THENL [SET_TAC[]; MATCH_MP_TAC CYCLE_SKIP] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `{v | ADJ G b v /\ ~(v = a)} = {v:A | ADJ G b v} DELETE a`
    SUBST1_TAC THENL [SET_TAC[]; MATCH_MP_TAC CYCLE_SKIP] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let FACE_DEL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b x y.
     ~(a = b)
     ==> FACE (DEL G a b) (x,y) =
         if FACE G (x,y) = (a,b) then FACE G (b,a)
         else if FACE G (x,y) = (b,a) then FACE G (a,b)
         else FACE G (x,y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FACE; DEL_PARTS; PAIR_EQ] THEN
  MAP_EVERY ASM_CASES_TAC [`y:A = a`; `y:A = b`] THEN
  ASM_REWRITE_TAC[SKIP] THEN TRY(ASM_MESON_TAC[]) THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[]);;

let EDGES_DEL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     ROTATION G ==> EDGES (DEL G a b) = EDGES G DELETE EDGE (a,b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EDGES; EXTENSION; IN_DELETE; IN_IMAGE; EXISTS_PAIR_THM;
              IN_DARTS; DEL_PARTS] THEN
  REWRITE_TAC[GSYM EXTENSION] THEN X_GEN_TAC `e:A->bool` THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[EDGE_EQ] THENL
   [ASM_MESON_TAC[];
    EXISTS_TAC `p1:A` THEN EXISTS_TAC `p2:A` THEN
    UNDISCH_TAC `~(e = EDGE (a:A,b))` THEN
    ASM_REWRITE_TAC[EDGE_EQ] THEN MESON_TAC[]]);;

let CUT_DEL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b p.
     ROTATION G ==> CUT (DEL G a b) p = CUT G p DELETE EDGE (a,b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CUT; EXTENSION; IN_DELETE; IN_ELIM_THM; DEL_PARTS] THEN
  REWRITE_TAC[GSYM EXTENSION] THEN X_GEN_TAC `e:A->bool` THEN
  EQ_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[EDGE_EQ] THENL
   [ASM_MESON_TAC[];
    MAP_EVERY EXISTS_TAC [`u:A`; `v:A`] THEN
    UNDISCH_TAC `~(e = EDGE (a:A,b))` THEN
    ASM_REWRITE_TAC[EDGE_EQ] THEN MESON_TAC[]]);;


let IN_BDRY = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) s r.
     r IN BDRY G s <=>
     r IN REGIONS G /\ ODD (CARD {d | d IN r /\ EDGE d IN s})`,
  REWRITE_TAC[BDRY; IN_ELIM_THM]);;

let TWO_REGIONS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b s.
     ROTATION G /\ ADJ G a b /\
     (!D. D SUBSET DARTS G /\ (!d. d IN D ==> FACE G d IN D) /\
          ((a,b) IN D <=> (b,a) IN D)
          ==> ~ODD (CARD {d | d IN D /\ EDGE d IN s}))
     ==> BDRY G s = {} \/
         BDRY G s = SDIFF {REGION G (a,b)} {REGION G (b,a)}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ADJ G (b:A) a` ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ABBREV_TAC `r1 = REGION G (a:A,b)` THEN
  ABBREV_TAC `r2 = REGION G (b:A,a)` THEN
  SUBGOAL_THEN `r1 IN REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
                r2 IN REGIONS G` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REGIONS_PAIR]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. r IN REGIONS G ==> ((a:A,b) IN r <=> r = r1) /\
                                       ((b,a) IN r <=> r = r2)`
  (ASSUME_TAC o REWRITE_RULE[TAUT
    `(p ==> q /\ r) <=> (p ==> q) /\ (p ==> r)`; FORALL_AND_THM]) THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `r:A#A->bool`]
      REGION_IN) THEN
    ASM_SIMP_TAC[IN_DARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `!r. r IN REGIONS G /\ (r = r1 <=> r = r2)
    ==> ~(r IN BDRY (G:(A->bool)#(A->A->bool)#(A->A->A)) s)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:A#A->bool` o
      check (fun th ->
        can (find_term ((=) `(SUBSET):(A#A->bool)->(A#A->bool)->bool`))
          (concl th))) THEN
    REWRITE_TAC[NOT_IMP] THEN
    CONJ_TAC THENL
     [ALL_TAC; FIRST_X_ASSUM(MP_TAC o check (free_in
        `BDRY:(A->bool)#(A->A->bool)#(A->A->A)->((A->bool)->bool)->
              (A#A->bool)->bool` o concl)) THEN
      ASM_REWRITE_TAC[IN_BDRY]] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[REGION_FINITE]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[REGION_FACE]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(r1 = r2)
    ==> (r1 IN BDRY G s <=>
         r2 IN BDRY (G:(A->bool)#(A->A->bool)#(A->A->A)) s)` ASSUME_TAC THENL
   [DISCH_TAC THEN ASM_REWRITE_TAC[IN_BDRY] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r1 UNION r2:A#A->bool` o
      check (fun th ->
        can (find_term ((=) `(SUBSET):(A#A->bool)->(A#A->bool)->bool`))
          (concl th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[UNION_SUBSET; IN_UNION] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[REGION_FINITE]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[REGION_FACE]; ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN `{d | d IN r1 UNION r2 /\ EDGE d IN s} =
      {d:A#A | d IN r1 /\ EDGE d IN s} UNION {d | d IN r2 /\ EDGE d IN s}`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`{d:A#A | d IN r1 /\ EDGE d IN s}`;
      `{d:A#A | d IN r2 /\ EDGE d IN s}`] ODD_UNION) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC FINITE_RESTRICT THEN ASM_MESON_TAC[REGION_FINITE];
        MATCH_MP_TAC FINITE_RESTRICT THEN ASM_MESON_TAC[REGION_FINITE];
        REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_ELIM_THM;
                    NOT_IN_EMPTY] THEN
        X_GEN_TAC `d:A#A` THEN STRIP_TAC THEN
        SUBGOAL_THEN `(d:A#A) IN DARTS G` ASSUME_TAC THENL
         [ASM_MESON_TAC[REGION_FINITE; SUBSET]; ALL_TAC] THEN
        MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `r1:A#A->bool`;
          `d:A#A`] REGION_IN) THEN
        MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `r2:A#A->bool`;
          `d:A#A`] REGION_IN) THEN
        ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
      DISCH_THEN SUBST1_TAC THEN CONV_TAC TAUT]; ALL_TAC] THEN
  ASM_CASES_TAC `r1 IN BDRY (G:(A->bool)#(A->A->bool)#(A->A->A)) s` THENL
   [DISJ2_TAC THEN
    SUBGOAL_THEN `~(r1:A#A->bool = r2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; IN_SDIFF; IN_SING] THEN
    REWRITE_TAC[GSYM EXTENSION] THEN X_GEN_TAC `r:A#A->bool` THEN
    ASM_CASES_TAC `r:A#A->bool = r1` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `r:A#A->bool = r2` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [IN_BDRY]) THEN
    ASM_MESON_TAC[];
    DISJ1_TAC THEN REWRITE_TAC[EXTENSION; NOT_IN_EMPTY] THEN
    X_GEN_TAC `r:A#A->bool` THEN DISCH_TAC THEN
    ASM_CASES_TAC `r:A#A->bool = r1` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_CASES_TAC `r:A#A->bool = r2` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    FIRST_ASSUM(MP_TAC o CONJUNCT1 o GEN_REWRITE_RULE I [IN_BDRY]) THEN
    ASM_MESON_TAC[]]);;

let DEL_CLOSED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b D.
     ROTATION G /\ ADJ G a b /\ D SUBSET DARTS G /\
     (!d. d IN D ==> FACE G d IN D) /\ ((a,b) IN D <=> (b,a) IN D)
     ==> D DIFF {(a,b),(b,a)} SUBSET DARTS (DEL G a b) /\
         !d. d IN D DIFF {(a,b),(b,a)}
             ==> FACE (DEL G a b) d IN D DIFF {(a,b),(b,a)}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_DARTS; DEL_PARTS; IN_DIFF;
                IN_INSERT; NOT_IN_EMPTY; PAIR_EQ; DE_MORGAN_THM] THEN
    ASM_MESON_TAC[SUBSET; IN_DARTS]; ALL_TAC] THEN
  GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
  ASM_SIMP_TAC[FACE_DEL] THEN
  REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `FACE G (x:A,y) IN D` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ G (x:A) y` ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; IN_DARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `(FACE G (x,y) = (a,b) ==> ~(FACE G (b,a) = (a:A,b))) /\
                (FACE G (x,y) = (b,a) ==> ~(FACE G (a,b) = (b:A,a)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `(x:A,y:A)`;
        `(b:A,a:A)`] FACE_INJ);
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `(x:A,y:A)`;
        `(a:A,b:A)`] FACE_INJ)] THEN
    ASM_REWRITE_TAC[IN_DARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(FACE G (b,a) = (b:A,a)) /\ ~(FACE G (a,b) = (a:A,b))`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FACE; PAIR_EQ]; ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let PLANE_DEL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     PLANE G /\ ADJ G a b ==> PLANE (DEL G a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PLANE_EVEN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ROTATION_DEL; DEL_PARTS; CUT_DEL] THEN
  X_GEN_TAC `s:(A->bool)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `s SUBSET EDGES G /\ ~(EDGE (a:A,b) IN s)` STRIP_ASSUME_TAC
  THENL
   [FIRST_X_ASSUM(MP_TAC o CONJUNCT1 o REWRITE_RULE[EVEN_EDGES]) THEN
    ASM_SIMP_TAC[EDGES_DEL] THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(EDGE (b:A,a) IN s)` ASSUME_TAC THENL
   [SUBGOAL_THEN `EDGE (b:A,a) = EDGE (a,b)` (fun th ->
      ASM_REWRITE_TAC[th]) THEN REWRITE_TAC[EDGE_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `a:A`; `b:A`;
    `s:(A->bool)->bool`] TWO_REGIONS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `D:A#A->bool` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`DEL (G:(A->bool)#(A->A->bool)#(A->A->A)) a b`;
      `s:(A->bool)->bool`; `D DIFF {(a:A,b:A),(b,a)}`] EVEN_CLOSED) THEN
    ASM_SIMP_TAC[ROTATION_DEL; DEL_CLOSED] THEN
    SUBGOAL_THEN `{d | d IN D DIFF {(a,b),(b,a)} /\ EDGE d IN s} =
                  {d:A#A | d IN D /\ EDGE d IN s}` SUBST1_TAC THENL
     [ASM SET_TAC[]; REWRITE_TAC[]]; ALL_TAC] THEN
  STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `s:(A->bool)->bool` o
      check (fun th -> can (find_term is_exists) (concl th))) THEN
    ASM_REWRITE_TAC[EVEN_EDGES] THEN STRIP_TAC THEN
    EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    FIRST_X_ASSUM(MP_TAC o SPEC `SDIFF {EDGE (a:A,b)} s` o
      check (fun th -> can (find_term is_exists) (concl th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[EVEN_EDGES] THEN
      MP_TAC(ISPEC `G:(A->bool)#(A->A->bool)#(A->A->A)` BDRY_ADDITIVE) THEN
      ASM_REWRITE_TAC[ADDITIVE] THEN DISCH_THEN(MP_TAC o SPECL
        [`{EDGE (a:A,b)}`; `s:(A->bool)->bool`]) THEN
      ASM_SIMP_TAC[SING_SUBSET; EDGE_IN; SDIFF_SUBSET; BDRY_EDGE;
                   SDIFF_SELF];
      STRIP_TAC THEN EXISTS_TAC `p:A->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
      REWRITE_TAC[EXTENSION; IN_DELETE; IN_SDIFF; IN_SING] THEN
      REWRITE_TAC[GSYM EXTENSION] THEN X_GEN_TAC `e:A->bool` THEN
      ASM_CASES_TAC `e = EDGE (a:A,b)` THEN ASM_REWRITE_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* Contracting an edge a b whose ends have no common neighbours: b becomes a.*)
(* ------------------------------------------------------------------------- *)

let MERGE = new_definition `MERGE a b (x:A) = if x = b then a else x`;;

let CON = new_definition
 `CON (G:(A->bool)#(A->A->bool)#(A->A->A)) a b =
    (VERT G DELETE b,
     (\x y. ~(x = y) /\
            ?u v. ADJ G u v /\ MERGE a b u = x /\ MERGE a b v = y),
     (\x. if x = a
          then SKIP a (SKIP b (JOIN {v | ADJ G a v} a b (NEXT G a) (NEXT G b)))
          else \y. MERGE a b
                     (NEXT G x (if y = a /\ ~ADJ G x a then b else y))))`;;

let CON_PARTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     VERT (CON G a b) = VERT G DELETE b /\
     (!x y. ADJ (CON G a b) x y <=> ~(x = y) /\
            ?u v. ADJ G u v /\ MERGE a b u = x /\ MERGE a b v = y) /\
     (!x. NEXT (CON G a b) x = if x = a
          then SKIP a (SKIP b (JOIN {v | ADJ G a v} a b (NEXT G a) (NEXT G b)))
          else \y. MERGE a b
                     (NEXT G x (if y = a /\ ~ADJ G x a then b else y)))`,
  REWRITE_TAC[CON; VERT; ADJ; NEXT]);;

let CYCLE_IMAGE = prove
 (`!(f:B->B) s (m:B->C) h.
     CYCLE f s /\ (!x. x IN s ==> h (m x) = x)
     ==> CYCLE (\y. m (f (h y))) (IMAGE m s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CYCLE_CLOSED] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[FUN_IN_IMAGE]; ALL_TAC] THEN
  X_GEN_TAC `p:C->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `{x | x IN s /\ (m:B->C) x IN p} = s` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:B` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(m:B->C) x`) THEN ASM_SIMP_TAC[];
    ASM SET_TAC[]]);;

let CYCLE_EQ = prove
 (`!(f:B->B) g s. CYCLE f s /\ (!x. x IN s ==> g x = f x) ==> CYCLE g s`,
  REWRITE_TAC[CYCLE_CLOSED; SUBSET] THEN REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]]);;

let CON_ADJ_A = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     ROTATION G /\ ADJ G a b
     ==> {y | ADJ (CON G a b) a y} =
         ({v | ADJ G a v} UNION {v | ADJ G b v}) DELETE b DELETE a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DELETE; IN_UNION; CON_PARTS] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [REWRITE_TAC[MERGE] THEN STRIP_TAC THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_eq o concl))) THEN
    REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    STRIP_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `y:A`];
      CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`b:A`; `y:A`]] THEN
    ASM_REWRITE_TAC[MERGE]]);;

let CON_ADJ_X = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b x.
     ROTATION G /\ ADJ G a b /\ ~(x = a) /\ ~(x = b)
     ==> {y | ADJ (CON G a b) x y} = IMAGE (MERGE a b) {v | ADJ G x v}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; CON_PARTS] THEN
  X_GEN_TAC `y:A` THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:A` (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `u:A = x` SUBST_ALL_TAC THENL
     [UNDISCH_TAC `MERGE a b (u:A) = x` THEN REWRITE_TAC[MERGE] THEN
      ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(x:A = v)` ASSUME_TAC THENL
     [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[MERGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC [`x:A`; `v:A`] THEN ASM_REWRITE_TAC[MERGE]]);;

let ROTATION_CON = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     ROTATION G /\ ADJ G a b /\ (!w. ~(ADJ G a w /\ ADJ G b w))
     ==> ROTATION (CON G a b)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ROTATION_CYCLE]) THEN
  REWRITE_TAC[ROTATION_CYCLE] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[CON_PARTS; FINITE_DELETE]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CON_PARTS] THEN MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `u:A`
      (X_CHOOSE_THEN `v:A` STRIP_ASSUME_TAC))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "x" THEN REWRITE_TAC[MERGE; IN_DELETE] THEN
      COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      ASM_MESON_TAC[]]; ALL_TAC] THEN
  X_GEN_TAC `x:A` THEN ASM_CASES_TAC `x:A = a` THENL
   [ASM_SIMP_TAC[CON_ADJ_A] THEN ASM_REWRITE_TAC[CON_PARTS] THEN
    MATCH_MP_TAC CYCLE_SKIP THEN CONJ_TAC THENL
     [MATCH_MP_TAC CYCLE_SKIP THEN
      CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM]] THEN
      MATCH_MP_TAC CYCLE_JOIN THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; DISJOINT] THEN ASM SET_TAC[];
      ASM_REWRITE_TAC[IN_DELETE; IN_UNION; IN_ELIM_THM]]; ALL_TAC] THEN
  ASM_CASES_TAC `x:A = b` THENL
   [SUBGOAL_THEN `{y | ADJ (CON G a b) (x:A) y} = {}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; CON_PARTS; MERGE] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[CYCLE; NOT_IN_EMPTY]; ALL_TAC] THEN
  ASM_SIMP_TAC[CON_ADJ_X] THEN ASM_REWRITE_TAC[CON_PARTS] THEN
  MP_TAC(ISPECL [`NEXT G (x:A):A->A`; `{v:A | ADJ G x v}`;
    `MERGE (a:A) b`; `\y:A. if y = a /\ ~ADJ G x a then b else y`]
    CYCLE_IMAGE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `v:A` THEN REWRITE_TAC[IN_ELIM_THM; MERGE] THEN
  ASM_MESON_TAC[]);;

let MERGE2 = new_definition
 `MERGE2 a b (d:A#A) = (MERGE a b (FST d),MERGE a b (SND d))`;;

let FACE_CON = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b u v.
     ROTATION G /\ ADJ G a b /\ (!w. ~(ADJ G a w /\ ADJ G b w)) /\
     ADJ G u v /\ ~((u,v) = (a,b)) /\ ~((u,v) = (b,a))
     ==> ?e. FACE (CON G a b) (MERGE2 a b (u,v)) = MERGE2 a b e /\
             ~(e = (a,b)) /\ ~(e = (b,a)) /\
             (e = FACE G (u,v) \/
              FACE G (u,v) = (a,b) /\ e = FACE G (a,b) \/
              FACE G (u,v) = (b,a) /\ e = FACE G (b,a) \/
              FACE G (u,v) = (a,b) /\ FACE G (a,b) = (b,a) /\
                e = FACE G (b,a) \/
              FACE G (u,v) = (b,a) /\ FACE G (b,a) = (a,b) /\
                e = FACE G (a,b))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PAIR_EQ] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a /\ ADJ G v u /\ ~(u:A = v)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[MERGE2; FACE; CON_PARTS] THEN
  SUBGOAL_THEN `!x y z:A. ADJ G x y /\ ADJ G x z /\ NEXT G x y = NEXT G x z
                          ==> y = z` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `(y:A,x:A)`;
      `(z:A,x:A)`] FACE_INJ) THEN
    ASM_REWRITE_TAC[IN_DARTS; FACE; PAIR_EQ] THEN
    ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ASM_CASES_TAC `v:A = a` THENL
   [SUBGOAL_THEN `MERGE a b (v:A) = a /\ MERGE a b u = u`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[MERGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `JOIN {v | ADJ G a v} a b (NEXT G a) (NEXT G b) u = NEXT G a (u:A) /\
      JOIN {v | ADJ G a v} a b (NEXT G a) (NEXT G b) b = NEXT G b a /\
      JOIN {v | ADJ G a v} a b (NEXT G a) (NEXT G b) a = NEXT G a b`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[JOIN; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ADJ G a (NEXT G a (u:A)) /\ ADJ G b (NEXT G b (a:A)) /\
                  ADJ G a (NEXT G a (b:A)) /\ ~(NEXT G a u = NEXT G a b)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ROTATION]; ALL_TAC] THEN
    SUBGOAL_THEN `~(NEXT G a u = a:A) /\ ~(NEXT G b a = b:A) /\
                  ~(NEXT G a b = a:A)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    ASM_CASES_TAC `NEXT G a (u:A) = b` THENL
     [ASM_CASES_TAC `NEXT G b (a:A) = a` THENL
       [EXISTS_TAC `(a:A,NEXT G a (b:A))`; EXISTS_TAC `(b:A,NEXT G b (a:A))`];
      EXISTS_TAC `(a:A,NEXT G a (u:A))`] THEN
    ASM_REWRITE_TAC[SKIP; MERGE; PAIR_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `v:A = b` THENL
   [SUBGOAL_THEN `MERGE a b (v:A) = a /\ MERGE a b u = u`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[MERGE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `JOIN {v | ADJ G a v} a b (NEXT G a) (NEXT G b) u = NEXT G b (u:A) /\
      JOIN {v | ADJ G a v} a b (NEXT G a) (NEXT G b) b = NEXT G b a /\
      JOIN {v | ADJ G a v} a b (NEXT G a) (NEXT G b) a = NEXT G a b`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[JOIN; IN_ELIM_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ADJ G b (NEXT G b (u:A)) /\ ADJ G b (NEXT G b (a:A)) /\
                  ADJ G a (NEXT G a (b:A)) /\ ~(NEXT G b u = NEXT G b a)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ROTATION]; ALL_TAC] THEN
    SUBGOAL_THEN `~(NEXT G b u = b:A) /\ ~(NEXT G b a = b:A) /\
                  ~(NEXT G a b = a:A)`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    ASM_CASES_TAC `NEXT G b (u:A) = a` THENL
     [ASM_CASES_TAC `NEXT G a (b:A) = b` THENL
       [EXISTS_TAC `(b:A,NEXT G b (a:A))`; EXISTS_TAC `(a:A,NEXT G a (b:A))`];
      EXISTS_TAC `(b:A,NEXT G b (u:A))`] THEN
    ASM_REWRITE_TAC[SKIP; MERGE; PAIR_EQ] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `(v:A,NEXT G v (u:A))` THEN ASM_REWRITE_TAC[PAIR_EQ] THEN
  SUBGOAL_THEN `MERGE a b (v:A) = v` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[MERGE]; ASM_REWRITE_TAC[PAIR_EQ]] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[MERGE] THEN
  ASM_CASES_TAC `u:A = b` THENL
   [SUBGOAL_THEN `~ADJ G (v:A) a` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ASM_CASES_TAC `u:A = a` THENL
   [SUBGOAL_THEN `ADJ G (v:A) a` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[]; ASM_REWRITE_TAC[]]);;

let MERGE2_INJ = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b d e.
     ROTATION G /\ ADJ G a b /\ (!w. ~(ADJ G a w /\ ADJ G b w)) /\
     d IN DARTS G /\ e IN DARTS G /\
     ~(d = (a,b)) /\ ~(d = (b,a)) /\ ~(e = (a,b)) /\ ~(e = (b,a)) /\
     MERGE2 a b d = MERGE2 a b e
     ==> d = e`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  REWRITE_TAC[IN_DARTS; MERGE2; PAIR_EQ; MERGE] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `u:A`; `v:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a /\ ADJ G v u /\ ADJ G y x /\
                ~(u:A = v) /\ ~(x = y)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check
    (fun th -> can (find_term is_cond) (concl th)))) THEN
  MAP_EVERY ASM_CASES_TAC [`x:A = b`; `y:A = b`; `u:A = b`; `v:A = b`] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let CON_CLOSED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b D.
     ROTATION G /\ ADJ G a b /\ (!w. ~(ADJ G a w /\ ADJ G b w)) /\
     D SUBSET DARTS G /\ (!d. d IN D ==> FACE G d IN D)
     ==> IMAGE (MERGE2 a b) (D DIFF {(a,b),(b,a)}) SUBSET DARTS (CON G a b) /\
         !d. d IN IMAGE (MERGE2 a b) (D DIFF {(a,b),(b,a)})
             ==> FACE (CON G a b) d IN
                 IMAGE (MERGE2 a b) (D DIFF {(a,b),(b,a)})`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  REWRITE_TAC[FORALL_PAIR_THM; IN_DIFF; IN_INSERT; NOT_IN_EMPTY;
              DE_MORGAN_THM] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
  (SUBGOAL_THEN `ADJ G (u:A) v` ASSUME_TAC THENL
    [ASM_MESON_TAC[SUBSET; IN_DARTS]; ALL_TAC]) THENL
   [REWRITE_TAC[MERGE2; IN_DARTS; CON_PARTS] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `~(u:A = v)` MP_TAC THENL
       [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[PAIR_EQ]) THEN REWRITE_TAC[MERGE] THEN
      ASM_MESON_TAC[]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `a:A`; `b:A`; `u:A`;
    `v:A`] FACE_CON) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:A#A` (CONJUNCTS_THEN2 SUBST1_TAC
    STRIP_ASSUME_TAC)) THEN
  MATCH_MP_TAC FUN_IN_IMAGE THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

let PLANE_CON = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     PLANE G /\ ADJ G a b /\ (!w. ~(ADJ G a w /\ ADJ G b w))
     ==> PLANE (CON G a b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PLANE_EVEN] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ROTATION_CON] THEN
  X_GEN_TAC `s:(A->bool)->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ABBREV_TAC `t = {EDGE d | d IN DARTS G /\ ~(d = (a:A,b)) /\ ~(d = (b,a)) /\
                            EDGE (MERGE2 a b d) IN s}` THEN
  SUBGOAL_THEN `!d. d IN DARTS G ==> (EDGE d IN t <=>
      ~(d = (a:A,b)) /\ ~(d = (b,a)) /\ EDGE (MERGE2 a b d) IN s)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `!x y. EDGE (MERGE2 a b (x,y)) = EDGE (MERGE2 a b (y:A,x))`
    ASSUME_TAC THENL [REWRITE_TAC[MERGE2; EDGE_EQ]; ALL_TAC] THEN
    GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN
    MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN DISCH_TAC THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM; EXISTS_PAIR_THM] THEN
    EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `x:A` (X_CHOOSE_THEN `y:A` MP_TAC)) THEN
      REWRITE_TAC[EDGE_EQ; PAIR_EQ; IN_DARTS] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
      STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`u:A`; `v:A`] THEN
      ASM_REWRITE_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `EVEN_EDGES G (t:(A->bool)->bool)` ASSUME_TAC THENL
   [REWRITE_TAC[EVEN_EDGES] THEN CONJ_TAC THENL
     [EXPAND_TAC "t" THEN REWRITE_TAC[EDGES] THEN SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; IN_BDRY] THEN
    X_GEN_TAC `r:A#A->bool` THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
    SUBGOAL_THEN `r SUBSET DARTS G /\ FINITE r /\
      !d. d IN r ==> FACE (G:(A->bool)#(A->A->bool)#(A->A->A)) d IN r`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[REGION_FINITE; REGION_FACE]; ALL_TAC] THEN
    MP_TAC(ISPECL [`CON (G:(A->bool)#(A->A->bool)#(A->A->A)) a b`;
      `s:(A->bool)->bool`; `IMAGE (MERGE2 a b) (r DIFF {(a:A,b:A),(b,a)})`]
      EVEN_CLOSED) THEN
    ASM_SIMP_TAC[ROTATION_CON; CON_CLOSED] THEN
    SUBGOAL_THEN `{d | d IN IMAGE (MERGE2 a b) (r DIFF {(a:A,b),(b,a)}) /\
                       EDGE d IN s} =
                  IMAGE (MERGE2 a b) {d | d IN r /\ EDGE d IN t}`
    SUBST1_TAC THENL
     [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `CARD (IMAGE (MERGE2 a b) {d:A#A | d IN r /\ EDGE d IN t}) =
                  CARD {d | d IN r /\ EDGE d IN t}` SUBST1_TAC THENL
     [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_SIMP_TAC[FINITE_RESTRICT] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`d:A#A`; `e:A#A`] THEN
      STRIP_TAC THEN MATCH_MP_TAC MERGE2_INJ THEN
      EXISTS_TAC `G:(A->bool)#(A->A->bool)#(A->A->A)` THEN
      MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[] THEN
      ASM SET_TAC[];
      MESON_TAC[]]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:(A->bool)->bool` o
    check (fun th -> can (find_term is_exists) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p DELETE (b:A)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[CON_PARTS] THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:A) IN p <=> b IN p` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(a:A,b:A)`) THEN
    ASM_REWRITE_TAC[IN_DARTS] THEN ASM_SIMP_TAC[IN_CUT]; ALL_TAC] THEN
  SUBGOAL_THEN `!u:A. MERGE a b u IN p DELETE b <=> u IN p` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[MERGE; IN_DELETE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. ADJ (CON G a b) x y
    ==> (EDGE (x,y) IN s <=> EDGE (x,y) IN CUT (CON G a b) (p DELETE b))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[IN_CUT; ROTATION_CON] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CON_PARTS]) THEN
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (X_CHOOSE_THEN `u:A`
      (X_CHOOSE_THEN `v:A` (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN(SUBST1_TAC o SYM)))))) THEN
    DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(u:A,v:A)`) THEN
    ASM_REWRITE_TAC[IN_DARTS; MERGE2] THEN ASM_SIMP_TAC[IN_CUT] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[PAIR_EQ] THEN
    UNDISCH_TAC `~(MERGE a b u = MERGE a b (v:A))` THEN
    REWRITE_TAC[MERGE] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_ANTISYM THEN CONJ_TAC THEN REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `e:A->bool` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?x y:A. ADJ (CON G a b) x y /\ e = EDGE (x,y)`
   (fun th -> ASM_MESON_TAC[th]) THENL
   [UNDISCH_TAC `EVEN_EDGES (CON G (a:A) b) s` THEN
    REWRITE_TAC[EVEN_EDGES] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
    REWRITE_TAC[SUBSET; EDGES; IN_IMAGE; EXISTS_PAIR_THM; IN_DARTS] THEN
    ASM_MESON_TAC[];
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE RAND_CONV [CUT]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Contracting a set of edges X, if no other edge has its ends joined by X.  *)
(* ------------------------------------------------------------------------- *)

let SIZE_DEL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     ROTATION G /\ ADJ G a b ==> SIZE (DEL G a b) < SIZE G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SIZE; DEL_PARTS; LT_ADD_LCANCEL] THEN
  MATCH_MP_TAC CARD_PSUBSET THEN ASM_SIMP_TAC[ROTATION_FINITE_DARTS] THEN
  REWRITE_TAC[PSUBSET_ALT; SUBSET; FORALL_PAIR_THM; EXISTS_PAIR_THM;
              IN_DARTS; DEL_PARTS] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`] THEN ASM_REWRITE_TAC[]);;

let SIZE_CON = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b.
     ROTATION G /\ ADJ G a b ==> SIZE (CON G a b) < SIZE G`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SIZE; CON_PARTS] THEN
  MATCH_MP_TAC(ARITH_RULE
    `v < v' /\ d <= d' ==> 2 * v + d < 2 * v' + d'`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CARD_PSUBSET THEN ASM_SIMP_TAC[ROTATION_FINITE_VERT] THEN
    SUBGOAL_THEN `(b:A) IN VERT G` MP_TAC THENL
     [ASM_MESON_TAC[ROTATION_ADJ]; SET_TAC[]]; ALL_TAC] THEN
  TRANS_TAC LE_TRANS `CARD (IMAGE (MERGE2 (a:A) b) (DARTS G))` THEN
  ASM_SIMP_TAC[CARD_IMAGE_LE; ROTATION_FINITE_DARTS] THEN
  MATCH_MP_TAC CARD_SUBSET THEN
  ASM_SIMP_TAC[FINITE_IMAGE; ROTATION_FINITE_DARTS] THEN
  REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_DARTS; IN_IMAGE; EXISTS_PAIR_THM;
              CON_PARTS; MERGE2; PAIR_EQ] THEN MESON_TAC[]);;

let RTC_MONO_LE = prove
 (`!(R:A->A->bool) S. (!x y. R x y ==> S x y)
                      ==> !x y. RTC R x y ==> RTC S x y`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC RTC_INDUCT THEN
  ASM_MESON_TAC[RTC_RULES]);;

let RTC_MERGE = prove
 (`!(X:A->A->bool) Y a b.
     X a b /\ X b a /\
     (!x y. Y x y ==> ?u v. X u v /\ MERGE a b u = x /\ MERGE a b v = y)
     ==> !x y. RTC Y x y
           ==> !u v. MERGE a b u = x /\ MERGE a b v = y ==> RTC X u v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!u v:A. MERGE a b u = MERGE a b v ==> RTC X u v`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[MERGE] THEN
    MAP_EVERY ASM_CASES_TAC [`u:A = b`; `v:A = b`] THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[RTC_RULES]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y:A. RTC Y x y
    ==> x = y \/ ?u v. MERGE a b u = x /\ MERGE a b v = y /\ RTC X u v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RTC_INDUCT THEN REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[RTC_RULES]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN STRIP_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]; ASM_MESON_TAC[]; DISJ2_TAC] THEN
    MAP_EVERY EXISTS_TAC [`u:A`; `v':A`] THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC RTC_TRANS `v:A` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC RTC_TRANS `u':A` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:A`; `y:A`]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  TRANS_TAC RTC_TRANS `u':A` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  TRANS_TAC RTC_TRANS `v':A` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let CONTRACT_SET = prove
 (`!n (G:(A->bool)#(A->A->bool)#(A->A->A)) X.
     PLANE G /\ SIZE G = n /\ (!u v. X u v ==> ADJ G u v /\ X v u) /\
     (!u v. ADJ G u v /\ RTC X u v ==> X u v)
     ==> ?H (m:A->A). PLANE H /\ SIZE H <= SIZE G /\
           ((?u v. X u v) ==> SIZE H < SIZE G) /\
           (!v. v IN VERT G ==> m v IN VERT H) /\
           (!u v. X u v ==> m u = m v) /\
           (!u v. ADJ G u v /\ ~X u v ==> ADJ H (m u) (m v))`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  GEN_TAC THEN X_GEN_TAC `X:A->A->bool` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL [ASM_MESON_TAC[PLANE]; ALL_TAC] THEN
  ASM_CASES_TAC `?u v. (X:A->A->bool) u v` THENL
   [ALL_TAC;
    MAP_EVERY EXISTS_TAC
     [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `\x:A. x`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN ASM_MESON_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_TAC `b:A`)) THEN
  SUBGOAL_THEN `ADJ G (a:A) b /\ ADJ G b a /\ X b a /\ ~(a = b)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ASM_CASES_TAC `?w:A. ADJ G a w /\ ADJ G b w` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `w:A` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `~(w:A = a) /\ ~(w = b) /\ ADJ G w a /\ ADJ G w b`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    SUBGOAL_THEN `(X:A->A->bool) b w <=> X a w` ASSUME_TAC THENL
     [ASM_MESON_TAC[RTC_RULES]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC
      `SIZE (DEL (G:(A->bool)#(A->A->bool)#(A->A->A)) b w)`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[SIZE_DEL]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL
     [`DEL (G:(A->bool)#(A->A->bool)#(A->A->A)) b w`;
      `\u v:A. X u v /\ ~(u = b /\ v = w) /\ ~(u = w /\ v = b)`]) THEN
    ASM_SIMP_TAC[PLANE_DEL; DEL_PARTS] THEN ANTS_TAC THENL
     [CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT]
        (REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] RTC_MONO_LE))) THEN
      SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC
      `H:(A->bool)#(A->A->bool)#(A->A->A)` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `m:A->A` THEN STRIP_TAC THEN
    SUBGOAL_THEN `SIZE (DEL G b (w:A)) < SIZE G` ASSUME_TAC THENL
     [ASM_MESON_TAC[SIZE_DEL]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(m:A->A) a = m b` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ADJ H (m b) (m w) /\ ADJ H (m w) (m b) \/
                  (X:A->A->bool) a w /\ m b = (m:A->A) w` ASSUME_TAC THENL
     [ASM_CASES_TAC `(X:A->A->bool) a w` THENL
       [DISJ2_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISJ1_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
        CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[]]; ALL_TAC] THEN
    CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN
    (ASM_CASES_TAC `u:A = b /\ v:A = w` THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    (ASM_CASES_TAC `u:A = w /\ v:A = b` THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_EXISTS_THM]) THEN
  ABBREV_TAC `Y = \x y:A. ADJ (CON G a b) x y /\
    ?u v. X u v /\ MERGE a b u = x /\ MERGE a b v = y` THEN
  SUBGOAL_THEN `!x y. RTC Y x y
    ==> !u v:A. MERGE a b u = x /\ MERGE a b v = y ==> RTC X u v`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RTC_MERGE THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Y" THEN
    REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `SIZE (CON (G:(A->bool)#(A->A->bool)#(A->A->A)) a b)`) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SIZE_CON]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`CON (G:(A->bool)#(A->A->bool)#(A->A->A)) a b`; `Y:A->A->bool`]) THEN
  ASM_SIMP_TAC[PLANE_CON] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [EXPAND_TAC "Y" THEN REWRITE_TAC[] THEN
      ASM_MESON_TAC[ROTATION_CON; ROTATION_ADJ]; ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
    EXPAND_TAC "Y" THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [CON_PARTS]) THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(A->bool)#(A->A->bool)#(A->A->A)`
    (X_CHOOSE_THEN `m:A->A` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`H:(A->bool)#(A->A->bool)#(A->A->A)`;
    `\u:A. (m:A->A) (MERGE a b u)`] THEN
  SUBGOAL_THEN `SIZE (CON G a (b:A)) < SIZE G` ASSUME_TAC THENL
   [ASM_MESON_TAC[SIZE_CON]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `v:A` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[CON_PARTS; IN_DELETE; MERGE] THEN ASM_MESON_TAC[ROTATION_ADJ];
    ALL_TAC] THEN
  SUBGOAL_THEN `!u v:A. ADJ G u v /\ ~(MERGE a b u = MERGE a b v)
                 ==> ADJ (CON G a b) (MERGE a b u) (MERGE a b v)`
  ASSUME_TAC THENL [REWRITE_TAC[CON_PARTS] THEN MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THENL
   [DISCH_TAC THEN ASM_CASES_TAC `MERGE a b (u:A) = MERGE a b v` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "Y" THEN REWRITE_TAC[] THEN ASM_MESON_TAC[];
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `~RTC Y (MERGE a b u) (MERGE a b (v:A))` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[RTC_RULES];
      ASM_MESON_TAC[RTC_RULES]]]);;

(* ------------------------------------------------------------------------- *)
(* A shortest path, as a list of different vertices.                         *)
(* ------------------------------------------------------------------------- *)

let RTC_PATH = prove
 (`!(R:A->A->bool) x y. RTC R x y
     ==> ?n f. f 0 = x /\ f n = y /\ !i. i < n ==> R (f i) (f (i + 1))`,
  GEN_TAC THEN MATCH_MP_TAC RTC_INDUCT THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN DISCH_TAC THEN
    MAP_EVERY EXISTS_TAC [`1`; `\i. if i = 0 then x:A else y`] THEN
    ASM_SIMP_TAC[ARITH_RULE `i < 1 <=> i = 0`; ARITH_EQ; ADD_CLAUSES];
    X_GEN_TAC `x:A` THEN MAP_EVERY EXISTS_TAC [`0`; `\i:num. x:A`] THEN
    REWRITE_TAC[LT];
    MAP_EVERY X_GEN_TAC [`x:A`; `y:A`; `z:A`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:num->A` STRIP_ASSUME_TAC))
      (X_CHOOSE_THEN `m:num` (X_CHOOSE_THEN `g:num->A` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC
     [`n + m:num`; `\i. if i <= n then (f:num->A) i else g (i - n)`] THEN
    ASM_REWRITE_TAC[LE_0; ADD_SUB2] THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `m = 0` SUBST_ALL_TAC THENL
       [ASM_ARITH_TAC; ASM_MESON_TAC[ADD_CLAUSES]]; ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i < n:num` THENL
     [ASM_SIMP_TAC[LT_IMP_LE; ARITH_RULE `i < n ==> i + 1 <= n`]; ALL_TAC] THEN
    SUBGOAL_THEN `~(i + 1 <= n) /\ (i + 1) - n = (i - n) + 1 /\ i - n < m`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i:num = n` THENL
     [SUBGOAL_THEN `(f:num->A) n = g (n - n)` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[SUB_REFL]; ASM_MESON_TAC[LE_REFL]];
      SUBGOAL_THEN `~(i <= n:num)` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]]);;

let SIMPLE_PATH = prove
 (`!(R:A->A->bool) x y. RTC R x y
     ==> ?n f. f 0 = x /\ f n = y /\ (!i. i < n ==> R (f i) (f (i + 1))) /\
               !i j. i < j /\ j <= n ==> ~(f i = f j)`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o MATCH_MP RTC_PATH) THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `f:num->A` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n - (j - i)` o
    check (fun th -> can (find_term is_exists) (concl th))) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]] THEN
  EXISTS_TAC `\k. if k <= i then (f:num->A) k else f(k + (j - i))` THEN
  REWRITE_TAC[LE_0] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [COND_CASES_TAC THENL
     [SUBGOAL_THEN `n:num = j /\ n - (j - i) = i` STRIP_ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_MESON_TAC[]];
      SUBGOAL_THEN `n - (j - i) + j - i = n` SUBST1_TAC THENL
       [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]]; ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `k:num = i` THENL
   [SUBGOAL_THEN `~(k + 1 <= i) /\ k <= i /\ (k + 1) + j - i = j + 1 /\ j < n`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `k <= i:num` THENL
   [SUBGOAL_THEN `k + 1 <= i /\ k < n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    SUBGOAL_THEN `~(k + 1 <= i) /\ (k + 1) + j - i = (k + (j - i)) + 1 /\
                  k + (j - i) < n`
    STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_SIMP_TAC[]]]);;

let PAIRWISE_EL = prove
 (`!R (l:B list). PAIRWISE R l <=>
     !i j. i < j /\ j < LENGTH l ==> R (EL i l) (EL j l)`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[PAIRWISE; LENGTH; LT] THEN
  REWRITE_TAC[GSYM ALL_EL; GSYM LT] THEN EQ_TAC THENL
   [STRIP_TAC THEN REPEAT INDUCT_TAC THEN REWRITE_TAC[LT_REFL; LT] THEN
    REWRITE_TAC[EL; TL; HD; LT_SUC] THEN ASM_SIMP_TAC[LT_0] THEN
    REWRITE_TAC[GSYM LT] THEN ASM_MESON_TAC[LT_SUC; LT];
    DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `SUC j`]) THEN
      ASM_REWRITE_TAC[EL; HD; TL; LT_SUC; LT_0];
      MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`SUC i`; `SUC j`]) THEN
      ASM_REWRITE_TAC[EL; TL; LT_SUC]]]);;

(* ------------------------------------------------------------------------- *)
(* (2.5): contract X and 4-colour the result, which is smaller.              *)
(* ------------------------------------------------------------------------- *)

let PATH_CIRCUIT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) X u v.
     ROTATION G /\ (!u v. X u v ==> ADJ G u v /\ X v u) /\
     ADJ G u v /\ RTC X u v /\ ~X u v
     ==> ?c. CIRCUIT G c /\ EDGES_OFF X c = 1`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP SIMPLE_PATH) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` (X_CHOOSE_THEN `f:num->A`
    STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `list_of_seq (f:num->A) (n + 1)` THEN
  SUBGOAL_THEN `~(n = 0) /\ ~(n = 1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN DISCH_THEN SUBST_ALL_TAC THENL
     [ASM_MESON_TAC[ROTATION_ADJ];
      UNDISCH_TAC `!i. i < 1 ==> (X:A->A->bool) (f i) (f (i + 1))` THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN
      ASM_REWRITE_TAC[ADD_CLAUSES; ARITH]]; ALL_TAC] THEN
  SUBGOAL_THEN `(!i. i < n ==> SUCC (list_of_seq (f:num->A) (n + 1)) i =
                               f (i + 1)) /\
                SUCC (list_of_seq f (n + 1)) n = u`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUCC; LENGTH_LIST_OF_SEQ; MOD_REFL] THEN
    SIMP_TAC[MOD_LT; ARITH_RULE `i < n ==> i + 1 < n + 1`;
             EL_LIST_OF_SEQ; ARITH_RULE `0 < n + 1`] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CIRCUIT; EDGES_OFF; LENGTH_LIST_OF_SEQ;
              GSYM CONJ_ASSOC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    REWRITE_TAC[PAIRWISE_EL; LENGTH_LIST_OF_SEQ] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i < n + 1 /\ j <= n` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[EL_LIST_OF_SEQ]];
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_SIMP_TAC[EL_LIST_OF_SEQ] THEN
    ASM_CASES_TAC `i:num = n` THENL
     [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
    SUBGOAL_THEN `i < n:num` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[]];
    SUBGOAL_THEN `{i | i < n + 1 /\ ~X (EL i (list_of_seq (f:num->A) (n + 1)))
                       (SUCC (list_of_seq f (n + 1)) i)} = {n}`
     (fun th -> REWRITE_TAC[th; CARD_SING]) THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `i:num` THEN ASM_CASES_TAC `i:num = n` THENL
     [ASM_SIMP_TAC[EL_LIST_OF_SEQ; ARITH_RULE `n < n + 1`] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i < n:num` THENL
     [ASM_SIMP_TAC[EL_LIST_OF_SEQ; ARITH_RULE `i < n ==> i < n + 1`];
      ASM_ARITH_TAC]]);;

let RSST_2_5 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) X.
     MINIMAL_COUNTEREXAMPLE G /\ SPARSE G {} X /\ (?u v. X u v) /\
     ~(?c. CIRCUIT G c /\ EDGES_OFF X c = 1)
     ==> ?k. TRICOLOURING_MODULO G {} X k`,
  REPEAT GEN_TAC THEN REWRITE_TAC[MINIMAL_COUNTEREXAMPLE; SPARSE] THEN
  DISCH_THEN(MAP_EVERY ASSUME_TAC o CONJUNCTS) THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL [ASM_MESON_TAC[PLANE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`SIZE (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `X:A->A->bool`] CONTRACT_SET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[TAUT `p <=> ~p ==> F`] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `X:A->A->bool`;
      `u:A`; `v:A`] PATH_CIRCUIT) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H:(A->bool)#(A->A->bool)#(A->A->A)`
    (X_CHOOSE_THEN `m:A->A` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `COLOURABLE (H:(A->bool)#(A->A->bool)#(A->A->A))` MP_TAC THENL
   [ASM_SIMP_TAC[]; REWRITE_TAC[COLOURABLE; COLOURING]] THEN
  DISCH_THEN(X_CHOOSE_THEN `c:A->num` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC COLOUR_VERTICES THEN EXISTS_TAC `\v. (c:A->num) (m(v:A))` THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* A subgraph of a plane graph is plane: first with the same vertices.       *)
(* ------------------------------------------------------------------------- *)

let FIRST_DEF = new_definition
 `FIRST P (f:B->B) x = FPOW f (SUC(minimal k. P(FPOW f (SUC k) x))) x`;;

let FIRST_UNIQUE = prove
 (`!P (f:B->B) x k.
     P (FPOW f (SUC k) x) /\ (!j. j < k ==> ~P (FPOW f (SUC j) x))
     ==> FIRST P f x = FPOW f (SUC k) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FIRST_DEF] THEN
  SUBGOAL_THEN `(minimal k. P (FPOW (f:B->B) (SUC k) x)) = k`
   (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC MINIMAL_UNIQUE THEN ASM_REWRITE_TAC[]);;

let FIRST_WORKS = prove
 (`!P (f:B->B) x. (?k. P (FPOW f (SUC k) x))
     ==> ?k. FIRST P f x = FPOW f (SUC k) x /\ P (FPOW f (SUC k) x) /\
             !j. j < k ==> ~P (FPOW f (SUC j) x)`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC FIRST_UNIQUE THEN ASM_SIMP_TAC[]);;

(* one element less *)

let FIRST_SKIP = prove
 (`!P (f:B->B) x b.
     (?k. P (FPOW f (SUC k) x) /\ ~(FPOW f (SUC k) x = b))
     ==> FIRST (\y. P y /\ ~(y = b)) f x = SKIP b (FIRST P f) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SKIP] THEN
  MP_TAC(ISPECL [`P:B->bool`; `f:B->B`; `x:B`] FIRST_WORKS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  COND_CASES_TAC THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FIRST_UNIQUE THEN ASM_MESON_TAC[]] THEN
  SUBGOAL_THEN `!j. FPOW f (SUC j) b = FPOW (f:B->B) (SUC (SUC m + j)) x`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `FPOW (f:B->B) (SUC m) x = b` (SUBST1_TAC o SYM) THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM FPOW_ADD] THEN GEN_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!j. j <= m ==> ~(P (FPOW (f:B->B) (SUC j) x) /\
                                 ~(FPOW f (SUC j) x = b))` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[LE_LT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `m < k:num` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:B. P y /\ ~(y = b)`; `f:B->B`; `x:B`] FIRST_WORKS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num`
    (CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `m < n:num` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  SUBGOAL_THEN `?i. n = SUC m + i` (CHOOSE_THEN SUBST_ALL_TAC) THENL
   [ASM_REWRITE_TAC[GSYM LE_EXISTS; LE_SUC_LT]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
  MATCH_MP_TAC FIRST_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `FPOW (f:B->B) (SUC (SUC m + j)) x = b` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `SUC m + j`) THEN
    ASM_REWRITE_TAC[LT_ADD_LCANCEL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `SUC m + (i - SUC j)`) THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FPOW (f:B->B) (SUC (SUC m + (i - SUC j))) x =
                FPOW f (SUC (SUC m + i)) x`
   (fun th -> ASM_REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `SUC (SUC m + i) = SUC (i - SUC j) + SUC (SUC m + j)`
  SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FPOW_ADD] THEN ASM_REWRITE_TAC[]);;

let RESTR = new_definition
 `RESTR (G:(A->bool)#(A->A->bool)#(A->A->A)) R =
    (VERT G,(R:A->A->bool),(\u. FIRST (R u) (NEXT G u)))`;;

let RESTR_PARTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) R.
     VERT (RESTR G R) = VERT G /\ ADJ (RESTR G R) = R /\
     (!u. NEXT (RESTR G R) u = FIRST (R u) (NEXT G u))`,
  REWRITE_TAC[RESTR; VERT; ADJ; NEXT]);;

let FPOW_EQ = prove
 (`!(f:B->B) g s. (!x. x IN s ==> f x IN s /\ g x = f x)
     ==> !k x. x IN s ==> FPOW g k x = FPOW f k x /\ FPOW f k x IN s`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  ASM_SIMP_TAC[FPOW]);;

(* the regions only depend on the darts and NEXT on them; vertices without   *)
(* neighbours do not matter                                                  *)

let PLANE_CONG = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) H.
     PLANE G /\ VERT H SUBSET VERT G /\ (!u v. ADJ H u v <=> ADJ G u v) /\
     (!u v. ADJ G u v ==> u IN VERT H /\ NEXT H u v = NEXT G u v)
     ==> PLANE H`,
  REPEAT GEN_TAC THEN REWRITE_TAC[PLANE_EVEN] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (H:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ROTATION_CYCLE]) THEN
    ASM_REWRITE_TAC[ROTATION_CYCLE] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `u:A` THEN MATCH_MP_TAC CYCLE_EQ THEN
    EXISTS_TAC `NEXT G (u:A)` THEN ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `DARTS (H:(A->bool)#(A->A->bool)#(A->A->A)) = DARTS G`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EXTENSION; FORALL_PAIR_THM; IN_DARTS]; ALL_TAC] THEN
  SUBGOAL_THEN `!d:A#A. d IN DARTS G ==> REGION H d = REGION G d`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REGION] THEN
    MP_TAC(ISPECL [`FACE (G:(A->bool)#(A->A->bool)#(A->A->A))`;
      `FACE (H:(A->bool)#(A->A->bool)#(A->A->A))`;
      `DARTS (G:(A->bool)#(A->A->bool)#(A->A->A))`] FPOW_EQ) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[FACE_IN] THEN
      REWRITE_TAC[FORALL_PAIR_THM; IN_DARTS; FACE; PAIR_EQ] THEN
      ASM_MESON_TAC[ROTATION_ADJ];
      ASM_SIMP_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `REGIONS H = REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REGIONS; EXTENSION; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. EVEN_EDGES G s <=>
                    EVEN_EDGES (H:(A->bool)#(A->A->bool)#(A->A->A)) s`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[EVEN_EDGES; EDGES; BDRY]; ALL_TAC] THEN
  X_GEN_TAC `s:(A->bool)->bool` THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[GSYM th]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:(A->bool)->bool` o
    check (fun th -> can (find_term is_exists) (concl th))) THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `p:A->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `p INTER VERT (H:(A->bool)#(A->A->bool)#(A->A->A))` THEN
  REWRITE_TAC[INTER_SUBSET] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THEN
  SUBGOAL_THEN `!u v:A. ADJ G u v
    ==> (u IN p INTER VERT H <=> u IN p) /\ (v IN p INTER VERT H <=> v IN p)`
  MP_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ; IN_INTER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[CUT; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let CYCLE_REACH = prove
 (`!(f:B->B) s x y. CYCLE f s /\ x IN s /\ y IN s
                    ==> ?k. FPOW f (SUC k) x = y`,
  REWRITE_TAC[CYCLE] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. FPOW f k ((f:B->B) x) = y` MP_TAC THENL
   [ASM_MESON_TAC[]; REWRITE_TAC[FPOW_SUC]]);;

let PLANE_RESTR = prove
 (`!n (G:(A->bool)#(A->A->bool)#(A->A->A)) R.
     PLANE G /\ (!u v. R u v ==> ADJ G u v /\ R v u) /\
     CARD {d | d IN DARTS G /\ ~R (FST d) (SND d)} = n
     ==> PLANE (RESTR G R)`,
  MATCH_MP_TAC num_WF THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL [ASM_MESON_TAC[PLANE]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ROTATION_CYCLE]) THEN
  ASM_CASES_TAC `?a b:A. ADJ G a b /\ ~R a b` THENL
   [ALL_TAC;
    MATCH_MP_TAC PLANE_CONG THEN
    EXISTS_TAC `G:(A->bool)#(A->A->bool)#(A->A->A)` THEN
    ASM_REWRITE_TAC[RESTR_PARTS; SUBSET_REFL] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(R:A->A->bool) u`; `NEXT G (u:A):A->A`; `v:A`; `0`]
      FIRST_UNIQUE) THEN
    REWRITE_TAC[LT; FPOW] THEN DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `ADJ G u (NEXT G u (v:A))` MP_TAC THENL
     [ASM_MESON_TAC[ROTATION]; ASM_MESON_TAC[]]] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `a:A` (X_CHOOSE_THEN `b:A`
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `~(a:A = b) /\ ADJ G b a /\ ~R b a` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Q = \u v:A. R u v \/ u = a /\ v = b \/ u = b /\ v = a` THEN
  SUBGOAL_THEN `!u v:A. Q u v <=> R u v \/ u = a /\ v = b \/ u = b /\ v = a`
  ASSUME_TAC THENL [EXPAND_TAC "Q" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `PLANE (RESTR G (Q:A->A->bool))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[RIGHT_IMP_FORALL_THM;
      IMP_IMP]) THEN
    EXISTS_TAC `CARD {d:A#A | d IN DARTS G /\ ~Q (FST d) (SND d)}` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "n" THEN MATCH_MP_TAC CARD_PSUBSET THEN CONJ_TAC THENL
       [REWRITE_TAC[PSUBSET_ALT; SUBSET; IN_ELIM_THM] THEN
        CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
        EXISTS_TAC `(a:A,b:A)` THEN ASM_REWRITE_TAC[IN_DARTS];
        MATCH_MP_TAC FINITE_RESTRICT THEN
        ASM_SIMP_TAC[ROTATION_FINITE_DARTS]];
      ASM_MESON_TAC[]]; ALL_TAC] THEN
  MATCH_MP_TAC PLANE_CONG THEN
  EXISTS_TAC `DEL (RESTR G (Q:A->A->bool)) a b` THEN
  ASM_SIMP_TAC[PLANE_DEL; RESTR_PARTS] THEN
  REWRITE_TAC[DEL_PARTS; RESTR_PARTS; SUBSET_REFL] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(R:A->A->bool) u v` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?k. FPOW (NEXT G u) (SUC k) (v:A) = v` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC CYCLE_REACH THEN EXISTS_TAC `{v:A | ADJ G u v}` THEN
    ASM_SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  ASM_CASES_TAC `u:A = a` THENL
   [SUBGOAL_THEN `(R:A->A->bool) u = \y. Q u y /\ ~(y = b)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `u:A = a`] THEN MATCH_MP_TAC FIRST_SKIP THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `u:A = b` THENL
   [SUBGOAL_THEN `(R:A->A->bool) u = \y. Q u y /\ ~(y = a)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `u:A = b`; ASSUME `~(a:A = b)`] THEN
    REWRITE_TAC[MATCH_MP (MESON[] `~(a:A = b) ==> ~(b = a)`)
                         (ASSUME `~(a:A = b)`)] THEN
    MATCH_MP_TAC FIRST_SKIP THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(R:A->A->bool) u = Q u` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]);;

let SUB_PARTS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W.
     VERT (SUB G W) = VERT G INTER W /\
     (!u v. ADJ (SUB G W) u v <=> ADJ G u v /\ u IN W /\ v IN W) /\
     (!u v. NEXT (SUB G W) u v = FIRST (\y. y IN W) (NEXT G u) v)`,
  REWRITE_TAC[SUB; VERT; ADJ; NEXT; FIRST_DEF]);;

let PLANE_SUB = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) W. PLANE G ==> PLANE (SUB G W)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PLANE_CONG THEN
  EXISTS_TAC `RESTR (G:(A->bool)#(A->A->bool)#(A->A->A))
                    (\u v. ADJ G u v /\ u IN W /\ v IN W)` THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))`
  ASSUME_TAC THENL [ASM_MESON_TAC[PLANE]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ROTATION_CYCLE]) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] PLANE_RESTR) THEN
    REWRITE_TAC[GSYM EXISTS_REFL] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[RESTR_PARTS; SUB_PARTS; INTER_SUBSET] THEN
  MAP_EVERY X_GEN_TAC [`u:A`; `v:A`] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[IN_INTER]; ALL_TAC] THEN
  ASM_REWRITE_TAC[FIRST_DEF] THEN
  SUBGOAL_THEN `!k. ADJ G u (FPOW (NEXT G u) k (v:A))`
   (fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`NEXT G (u:A)`; `{v:A | ADJ G u v}`] FPOW_IN) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ASM_MESON_TAC[ROTATION]);;

type_invention_error := false;;
