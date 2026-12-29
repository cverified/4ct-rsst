(* ========================================================================= *)
(* RSST (3.5): a circuit with all but at most one of its edges in the        *)
(* projection of the contract gives a short circuit.                         *)
(* ========================================================================= *)

needs "rsst_wrap.ml";;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The sides of a circuit.                                                   *)
(* ------------------------------------------------------------------------- *)

let SIDE_RULES = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c.
     (!d. SIDE G c d d) /\
     (!d e. SIDE G c d e ==> SIDE G c d (FACE G e)) /\
     (!d u v. SIDE G c d (u,v) /\ ~ON_CIRCUIT c (u,v)
              ==> SIDE G c d (v,u)) /\
     (!d e f. SIDE G c d e /\ SIDE G c e f ==> SIDE G c d f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SIDE; RTC_REFL] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RTC_TRANS THEN
    EXISTS_TAC `e:A#A` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RTC_INC THEN REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC RTC_TRANS THEN
    EXISTS_TAC `(u:A,v:A)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC RTC_INC THEN ASM_REWRITE_TAC[];
    MESON_TAC[RTC_TRANS]]);;

let SIDE_TRI = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d u v w.
     TRI G u v w /\ SIDE G c d (u,v)
     ==> SIDE G c d (v,w) /\ SIDE G c d (w,u)`,
  REWRITE_TAC[TRI] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(v:A,w:A) = FACE G (u,v) /\ (w,u) = FACE G (v,w)`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[FACE]; ALL_TAC] THEN
  ASM_MESON_TAC[SIDE_RULES]);;

(* the third vertex of a triangle at that side is on c or inside *)

let SIDE_THIRD = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c d u v.
     TRIANGULAR G /\ ADJ G u v /\ SIDE G c d (u,v)
     ==> TRI G u v (NEXT G v u) /\
         (MEM (NEXT G v u) c \/ NEXT G v u IN INSIDE G c d)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MATCH_MP_TAC TRIANGULAR_TRI THEN ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  ASM_CASES_TAC `MEM (NEXT G v (u:A)) c` THEN
  ASM_REWRITE_TAC[INSIDE; IN_ELIM_THM] THEN EXISTS_TAC `u:A` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[TRI]; ASM_MESON_TAC[SIDE_TRI]]);;

(* around a vertex b of the circuit, with neighbours a and e on it *)

let SIDE_TURN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) c a b e.
     ROTATION G /\ ADJ G b a /\ ADJ G b e /\ ~(a = e) /\
     (!x. ON_CIRCUIT c (b,x) ==> x = a \/ x = e)
     ==> SIDE G c (a,b) (b,e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?m. FPOW (NEXT G b) (SUC m) a = (e:A)` MP_TAC THENL
   [REWRITE_TAC[FPOW_SUC] THEN ASM_MESON_TAC[ROTATION; ROTATION_ADJ];
    GEN_REWRITE_TAC LAND_CONV [num_WOP]] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!j. j <= m
      ==> SIDE G c (a,b) (b,FPOW (NEXT G b) (SUC j) (a:A))`
   (fun th -> ASM_MESON_TAC[th; LE_REFL]) THEN
  INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[FPOW] THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `c:A list`]
      SIDE_RULES) THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(a:A,b:A)`; `(a:A,b:A)`] o check
      (mentions `FACE (G:(A->bool)#(A->A->bool)#(A->A->A))`)) THEN
    ASM_REWRITE_TAC[FACE]; ALL_TAC] THEN
  DISCH_TAC THEN
  ABBREV_TAC `x = FPOW (NEXT G b) (SUC j) (a:A)` THEN
  SUBGOAL_THEN `SIDE G c (a,b) (b,x:A)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = e)` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(x:A = a)` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `FPOW (NEXT G b) (SUC(m - SUC j)) a = (e:A)` MP_TAC THENL
     [SUBGOAL_THEN `SUC m = SUC(m - SUC j) + SUC j` ASSUME_TAC THENL
       [ASM_ARITH_TAC; ASM_MESON_TAC[FPOW_ADD]];
      MATCH_MP_TAC(TAUT `~p ==> p ==> F`) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `SIDE G c (a,b) (x:A,b)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SIDE_RULES]; ALL_TAC] THEN
  SUBGOAL_THEN `(b,FPOW (NEXT G b) (SUC(SUC j)) a) = FACE G (x:A,b)`
  SUBST1_TAC THENL
   [ONCE_REWRITE_TAC[FPOW] THEN ASM_REWRITE_TAC[FACE];
    ASM_MESON_TAC[SIDE_RULES]]);;

(* ------------------------------------------------------------------------- *)
(* Circuits with 3, 4 and 5 edges, if there is no short circuit.             *)
(* ------------------------------------------------------------------------- *)

let exists_cases_conv tm =
  (GEN_REWRITE_CONV I [MESON[]
    `(?i. i < n /\ P i) <=> ~(!i. i < n ==> ~P i)`] THENC
   RAND_CONV EXPAND_CASES_CONV THENC
   REWRITE_CONV[DE_MORGAN_THM]) tm;;

let el_conv =
  let el0,els = CONJ_PAIR(prove
   (`EL 0 (CONS (h:A) t) = h /\ EL (SUC n) (CONS h t) = EL n t`,
    REWRITE_TAC[EL; HD; TL])) in
  let rec conv tm =
    (REWR_CONV el0 ORELSEC
     (LAND_CONV num_CONV THENC REWR_CONV els THENC conv)) tm in
  conv;;

let TRI_DISTINCT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) u v w.
     ROTATION G /\ TRI G u v w ==> ~(w = u) /\ ~(w = v)`,
  REWRITE_TAC[TRI] THEN MESON_TAC[ROTATION_ADJ]);;

let SHORT_3 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c.
     TRIANGULAR G /\ ~SHORT_CIRCUIT G [a;b;c] /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c a
     ==> TRI G a b c \/ TRI G c b a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = b) /\ ~(b = c) /\ ~(c = a) /\ ADJ G b a`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  UNDISCH_TAC `~SHORT_CIRCUIT G [a:A;b;c]` THEN
  SUBGOAL_THEN `CIRCUIT G [a:A;b;c]` ASSUME_TAC THENL
   [REWRITE_TAC[CIRCUIT; LENGTH; PAIRWISE; ALL; SUCC] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SHORT_CIRCUIT] THEN
  CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN
  REWRITE_TAC[LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:A#A` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `[a:A;b;c]`;
      `(a:A,b:A)`; `a:A`; `b:A`] SIDE_THIRD);
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `[a:A;b;c]`;
      `(b:A,a:A)`; `b:A`; `a:A`] SIDE_THIRD)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_CLAUSES]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[SIDE_RULES]; ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o check (mentions `INSIDE:
    (A->bool)#(A->A->bool)#(A->A->A)->A list->A#A->A->bool`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NOT_IN_EMPTY; MEM] THEN
  ASM_MESON_TAC[TRI_DISTINCT; TRI_CYCLE]);;

let NO_SHORT_3 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c.
     TRIANGULAR G /\ ~(?c. SHORT_CIRCUIT G c) /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c a
     ==> TRI G a b c \/ TRI G c b a`,
  MESON_TAC[SHORT_3]);;

let SHORT_4 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c d.
     TRIANGULAR G /\ ~SHORT_CIRCUIT G [a;b;c;d] /\ ~(a = c) /\ ~(b = d) /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d a
     ==> ADJ G a c \/ ADJ G b d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = b) /\ ~(b = c) /\ ~(c = d) /\ ~(d = a) /\ ADJ G b a`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  UNDISCH_TAC `~SHORT_CIRCUIT G [a:A;b;c;d]` THEN
  SUBGOAL_THEN `CIRCUIT G [a:A;b;c;d]` ASSUME_TAC THENL
   [REWRITE_TAC[CIRCUIT; LENGTH; PAIRWISE; ALL; SUCC] THEN
    CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC EXPAND_CASES_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SHORT_CIRCUIT] THEN
  CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN
  REWRITE_TAC[LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A#A` STRIP_ASSUME_TAC) THENL
   [MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `[a:A;b;c;d]`;
      `(a:A,b:A)`; `a:A`; `b:A`] SIDE_THIRD);
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `[a:A;b;c;d]`;
      `(b:A,a:A)`; `b:A`; `a:A`] SIDE_THIRD)] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NOT_CLAUSES]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[SIDE_RULES]; ALL_TAC]) THEN
  FIRST_X_ASSUM(MP_TAC o check (mentions `INSIDE:
    (A->bool)#(A->A->bool)#(A->A->A)->A list->A#A->A->bool`)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NOT_IN_EMPTY; MEM] THEN
  SPEC_TAC(`NEXT G b (a:A)`,`t:A`) THEN GEN_TAC THEN
  SPEC_TAC(`NEXT G a (b:A)`,`t':A`) THEN GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC
    (REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[TRI] THEN STRIP_TAC THEN ASM_MESON_TAC[ROTATION_ADJ]);;

let NO_SHORT_4 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c d.
     TRIANGULAR G /\ ~(?c. SHORT_CIRCUIT G c) /\ ~(a = c) /\ ~(b = d) /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d a
     ==> ADJ G a c \/ ADJ G b d`,
  MESON_TAC[SHORT_4]);;

(* five edges, no chords: a wheel *)

let NO_SHORT_5 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c d e.
     TRIANGULAR G /\ ~(?c. SHORT_CIRCUIT G c) /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d e /\ ADJ G e a /\
     ~ADJ G a c /\ ~ADJ G b d /\ ~ADJ G c e /\ ~ADJ G d a /\ ~ADJ G e b /\
     ~(a = c) /\ ~(b = d) /\ ~(c = e) /\ ~(d = a) /\ ~(e = b)
     ==> ?t. ~(MEM t [a;b;c;d;e]) /\
             (TRI G a b t /\ TRI G b c t /\ TRI G c d t /\ TRI G d e t /\
              TRI G e a t \/
              TRI G b a t /\ TRI G c b t /\ TRI G d c t /\ TRI G e d t /\
              TRI G a e t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a:A = b) /\ ~(b = c) /\ ~(c = d) /\ ~(d = e) /\ ~(e = a) /\
    ADJ G b a /\ ADJ G c b /\ ADJ G d c /\ ADJ G e d /\ ADJ G a e`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  ABBREV_TAC `l = [a:A;b;c;d;e]` THEN
  SUBGOAL_THEN `CIRCUIT G (l:A list) /\ LENGTH l = 5 /\ EL 0 l = a /\
                EL 1 l = b /\ (!x. MEM x l <=> x = a \/ x = b \/ x = c \/
                                             x = d \/ x = e) /\
    (!x. ON_CIRCUIT l (a,x) ==> x = e \/ x = b) /\
    (!x. ON_CIRCUIT l (b,x) ==> x = a \/ x = c) /\
    (!x. ON_CIRCUIT l (c,x) ==> x = b \/ x = d) /\
    (!x. ON_CIRCUIT l (d,x) ==> x = c \/ x = e) /\
    (!x. ON_CIRCUIT l (e,x) ==> x = d \/ x = a)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "l" THEN
    REWRITE_TAC[CIRCUIT; ON_CIRCUIT; LENGTH; PAIRWISE; ALL; SUCC; MEM] THEN
    CONV_TAC NUM_REDUCE_CONV THEN
    CONV_TAC(ONCE_DEPTH_CONV(EXPAND_CASES_CONV ORELSEC
      exists_cases_conv)) THEN
    CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
    CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN
    ASM_REWRITE_TAC[PAIR_EQ] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:A list` o
    REWRITE_RULE[NOT_EXISTS_THM] o check (is_neg o concl) o
    check (mentions `SHORT_CIRCUIT (G:(A->bool)#(A->A->bool)#(A->A->A))`)) THEN
  ASM_REWRITE_TAC[SHORT_CIRCUIT; LE_REFL; NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:A#A` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  SUBGOAL_THEN `FINITE (INSIDE G l (s:A#A))` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `VERT (G:(A->bool)#(A->A->bool)#(A->A->A))` THEN
    ASM_SIMP_TAC[ROTATION_FINITE_VERT] THEN
    REWRITE_TAC[SUBSET; INSIDE; IN_ELIM_THM] THEN
    ASM_MESON_TAC[ROTATION_ADJ]; DISCH_TAC] THEN
  SUBGOAL_THEN `!x y:A. x IN INSIDE G l s /\ y IN INSIDE G l s ==> x = y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
    DISCH_TAC THEN
    SUBGOAL_THEN `CARD {x:A,y} <= CARD (INSIDE G l s:A->bool)` MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
                   NOT_IN_EMPTY]] THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM SET_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (is_neg o concl) o
    check (mentions `CARD:(A->bool)->num`)) THEN
  SUBGOAL_THEN `!x y:A. ADJ G x y /\ SIDE G l s (x,y) /\
      (!z. MEM z l ==> ~(ADJ G y z /\ ADJ G z x))
      ==> NEXT G y x IN INSIDE G l s /\ TRI G x y (NEXT G y x)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
      `s:A#A`; `x:A`; `y:A`] SIDE_THIRD) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[TRI] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. x IN INSIDE G l s ==> ~MEM x l` ASSUME_TAC THENL
   [REWRITE_TAC[INSIDE; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~ADJ G c a /\ ~ADJ G d b /\ ~ADJ G e (c:A) /\ ~ADJ G a d /\
                ~ADJ G b e /\ (!x:A. ~ADJ G x x)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `SIDE G l s (s:A#A)` MP_TAC THENL
   [REWRITE_TAC[SIDE_RULES]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_disj o concl)) THEN
  DISCH_THEN(DISJ_CASES_THEN (fun th ->
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th])) THEN DISCH_TAC THENL
   [SUBGOAL_THEN
     `SIDE G l s (a:A,b:A) /\
      SIDE G l s (b:A,c:A) /\
      SIDE G l s (c:A,d:A) /\
      SIDE G l s (d:A,e:A) /\
      SIDE G l s (e:A,a:A)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
        `a:A`; `b:A`; `c:A`] SIDE_TURN) THEN
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
        `b:A`; `c:A`; `d:A`] SIDE_TURN) THEN
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
        `c:A`; `d:A`; `e:A`] SIDE_TURN) THEN
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
        `d:A`; `e:A`; `a:A`] SIDE_TURN) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SIDE_RULES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(NEXT G b a IN INSIDE G l s /\
       TRI G a b (NEXT G b (a:A))) /\
      (NEXT G c b IN INSIDE G l s /\
       TRI G b c (NEXT G c (b:A))) /\
      (NEXT G d c IN INSIDE G l s /\
       TRI G c d (NEXT G d (c:A))) /\
      (NEXT G e d IN INSIDE G l s /\
       TRI G d e (NEXT G e (d:A))) /\
      (NEXT G a e IN INSIDE G l s /\
       TRI G e a (NEXT G a (e:A)))`
    STRIP_ASSUME_TAC THENL
     [REPLICATE_TAC 4 (CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[]; ALL_TAC]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `NEXT G b (a:A)` THEN
    (CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    DISJ1_TAC THEN ASM_MESON_TAC[];
    SUBGOAL_THEN
     `SIDE G l s (b:A,a:A) /\
      SIDE G l s (a:A,e:A) /\
      SIDE G l s (e:A,d:A) /\
      SIDE G l s (d:A,c:A) /\
      SIDE G l s (c:A,b:A)`
    STRIP_ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
        `b:A`; `a:A`; `e:A`] SIDE_TURN) THEN
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
        `a:A`; `e:A`; `d:A`] SIDE_TURN) THEN
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
        `e:A`; `d:A`; `c:A`] SIDE_TURN) THEN
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `l:A list`;
        `d:A`; `c:A`; `b:A`] SIDE_TURN) THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SIDE_RULES]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(NEXT G a b IN INSIDE G l s /\
       TRI G b a (NEXT G a (b:A))) /\
      (NEXT G e a IN INSIDE G l s /\
       TRI G a e (NEXT G e (a:A))) /\
      (NEXT G d e IN INSIDE G l s /\
       TRI G e d (NEXT G d (e:A))) /\
      (NEXT G c d IN INSIDE G l s /\
       TRI G d c (NEXT G c (d:A))) /\
      (NEXT G b c IN INSIDE G l s /\
       TRI G c b (NEXT G b (c:A)))`
    STRIP_ASSUME_TAC THENL
     [REPLICATE_TAC 4 (CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        ASM_MESON_TAC[]; ALL_TAC]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `NEXT G a (b:A)` THEN
    (CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC]) THEN
    DISJ2_TAC THEN ASM_MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The edges of the contract in G.                                           *)
(* ------------------------------------------------------------------------- *)

let IMAGE_EDGES = new_definition
 `IMAGE_EDGES (g:num->A) X x y <=> ?u v. X u v /\ x = g u /\ y = g v`;;

let EDGE_INJ = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u v u' v'.
     MEM C GOOD /\ PROJECTION C G f g /\ ADJ (FREE C) u v /\
     ADJ (FREE C) u' v' /\ (u IN INNER C \/ v IN INNER C) /\
     g u = g u' /\ g v = g v'
     ==> u = u' /\ v = v'`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `ADJ (FREE C) v u /\ ADJ (FREE C) v' u'`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[FREE_SYM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP PROJ_INJ2) THEN DISCH_TAC THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ONCE_REWRITE_TAC[CONJ_SYM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let CONTRACT_EDGE = prove
 (`!C X u v. MEM C GOOD /\ SPARSE (FREE C) (OUTER C) X /\ X u v
             ==> X v u /\ ADJ (FREE C) u v /\
                 (u IN INNER C \/ v IN INNER C)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SPARSE] THEN STRIP_TAC THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[TAUT `p \/ q <=> ~(~p /\ ~q)`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u:num`; `v:num`]
    RING_PAIR) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[RING_OUTER]]);;

let FREE_TRIANGLE_ADJ = prove
 (`!C u v w. MEM C GOOD /\ TRIANGLE (FREE C) (OUTER C) u v w
             ==> ADJ (FREE C) u v /\ ADJ (FREE C) v w /\ ADJ (FREE C) w u`,
  REWRITE_TAC[TRIANGLE; TRI] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `C:num#(num#num)list#(num list)list` FREE_SYM) THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let ADJ_VERT = prove
 (`!C u v. MEM C GOOD /\ ADJ (FREE C) u v
           ==> u IN VERT (FREE C) /\ v IN VERT (FREE C)`,
  MESON_TAC[FREE_SYM]);;

let LIFT_REGION = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g x y z.
     PROJECTION C G f g /\ TRIANGLE G {} x y z /\
     (x IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C) \/
      z IN IMAGE f (INNER C))
     ==> ?u v w. TRIANGLE (FREE C) (OUTER C) u v w /\
                 x = g u /\ y = g v /\ z = g w`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o last o CONJUNCTS o
    GEN_REWRITE_RULE I [PROJECTION]) ASSUME_TAC) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let LIFT_TRIANGLE = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g u w v.
     MEM C GOOD /\ PROJECTION C G f g /\ ADJ (FREE C) u w /\
     (u IN INNER C \/ w IN INNER C) /\ v IN INNER C /\
     TRIANGLE G {} (g u) (g w) (g v)
     ==> TRIANGLE (FREE C) (OUTER C) u w v`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
    `(g:num->A) u`; `(g:num->A) w`; `(g:num->A) v`] LIFT_REGION) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT DISJ2_TAC THEN REWRITE_TAC[IN_IMAGE] THEN
    EXISTS_TAC `v:num` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP PROJ_SAME) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`u':num`; `w':num`; `v':num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `u':num`; `w':num`;
    `v':num`] FREE_TRIANGLE_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `u:num = u' /\ w:num = w'` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC EDGE_INJ THEN
    MAP_EVERY EXISTS_TAC [`C:num#(num#num)list#(num list)list`;
      `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `v':num = v` ASSUME_TAC THENL
   [FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP PROJ_INJ) THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ADJ_VERT]; ASM_MESON_TAC[]]);;

let IMAGE_CORNER = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X a b d.
     MEM C GOOD /\ PROJECTION C G f g /\ SPARSE (FREE C) (OUTER C) X /\
     TRIANGLE G {} a b d /\ IMAGE_EDGES g X a b /\ IMAGE_EDGES g X b d
     ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMAGE_EDGES] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `X:num->num->bool`; `u:num`; `v:num`] CONTRACT_EDGE) THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `X:num->num->bool`; `u':num`; `v':num`] CONTRACT_EDGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
    `a:A`; `b:A`; `d:A`] LIFT_REGION) THEN
  ANTS_TAC THENL
   [REPLICATE_TAC 2 (CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    REWRITE_TAC[IN_IMAGE] THEN ASM_MESON_TAC[PROJ_SAME];
    REWRITE_TAC[LEFT_IMP_EXISTS_THM]] THEN
  MAP_EVERY X_GEN_TAC [`p:num`; `q:num`; `r:num`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`C:num#(num#num)list#(num list)list`; `p:num`; `q:num`;
    `r:num`] FREE_TRIANGLE_ADJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(u:num = p /\ v:num = q) /\ (u':num = q /\ v':num = r)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC EDGE_INJ THEN
    MAP_EVERY EXISTS_TAC [`C:num#(num#num)list#(num list)list`;
      `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [SPARSE]) THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  UNDISCH_TAC `TRIANGLE (FREE C) (OUTER C) p q r` THEN
  REWRITE_TAC[TRIANGLE] THEN ASM_MESON_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The number of edges.                                                      *)
(* ------------------------------------------------------------------------- *)

let SUCC_INDEX = prove
 (`!c:A list. 3 <= LENGTH c
     ==> !i. i < LENGTH c
             ==> SUCC c i = EL (if i + 1 = LENGTH c then 0 else i + 1) c /\
                 (if i + 1 = LENGTH c then 0 else i + 1) < LENGTH c`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[SUCC] THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[MOD_REFL] THEN ASM_ARITH_TAC;
    SUBGOAL_THEN `i + 1 < LENGTH (c:A list)` ASSUME_TAC THENL
     [ASM_ARITH_TAC; ASM_SIMP_TAC[MOD_LT]]]);;

let EDGES_DISTINCT = prove
 (`!(c:A list) i j.
     3 <= LENGTH c /\ PAIRWISE (\x y. ~(x = y)) c /\
     i < LENGTH c /\ j < LENGTH c /\
     (EL i c = EL j c /\ SUCC c i = SUCC c j \/
      EL i c = SUCC c j /\ SUCC c i = EL j c)
     ==> i = j`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!i j. i < LENGTH c /\ j < LENGTH c /\
                      EL i c = (EL j c:A) ==> i = j` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [PAIRWISE_EL]) THEN
    REWRITE_TAC[] THEN
    ASM_CASES_TAC `i':num = j'` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (ARITH_RULE
      `~(i = j:num) ==> i < j \/ j < i`)) THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SUCC_INDEX) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `i:num` th) THEN
                       MP_TAC(SPEC `j:num` th)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i = (if j + 1 = LENGTH (c:A list) then 0 else j + 1) /\
                (if i + 1 = LENGTH c then 0 else i + 1) = j` MP_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    UNDISCH_TAC `3 <= LENGTH (c:A list)` THEN ARITH_TAC]);;

let EDGE_COUNT = prove
 (`!(c:A list) g X.
     3 <= LENGTH c /\ PAIRWISE (\x y. ~(x = y)) c /\ LENGTH X <= 4 /\
     EDGES_OFF (IMAGE_EDGES g (EDGE_SET X)) c <= 1
     ==> (!i j. i < LENGTH c /\ j < LENGTH c /\ ~(i = j)
                ==> IMAGE_EDGES g (EDGE_SET X) (EL i c) (SUCC c i) \/
                    IMAGE_EDGES g (EDGE_SET X) (EL j c) (SUCC c j)) /\
         LENGTH c <= 5 /\
         (LENGTH c = 5
          ==> LENGTH X = 4 /\
              !u v. EDGE_SET X u v
                    ==> ?i. i < LENGTH c /\
                            (g u = EL i c /\ g v = SUCC c i \/
                             g v = EL i c /\ g u = SUCC c i))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EDGES_OFF] THEN STRIP_TAC THEN
  ABBREV_TAC `E = IMAGE_EDGES (g:num->A) (EDGE_SET X)` THEN
  ABBREV_TAC `B = {i | i < LENGTH c /\ ~E (EL i c) (SUCC (c:A list) i)}` THEN
  ABBREV_TAC `S = {i | i < LENGTH c /\ E (EL i c) (SUCC (c:A list) i)}` THEN
  SUBGOAL_THEN `FINITE (B:num->bool) /\ FINITE (S:num->bool) /\
                CARD S + CARD B = LENGTH (c:A list)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `p /\ q /\ (p /\ q ==> r) ==> p /\ q /\ r`) THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i | i < LENGTH (c:A list)}`
      THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN EXPAND_TAC "B" THEN SET_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{i | i < LENGTH (c:A list)}`
      THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN EXPAND_TAC "S" THEN SET_TAC[];
      STRIP_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM CARD_NUMSEG_LT] THEN
      MATCH_MP_TAC CARD_UNION_EQ THEN REWRITE_TAC[FINITE_NUMSEG_LT] THEN
      MAP_EVERY EXPAND_TAC ["B"; "S"] THEN SET_TAC[]]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `~(~p /\ ~q) ==> p \/ q`) THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `CARD {i:num,j} <= CARD (B:num->bool)` MP_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "B" THEN
      REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; IN_ELIM_THM] THEN
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_SING;
                   NOT_IN_EMPTY] THEN
      UNDISCH_TAC `CARD (B:num->bool) <= 1` THEN ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ?p. i IN S ==> MEM p X /\
     ((g:num->A) (FST p) = EL i c /\ g (SND p) = SUCC c i \/
      g (SND p) = EL i c /\ g (FST p) = SUCC c i)` MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN
    MAP_EVERY EXPAND_TAC ["S"; "E"] THEN
    REWRITE_TAC[IN_ELIM_THM; IMAGE_EDGES; EDGE_SET; EXISTS_PAIR_THM] THEN
    MESON_TAC[]; REWRITE_TAC[SKOLEM_THM]] THEN
  DISCH_THEN(X_CHOOSE_TAC `p:num->num#num`) THEN
  SUBGOAL_THEN `CARD (IMAGE (p:num->num#num) S) = CARD S` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    MATCH_MP_TAC EDGES_DISTINCT THEN EXISTS_TAC `c:A list` THEN
    SUBGOAL_THEN `i < LENGTH (c:A list) /\ j < LENGTH c` ASSUME_TAC THENL
     [UNDISCH_TAC `(i:num) IN S` THEN UNDISCH_TAC `(j:num) IN S` THEN
      EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM]; ASM_REWRITE_TAC[]] THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `i:num` th) THEN
                            MP_TAC(SPEC `j:num` th)) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (p:num->num#num) S SUBSET set_of_list X`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_SET_OF_LIST] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD (S:num->bool) <= CARD (set_of_list (X:(num#num)list)) /\
                CARD (set_of_list X) <= LENGTH X` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[CARD_SET_OF_LIST_LE] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
      check (mentions `IMAGE (p:num->num#num)`)) THEN
    MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[FINITE_SET_OF_LIST]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `LENGTH (X:(num#num)list) = 4 /\
                CARD (S:num->bool) = CARD (set_of_list X)`
  STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `IMAGE (p:num->num#num) S = set_of_list X` ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_SUBSET_EQ THEN ASM_REWRITE_TAC[FINITE_SET_OF_LIST];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q. MEM q X ==> ?i. i < 5 /\
     ((g:num->A) (FST q) = EL i c /\ g (SND q) = SUCC c i \/
      g (SND q) = EL i c /\ g (FST q) = SUCC c i)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM IN_SET_OF_LIST] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[FORALL_IN_IMAGE] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN EXISTS_TAC `i:num` THEN
    ASM_SIMP_TAC[] THEN UNDISCH_TAC `(i:num) IN S` THEN
    EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[EDGE_SET] THEN REPEAT STRIP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `(u:num,v:num)`);
      FIRST_X_ASSUM(MP_TAC o SPEC `(v:num,u:num)`)] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* (3.5)                                                                     *)
(* ------------------------------------------------------------------------- *)

let TRIANGLE_SYM = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c.
     TRIANGLE G {} a b c
     ==> TRIANGLE G {} b c a /\ TRIANGLE G {} c b a`,
  REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY; TRI] THEN MESON_TAC[]);;

(* no three edges with two of them in the contract                           *)

let NO_CORNER = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X.
     MEM C GOOD /\ TRIANGULAR G /\ PROJECTION C G f g /\
     SPARSE (FREE C) (OUTER C) X /\ ~(?c. SHORT_CIRCUIT G c)
     ==> !x y z. ADJ G x y /\ ADJ G y z /\ ADJ G z x
                 ==> ~(IMAGE_EDGES g X x y /\ IMAGE_EDGES g X y z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
    `X:num->num->bool`; `x:A`; `y:A`; `z:A`] IMAGE_CORNER) THEN
  ASM_REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY] THEN
  MATCH_MP_TAC NO_SHORT_3 THEN ASM_REWRITE_TAC[]);;

let LIST_345 = prove
 (`!l:A list. 3 <= LENGTH l /\ LENGTH l <= 5
     ==> (?a b c. l = [a;b;c]) \/ (?a b c d. l = [a;b;c;d]) \/
         (?a b c d e. l = [a;b;c;d;e])`,
  GEN_TAC THEN REWRITE_TAC[ARITH_RULE
    `3 <= n /\ n <= 5 <=> n = 3 \/ n = 4 \/ n = 5`] THEN
  REWRITE_TAC[num_CONV `5`; num_CONV `4`; num_CONV `3`; num_CONV `2`;
    num_CONV `1`; LENGTH_EQ_CONS; LENGTH_EQ_NIL] THEN
  MESON_TAC[]);;

let NO_CIRCUIT_34 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) E a b c d.
     TRIANGULAR G /\ ~(?c. SHORT_CIRCUIT G c) /\
     (!x y z. ADJ G x y /\ ADJ G y z /\ ADJ G z x ==> ~(E x y /\ E y z))
     ==> (ADJ G a b /\ ADJ G b c /\ ADJ G c a /\ (E a b \/ E b c) /\
          (E b c \/ E c a) /\ (E c a \/ E a b) ==> F) /\
         (~(a = c) /\ ~(b = d) /\
          ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d a /\
          (E a b \/ E b c) /\ (E a b \/ E c d) /\ (E a b \/ E d a) /\
          (E b c \/ E c d) /\ (E b c \/ E d a) /\ (E c d \/ E d a) ==> F)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    ASM_MESON_TAC[];
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC)] THEN
  SUBGOAL_THEN `!u v:A. ADJ G u v ==> ADJ G v u` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR; ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ G a c \/ ADJ G b (d:A)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NO_SHORT_4 THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(E (a:A) b /\ E b (c:A)) /\ ~(E c d /\ E d (a:A))`
    MP_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    SUBGOAL_THEN `~(E (b:A) c /\ E c (d:A)) /\ ~(E d a /\ E a (b:A))`
    MP_TAC THENL [ASM_MESON_TAC[]; ASM_MESON_TAC[]]]);;

let NO_CHORD_5 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) E a b c d e.
     TRIANGULAR G /\ ~(?c. SHORT_CIRCUIT G c) /\
     (!x y z. ADJ G x y /\ ADJ G y z /\ ADJ G z x ==> ~(E x y /\ E y z)) /\
     ~(a = d) /\ ~(c = e) /\
     ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d e /\ ADJ G e a /\
     (E a b \/ E c d) /\ (E a b \/ E d e) /\ (E b c \/ E c d) /\
     (E b c \/ E d e) /\ (E a b \/ E e a) /\ (E b c \/ E e a) /\
     (E c d \/ E d e) /\ (E d e \/ E e a) /\ (E a b \/ E b c) /\
     (E c d \/ E e a)
     ==> ~ADJ G a c`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!u v:A. ADJ G u v ==> ADJ G v u` ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR; ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `~(E (a:A) b /\ E b (c:A))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ADJ G a d \/ ADJ G c (e:A)` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NO_SHORT_4 THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `~(E (d:A) e /\ E e (a:A))` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]];
    SUBGOAL_THEN `~(E (c:A) d /\ E d (e:A))` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_MESON_TAC[]]]);;

(* the wheel: t has only these neighbours *)

let WHEEL = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c d e t.
     ROTATION G /\
     (TRI G a b t /\ TRI G b c t /\ TRI G c d t /\ TRI G d e t /\
      TRI G e a t \/
      TRI G b a t /\ TRI G c b t /\ TRI G d c t /\ TRI G e d t /\
      TRI G a e t)
     ==> {x | ADJ G t x} = {a,b,c,d,e}`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `ADJ G t a /\ ADJ G t b /\ ADJ G t c /\ ADJ G t d /\
                ADJ G t (e:A)` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[TRI]) THEN ASM_MESON_TAC[ROTATION_ADJ];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `t:A`]
    ROTATION_AT) THEN
  ASM_REWRITE_TAC[CYCLE_CLOSED] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2 o CONJUNCT1) THEN
  REWRITE_TAC[INSERT_SUBSET; EMPTY_SUBSET; NOT_INSERT_EMPTY;
              FORALL_IN_INSERT; NOT_IN_EMPTY; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN (STRIP_ASSUME_TAC o REWRITE_RULE[TRI])) THEN
  ASM_REWRITE_TAC[]);;

let circuit_tac =
  REWRITE_TAC[LENGTH; SUCC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC(ONCE_DEPTH_CONV EXPAND_CASES_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN
  DISCH_THEN(fun th1 -> DISCH_THEN(fun th2 -> REWRITE_TAC[th1; th2]));;

let CIRCUIT_3 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) E a b c.
     CIRCUIT G [a;b;c] /\
     (!i j. i < LENGTH [a;b;c] /\ j < LENGTH [a;b;c] /\ ~(i = j)
            ==> E (EL i [a;b;c]) (SUCC [a;b;c] i) \/
                E (EL j [a;b;c]) (SUCC [a;b;c] j))
     ==> ADJ G a b /\ ADJ G b c /\ ADJ G c a /\
         ~(a = b) /\ ~(a = c) /\ ~(b = c) /\
         (E a b \/ E b c) /\ (E a b \/ E c a) /\ (E b c \/ E c a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CIRCUIT; PAIRWISE; ALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC)
    (fun th -> MP_TAC(end_itlist CONJ (map (fun (i,j) ->
      SPECL [mk_small_numeral i; mk_small_numeral j] th)
     [(0,1);(0,2);(1,2)])))) THEN
  circuit_tac);;

let CIRCUIT_4 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) E a b c d.
     CIRCUIT G [a;b;c;d] /\
     (!i j. i < LENGTH [a;b;c;d] /\ j < LENGTH [a;b;c;d] /\ ~(i = j)
            ==> E (EL i [a;b;c;d]) (SUCC [a;b;c;d] i) \/
                E (EL j [a;b;c;d]) (SUCC [a;b;c;d] j))
     ==> ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d a /\
         ~(a = b) /\ ~(a = c) /\ ~(a = d) /\ ~(b = c) /\ ~(b = d) /\
         ~(c = d) /\
         (E a b \/ E b c) /\ (E a b \/ E c d) /\ (E a b \/ E d a) /\
         (E b c \/ E c d) /\ (E b c \/ E d a) /\ (E c d \/ E d a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CIRCUIT; PAIRWISE; ALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC)
    (fun th -> MP_TAC(end_itlist CONJ (map (fun (i,j) ->
      SPECL [mk_small_numeral i; mk_small_numeral j] th)
     [(0,1);(0,2);(0,3);(1,2);(1,3);(2,3)])))) THEN
  circuit_tac);;

let CIRCUIT_5 = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) E a b c d e.
     CIRCUIT G [a;b;c;d;e] /\
     (!i j. i < LENGTH [a;b;c;d;e] /\ j < LENGTH [a;b;c;d;e] /\ ~(i = j)
            ==> E (EL i [a;b;c;d;e]) (SUCC [a;b;c;d;e] i) \/
                E (EL j [a;b;c;d;e]) (SUCC [a;b;c;d;e] j))
     ==> ADJ G a b /\ ADJ G b c /\ ADJ G c d /\ ADJ G d e /\ ADJ G e a /\
         ~(a = b) /\ ~(a = c) /\ ~(a = d) /\ ~(a = e) /\ ~(b = c) /\
         ~(b = d) /\ ~(b = e) /\ ~(c = d) /\ ~(c = e) /\ ~(d = e) /\
         (E a b \/ E b c) /\ (E a b \/ E c d) /\ (E a b \/ E d e) /\
         (E a b \/ E e a) /\ (E b c \/ E c d) /\ (E b c \/ E d e) /\
         (E b c \/ E e a) /\ (E c d \/ E d e) /\ (E c d \/ E e a) /\
         (E d e \/ E e a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CIRCUIT; PAIRWISE; ALL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (K ALL_TAC) MP_TAC)
    (fun th -> MP_TAC(end_itlist CONJ (map (fun (i,j) ->
      SPECL [mk_small_numeral i; mk_small_numeral j] th)
     [(0,1);(0,2);(0,3);(0,4);(1,2);(1,3);(1,4);(2,3);(2,4);(3,4)])))) THEN
  circuit_tac);;

(* the triad *)

let CARD_PAIR_LE = prove
 (`!M (x:A) y. M SUBSET {x,y} ==> CARD M <= 2`,
  REPEAT STRIP_TAC THEN TRANS_TAC LE_TRANS `CARD {x:A,y}` THEN
  ASM_SIMP_TAC[CARD_SUBSET; FINITE_INSERT; FINITE_EMPTY] THEN
  SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY] THEN ARITH_TAC);;

let NO_CLIQUE = prove
 (`!R M (a:A) b c d e.
     M SUBSET {a,b,c,d,e} /\ 3 <= CARD M /\
     (!x y. x IN M /\ y IN M /\ ~(x = y) ==> R x y) /\
     ~(a = c) /\ ~(b = d) /\ ~(c = e) /\ ~(d = a) /\ ~(e = b) /\
     ~R a c /\ ~R b d /\ ~R c e /\ ~R d a /\ ~R e b
     ==> F`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(a IN M /\ c IN M) /\ ~(b IN M /\ d IN M) /\
    ~(c IN M /\ e IN M) /\ ~(d IN M /\ a IN M) /\ ~(e IN M /\ (b:A) IN M)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?x y:A. M SUBSET {x,y}` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!x:A. x IN M ==> x = a \/ x = b \/ x = c \/ x = d \/ x = e`
    MP_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
    MAP_EVERY ASM_CASES_TAC [`(a:A) IN M`; `(b:A) IN M`; `(c:A) IN M`] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM]) THEN DISCH_TAC THENL
     [EXISTS_TAC `a:A` THEN EXISTS_TAC `b:A`;
      EXISTS_TAC `a:A` THEN EXISTS_TAC `b:A`;
      EXISTS_TAC `a:A` THEN EXISTS_TAC `e:A`;
      EXISTS_TAC `a:A` THEN EXISTS_TAC `e:A`;
      EXISTS_TAC `b:A` THEN EXISTS_TAC `c:A`;
      EXISTS_TAC `b:A` THEN EXISTS_TAC `b:A`;
      EXISTS_TAC `c:A` THEN EXISTS_TAC `d:A`;
      EXISTS_TAC `d:A` THEN EXISTS_TAC `e:A`] THEN
    ASM_MESON_TAC[]; ASM_MESON_TAC[CARD_PAIR_LE; ARITH_RULE
      `3 <= n ==> ~(n <= 2)`]]);;

(* a vertex v with three neighbours on the rim of a wheel with hub t         *)

let WHEEL_ONLY = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) a b c d e t v M.
     TRIANGULAR G /\ ~(?c. SHORT_CIRCUIT G c) /\
     ~(a = c) /\ ~(b = d) /\ ~(c = e) /\ ~(d = a) /\ ~(e = b) /\
     ~ADJ G a c /\ ~ADJ G b d /\ ~ADJ G c e /\ ~ADJ G d a /\ ~ADJ G e b /\
     {x | ADJ G t x} = {a,b,c,d,e} /\
     M SUBSET {a,b,c,d,e} /\ 3 <= CARD M /\ (!x. x IN M ==> ADJ G v x)
     ==> v = t`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `(!x y:A. ADJ G x y ==> ADJ G y x) /\ (!x:A. ~ADJ G x x)`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[TRIANGULAR; ROTATION_ADJ]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:A. ADJ G t x <=> x = a \/ x = b \/ x = c \/ x = d \/ x = e`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `ADJ G t (v:A)` THENL
   [SUBGOAL_THEN `?x y:A. M SUBSET {x,y}` STRIP_ASSUME_TAC THENL
     [ALL_TAC; ASM_MESON_TAC[CARD_PAIR_LE; ARITH_RULE
        `3 <= n ==> ~(n <= 2)`]] THEN
    SUBGOAL_THEN `!x:A. x IN M
        ==> ADJ G v x /\ (x = a \/ x = b \/ x = c \/ x = d \/ x = e)`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[SUBSET; IN_INSERT; NOT_IN_EMPTY] THEN
    SUBGOAL_THEN `v:A = a \/ v = b \/ v = c \/ v = d \/ v = e`
    STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[];
      MAP_EVERY EXISTS_TAC [`b:A`; `e:A`];
      MAP_EVERY EXISTS_TAC [`a:A`; `c:A`];
      MAP_EVERY EXISTS_TAC [`b:A`; `d:A`];
      MAP_EVERY EXISTS_TAC [`c:A`; `e:A`];
      MAP_EVERY EXISTS_TAC [`d:A`; `a:A`]] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`ADJ (G:(A->bool)#(A->A->bool)#(A->A->A))`;
    `M:A->bool`] NO_CLIQUE) THEN
  MAP_EVERY EXISTS_TAC [`a:A`; `b:A`; `c:A`; `d:A`; `e:A`] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `y:A`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `v:A`; `x:A`; `t:A`;
    `y:A`] NO_SHORT_4) THEN
  SUBGOAL_THEN `ADJ G v x /\ ADJ G v y /\ ADJ G t x /\ ADJ G t (y:A)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[] THEN ASM SET_TAC[]; ASM_REWRITE_TAC[]] THEN
  ASM_MESON_TAC[]);;

let RIM = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X a b c d e t v.
     MEM C GOOD /\ TRIANGULAR G /\ APPEARS C G f /\ PROJECTION C G f g /\
     SPARSE (FREE C) (OUTER C) X /\ TRIAD C X v /\
     ~(?c. SHORT_CIRCUIT G c) /\ PAIRWISE (\x y. ~(x = y)) [a;b;c;d;e] /\
     ~ADJ G a c /\ ~ADJ G b d /\ ~ADJ G c e /\ ~ADJ G d a /\ ~ADJ G e b /\
     {x | ADJ G t x} = {a,b,c,d,e} /\
     (!u w. X u w ==> TRIANGLE G {} (g u) (g w) t /\
                      g u IN {a,b,c,d,e})
     ==> F`,
  REPEAT GEN_TAC THEN REWRITE_TAC[TRIAD; PAIRWISE; ALL] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  ABBREV_TAC `S = {u | ADJ (FREE C) v u /\ ?w:num. X u w}` THEN
  SUBGOAL_THEN `!u. u IN S ==> ADJ (FREE C) v u /\ ?w:num. X u w`
  ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `CARD (IMAGE (g:num->A) S) = CARD (S:num->bool)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CARD_IMAGE_INJ THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o SPECL [`v:num`; `x:num`; `v:num`; `y:num`] o
        MATCH_MP PROJ_INJ2) THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{u | ADJ (FREE C) v u}` THEN CONJ_TAC THENL
       [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP GOOD_RIGID) THEN
        SIMP_TAC[ROTATION_AT]; EXPAND_TAC "S" THEN SET_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(d:A = a) /\ ~(e:A = b)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(g:num->A) v = t` ASSUME_TAC THENL
   [MATCH_MP_TAC WHEEL_ONLY THEN
    MAP_EVERY EXISTS_TAC [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `a:A`;
      `b:A`; `c:A`; `d:A`; `e:A`; `IMAGE (g:num->A) S`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP PROJ_ADJ) THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH (ROW C v) = 5` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `v:num` o el 1 o CONJUNCTS o
      GEN_REWRITE_RULE I [APPEARS]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    SUBGOAL_THEN `(f:num->A) v = t` SUBST1_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP PROJ_SAME) THEN ASM_MESON_TAC[];
      ASM_REWRITE_TAC[DEG]] THEN
    SIMP_TAC[CARD_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT;
             NOT_IN_EMPTY] THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl) o
    check (mentions `5`)) THEN
  ASM_REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `w:num`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o check (is_neg o concl) o
    check (mentions `OUTER C`)) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC LIFT_TRIANGLE THEN
  MAP_EVERY EXISTS_TAC [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`;
    `g:num->A`] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `X:num->num->bool`; `u:num`; `w:num`] CONTRACT_EDGE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let WHEEL_SIDE = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) x y t.
     TRI G x y t \/ TRI G y x t
     ==> TRIANGLE G {} x y t /\ TRIANGLE G {} y x t`,
  REWRITE_TAC[TRIANGLE; NOT_IN_EMPTY; TRI] THEN MESON_TAC[]);;

let RSST_3_5 = prove
 (`!C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g X l.
     MEM C GOOD /\ TRIANGULATION G /\ APPEARS C G f /\ PROJECTION C G f g /\
     SPARSE (FREE C) (OUTER C) (EDGE_SET X) /\ LENGTH X <= 4 /\
     (LENGTH X = 4 ==> ?v. TRIAD C (EDGE_SET X) v) /\
     CIRCUIT G l /\ EDGES_OFF (IMAGE_EDGES g (EDGE_SET X)) l <= 1
     ==> ?c. SHORT_CIRCUIT G c`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A)) /\
                TRIANGULAR G` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[TRIANGULAR] THEN
    ASM_MESON_TAC[TRIANGULATION; PLANE; TRIANGULATION_TRI]; ALL_TAC] THEN
  MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
    `EDGE_SET X`] NO_CORNER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [CIRCUIT]) THEN
  MP_TAC(ISPECL [`l:A list`; `g:num->A`; `X:(num#num)list`] EDGE_COUNT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `E = IMAGE_EDGES (g:num->A) (EDGE_SET X)` THEN
  MP_TAC(ISPEC `l:A list` LIST_345) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
    (REPEAT_TCL CHOOSE_THEN SUBST_ALL_TAC)) THENL
   [MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
      `E:A->A->bool`; `a:A`; `b:A`; `c:A`] CIRCUIT_3) THEN
    (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
      `E:A->A->bool`; `a:A`; `b:A`; `c:A`; `a:A`] NO_CIRCUIT_34) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT;
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
      `E:A->A->bool`; `a:A`; `b:A`; `c:A`; `d:A`] CIRCUIT_4) THEN
    (ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC]) THEN
    MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
      `E:A->A->bool`; `a:A`; `b:A`; `c:A`; `d:A`] NO_CIRCUIT_34) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC TAUT; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
    `E:A->A->bool`; `a:A`; `b:A`; `c:A`; `d:A`; `e:A`] CIRCUIT_5) THEN
  ANTS_TAC THENL [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `~ADJ G a c /\ ~ADJ G b d /\ ~ADJ G c e /\ ~ADJ G d a /\
                ~ADJ G e (b:A)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
        `E:A->A->bool`; `a:A`; `b:A`; `c:A`; `d:A`; `e:A`] NO_CHORD_5);
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
        `E:A->A->bool`; `b:A`; `c:A`; `d:A`; `e:A`; `a:A`] NO_CHORD_5);
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
        `E:A->A->bool`; `c:A`; `d:A`; `e:A`; `a:A`; `b:A`] NO_CHORD_5);
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
        `E:A->A->bool`; `d:A`; `e:A`; `a:A`; `b:A`; `c:A`] NO_CHORD_5);
      MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`;
        `E:A->A->bool`; `e:A`; `a:A`; `b:A`; `c:A`; `d:A`] NO_CHORD_5)] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `a:A`; `b:A`;
    `c:A`; `d:A`; `e:A`] NO_SHORT_5) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:A` (ASSUME_TAC o CONJUNCT2)) THEN
  MP_TAC(ISPECL [`G:(A->bool)#(A->A->bool)#(A->A->A)`; `a:A`; `b:A`;
    `c:A`; `d:A`; `e:A`; `t:A`] WHEEL) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (mentions `5`) o check (is_imp o concl)) THEN
  ANTS_TAC THENL [REWRITE_TAC[LENGTH] THEN ARITH_TAC; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (mentions
    `TRIAD C (EDGE_SET X)`)) THEN
  ANTS_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(X_CHOOSE_TAC `v:num`)] THEN
  SUBGOAL_THEN `!x y:A. x = a /\ y = b \/ x = b /\ y = c \/
      x = c /\ y = d \/ x = d /\ y = e \/ x = e /\ y = a
      ==> TRIANGLE G {} x y t /\ TRIANGLE G {} y x t /\
          x IN {a,b,c,d,e} /\ y IN {a,b,c,d,e}`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN
      (CONJUNCTS_THEN SUBST1_TAC)) THEN
    REWRITE_TAC[IN_INSERT; CONJ_ASSOC] THEN
    MATCH_MP_TAC WHEEL_SIDE THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN STRIP_ASSUME_TAC o check (mentions
      `TRI (G:(A->bool)#(A->A->bool)#(A->A->A))`) o
      check (is_disj o concl)) THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(ISPECL [`C:num#(num#num)list#(num list)list`;
    `G:(A->bool)#(A->A->bool)#(A->A->A)`; `f:num->A`; `g:num->A`;
    `EDGE_SET X`; `a:A`; `b:A`; `c:A`; `d:A`; `e:A`; `t:A`; `v:num`]
    RIM) THEN
  ASM_REWRITE_TAC[PAIRWISE; ALL] THEN
  MAP_EVERY X_GEN_TAC [`u:num`; `w:num`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:num`; `w:num`] o check (mentions
    `SUCC:A list->num->A`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` (fun th ->
    MP_TAC(CONJUNCT2 th) THEN MP_TAC(CONJUNCT1 th))) THEN
  REWRITE_TAC[LENGTH; ARITH_RULE
    `i < SUC(SUC(SUC(SUC(SUC 0)))) <=>
     i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4`] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[SUCC; LENGTH] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN
  CONV_TAC(ONCE_DEPTH_CONV el_conv) THEN ASM_MESON_TAC[]);;

type_invention_error := false;;
