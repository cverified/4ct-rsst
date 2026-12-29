(* ========================================================================= *)
(* The flow of charge in the program for (4.4): bits, halve, outlets, flows. *)
(* ========================================================================= *)

needs "rsst_search.ml";;
needs "rsst_outlet.ml";;

type_invention_error := true;;

(* BITAT s k: bit k of s *)

let BITAT = new_definition `BITAT s k <=> ODD (s DIV 2 EXP k)`;;

let BITAT_BITS = prove
 (`!n f x y k. k < n
               ==> (BITAT (ARM_BITS f n x y) k <=> f (BITAT x k) (BITAT y k))`,
  REWRITE_TAC[BITAT] THEN INDUCT_TAC THEN REWRITE_TAC[LT] THEN
  REWRITE_TAC[arm_def "ARM_BITS"] THEN REPEAT GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `k:num` num_CASES) THENL
   [REWRITE_TAC[EXP; DIV_1; BIT_LEMMA]; ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[EXP; GSYM DIV_DIV; BIT_LEMMA] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let BITAT_WAND = prove
 (`!x y k. k < 64 ==> (BITAT (WAND x y) k <=> BITAT x k /\ BITAT y k)`,
  SIMP_TAC[WAND; BITAT_BITS]);;

let BITAT_0 = prove
 (`!k. ~BITAT 0 k`,
  REWRITE_TAC[BITAT; DIV_0; ARITH]);;

let BITAT_NOT = prove
 (`!k n s. k < n /\ s < 2 EXP n
           ==> (BITAT (2 EXP n - 1 - s) k <=> ~BITAT s k)`,
  REWRITE_TAC[BITAT] THEN INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[EXP; DIV_1] THEN
    SUBGOAL_THEN `EVEN (2 EXP n)` MP_TAC THENL
     [REWRITE_TAC[EVEN_EXP; ARITH] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[EVEN_EXISTS] THEN DISCH_THEN(X_CHOOSE_TAC `m:num`) THEN
    SUBGOAL_THEN `(2 EXP n - 1 - s) + s + 1 = 2 * m` MP_TAC THENL
     [ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o AP_TERM `ODD`) THEN
      REWRITE_TAC[ODD_ADD; ODD_MULT; ARITH] THEN CONV_TAC TAUT];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[CONJUNCT1 LT]; POP_ASSUM(K ALL_TAC)] THEN
  REWRITE_TAC[LT_SUC] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXP; GSYM DIV_DIV] THEN
  SUBGOAL_THEN `(2 * 2 EXP n - 1 - s) DIV 2 = 2 EXP n - 1 - s DIV 2`
  SUBST1_TAC THENL
   [UNDISCH_TAC `s < 2 EXP SUC n` THEN REWRITE_TAC[EXP] THEN ARITH_TAC;
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl)) THEN
    UNDISCH_TAC `s < 2 EXP SUC n` THEN UNDISCH_TAC `k < n:num` THEN
    REWRITE_TAC[EXP] THEN ARITH_TAC]);;

let BITAT_255 = prove
 (`!s k. k < 8 /\ s < 256 ==> (BITAT (WSUB 255 s) k <=> ~BITAT s k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `WSUB 255 s = 2 EXP 8 - 1 - s` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_ARITH_TAC;
    MATCH_MP_TAC BITAT_NOT THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_REWRITE_TAC[]]);;

let BITAT_LOW = prove
 (`!s k. k < 8 ==> (BITAT (s MOD 256) k <=> BITAT s k)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM WAND_255] THEN
  ASM_SIMP_TAC[BITAT_WAND; ARITH_RULE `k < 8 ==> k < 64`] THEN
  MP_TAC(SPECL [`0`; `k:num`] BITAT_255) THEN
  ASM_REWRITE_TAC[BITAT_0; ARITH] THEN
  SUBST1_TAC(ARITH_RULE `255 = 255 - 0`) THEN
  SIMP_TAC[WSUB_SMALL; ARITH; LE_0]);;

(* the possible degrees at the places: S p has a bit for every class *)

let FITTED = new_definition
 `FITTED (G:(A->bool)#(A->A->bool)#(A->A->A)) w v n (S:num->num) <=>
    !p. p <= 5 * n ==> S p < 18446744073709551616 /\
                       BITAT (S p) (CLASS (DEG G (PV G w v n p)) - 1)`;;

let PV_VERT = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n p.
     WHEEL_AT G w v n ==> PV G w v n p IN VERT G /\
                          1 <= CLASS (DEG G (PV G w v n p)) /\
                          CLASS (DEG G (PV G w v n p)) <= 8`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN STRIP_TAC THEN
  (SUBGOAL_THEN `PV G (w:A) v n p IN VERT G` ASSUME_TAC THENL
    [FIRST_ASSUM(ASSUME_TAC o MATCH_MP TIGHT_ROTATION) THEN
     REWRITE_TAC[PV] THEN
     REPEAT(COND_CASES_TAC THENL
      [ASM_MESON_TAC[ROTATION; SPOKE_ADJ; FAN_SPOKE]; ALL_TAC]) THEN
     ASM_MESON_TAC[ROTATION; SPOKE_ADJ; FAN_SPOKE];
     CONJ_TAC THENL [FIRST_X_ASSUM ACCEPT_TAC; REWRITE_TAC[CLASS]] THEN
     SUBGOAL_THEN `5 <= DEG G (PV G (w:A) v n p)` MP_TAC THENL
      [ASM_MESON_TAC[]; ARITH_TAC]]));;

(* halve *)

let HALVE_19 = prove
 (`!A e p s. e + 125 < 330000
     ==> WP (\B. FRAME e (e + 125) 345419 A B /\
                 !q. q < 61
                     ==> B (e + q) =
                           (if q = p then WAND (WSUB 255 s) (A (e + q))
                            else A (e + q)) /\
                         B (e + 64 + q) = (if q = p then WAND (A (e + q)) s
                                           else A (e + q)))
            (cw_halve_19 p s (A,e,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef halve_defs "cw_halve_19"] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,e',i). e' = e /\ i <= 61 /\ FRAME e (e + 125) 345419 A B /\
       (!q. q < 61 /\ i <= q ==> B (e + q) = A (e + q)) /\
       !q. q < i
           ==> B (e + q) = (if q = p then WAND (WSUB 255 s) (A (e + q))
                            else A (e + q)) /\
               B (e + 64 + q) = (if q = p then WAND (A (e + q)) s
                                 else A (e + q))`;
    `\(B:num->num,e':num,i). 61 - i`;
    `\B. FRAME e (e + 125) 345419 A B /\
         !q. q < 61
             ==> B (e + q) = (if q = p then WAND (WSUB 255 s) (A (e + q))
                              else A (e + q)) /\
                 B (e + 64 + q) = (if q = p then WAND (A (e + q)) s
                                   else A (e + q))`;
    `cw_halve_19_body p s`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FRAME_REFL; LE_0; CONJUNCT1 LT]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `e':num`; `i:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[sdef halve_defs "cw_halve_19_body"] THEN
  ASM_CASES_TAC `i < 61` THENL
   [ALL_TAC;
    ASM_REWRITE_TAC[WP; SUMP] THEN REPEAT STRIP_TAC THEN
    ASM_MESON_TAC[ARITH_RULE `q < 61 /\ ~(i < 61) ==> q < i`]] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `WADD e i = e + i /\ WADD (e + i) 64 = e + 64 + i /\ e + i < 345536 /\
    e + 64 + i < 345536 /\ WADD i 1 = i + 1` (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(B:num->num) (e + i) = A (e + i)` SUBST1_TAC THENL
   [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  ABBREV_TAC `u = if i = p then WAND (WSUB 255 s) (A (e + i))
                  else A (e + i)` THEN
  ABBREV_TAC `u' = if i = p then WAND (A (e + i)) s else A (e + i)` THEN
  SUBGOAL_THEN
   `!D. (!j. D j = if j = e + 64 + i then u' else if j = e + i then u
                   else (B:num->num) j)
        ==> i + 1 <= 61 /\ FRAME e (e + 125) 345419 A D /\
            (!q. q < 61 /\ i + 1 <= q ==> D (e + q) = A (e + q)) /\
            (!q. q < i + 1
                 ==> D (e + q) =
                     (if q = p then WAND (WSUB 255 s) (A (e + q))
                      else A (e + q)) /\
                     D (e + 64 + q) = (if q = p then WAND (A (e + q)) s
                                       else A (e + q)))` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(fun th -> REWRITE_TAC[FRAME; th]) THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `i < 61` THEN ARITH_TAC;
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(j = e + 64 + i) /\ ~(j = e + i)`
       (fun th -> REWRITE_TAC[th]) THENL
       [POP_ASSUM MP_TAC THEN UNDISCH_TAC `i < 61` THEN
        UNDISCH_TAC `e + 125 < 330000` THEN ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN FIRST_X_ASSUM ACCEPT_TAC];
      X_GEN_TAC `q:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN `~(e + q = e + 64 + i) /\ ~(e + q = e + i) /\ i <= q`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `q < 61` THEN UNDISCH_TAC `i + 1 <= q` THEN ARITH_TAC;
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
          NO_TAC)];
      X_GEN_TAC `q:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `q:num = i` THENL
       [ASM_REWRITE_TAC[ARITH_RULE `~(e + i = e + 64 + i)`]; ALL_TAC] THEN
      SUBGOAL_THEN
       `q < i /\ ~(e + q = e + 64 + i) /\ ~(e + q = e + i) /\
        ~(e + 64 + q = e + 64 + i) /\ ~(e + 64 + q = e + i)`
      STRIP_ASSUME_TAC THENL
       [UNDISCH_TAC `i < 61` THEN UNDISCH_TAC `q < i + 1` THEN
        UNDISCH_TAC `~(q:num = i)` THEN ARITH_TAC;
        ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN
          NO_TAC)]];
    ALL_TAC] THEN
  SUBGOAL_THEN `61 - (i + 1) < 61 - i` ASSUME_TAC THENL
   [UNDISCH_TAC `i < 61` THEN ARITH_TAC; ALL_TAC] THEN
  W(fun (_,g) -> SUBGOAL_THEN (mk_eq(rand g,
   `SOME (INL (UPD (UPD B (e + i) u) (e + 64 + i) u',e,i + 1))
      :((num->num)#num#num + (num->num))option`)) SUBST1_TAC) THENL
   [MAP_EVERY EXPAND_TAC ["u'"; "u"] THEN
    COND_CASES_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[PAIR_EQ; FUN_EQ_THM; UPD] THEN X_GEN_TAC `j:num` THEN
    REPEAT(COND_CASES_TAC THEN REWRITE_TAC[]) THEN
    ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `UPD (UPD B (e + i) u) (e + 64 + i) u'`) THEN
  ANTS_TAC THENL [REWRITE_TAC[UPD]; ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[WP; SUMP; th] THEN NO_TAC));;

let HALVE_WP = prove
 (`!A e p s. e + 125 < 330000
     ==> WP (\(B,r). FRAME e (e + 125) 345419 A B /\
                 !q. q < 61
                     ==> B (e + q) =
                           (if q = p then WAND (WSUB 255 s) (A (e + q))
                            else A (e + q)) /\
                         B (e + 64 + q) = (if q = p then WAND (A (e + q)) s
                                           else A (e + q)))
            (cw_halve A e p s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef halve_defs "cw_halve"; WP_OBIND] THEN
  MP_TAC(SPEC_ALL HALVE_19) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN WP_USE_TAC THEN SIMP_TAC[WP]);;

let HALVE_FITTED = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n S S1 S2 p s.
     WHEEL_AT G w v n /\ n <= 12 /\ FITTED G w v n S /\ s < 256 /\
     (!q. q < 61 ==> S1 q = (if q = p then WAND (WSUB 255 s) (S q) else S q) /\
                     S2 q = (if q = p then WAND (S q) s else S q))
     ==> FITTED G w v n S1 \/ FITTED G w v n S2`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `k = CLASS (DEG G (PV G (w:A) v n p)) - 1` THEN
  SUBGOAL_THEN `k < 8 /\ k < 64` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k" THEN
    MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `p:num`] PV_VERT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ARITH_TAC]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. q <= 5 * n ==> q < 61` ASSUME_TAC THENL
   [UNDISCH_TAC `n <= 12` THEN ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FITTED]) THEN DISCH_TAC THEN
  (ASM_CASES_TAC `BITAT s k` THENL [DISJ2_TAC; DISJ1_TAC]) THEN
  (REWRITE_TAC[FITTED] THEN X_GEN_TAC `q:num` THEN DISCH_TAC THEN
   SUBGOAL_THEN `q < 61` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
   FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `q < 61`)]) THEN
   COND_CASES_TAC THENL [ALL_TAC; ASM_SIMP_TAC[]] THEN
   FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[WORD_LT] THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `p:num`) THEN
   ASM_SIMP_TAC[BITAT_WAND; BITAT_255]));;
(* outlets.  UVAL S n x u l: the variable u after the items l               *)

let ITEM_AT = new_definition
 `ITEM_AT n x t = if 65536 <= t then 5 * n
                  else ((t DIV 256) MOD 16) * n +
                       ((x + n + t DIV 4096) - 4) MOD n`;;

let UVAL = define
 `(UVAL S n x u [] = u) /\
  (UVAL S n x u (CONS t l) =
     UVAL S n x (if WAND (S (ITEM_AT n x t)) (t MOD 256) = 0 then 2
                 else if u = 0 /\ ~(WAND (S (ITEM_AT n x t)) (t MOD 256) =
                                    S (ITEM_AT n x t)) then 1 else u) l)`;;

(* a split, or 0; 65536 means that nothing is left *)

let NICE = new_definition `NICE s <=> ~(s = 65536)`;;

let WAND_COMM = prove
 (`!x y. WAND x y = WAND y x`,
  REWRITE_TAC[WAND] THEN SPEC_TAC(`64`,`k:num`) THEN INDUCT_TAC THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[arm_def "ARM_BITS"] THEN
  FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV)
    [th]) THEN
  REWRITE_TAC[CONJ_SYM]);;

let NICE_WOR = prove
 (`!x s. ~(s MOD 256 = 0) ==> NICE (WOR x s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NICE; CONTRAPOS_THM] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\x. x MOD 256`) THEN
  REWRITE_TAC[GSYM WAND_255] THEN ONCE_REWRITE_TAC[WAND_COMM] THEN
  REWRITE_TAC[] THEN GEN_REWRITE_TAC (LAND_CONV o RAND_CONV)
    [WAND_COMM] THEN REWRITE_TAC[WAND_255] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN SIMP_TAC[WAND_WOR]);;

let WAND_0 = prove
 (`!x. WAND x 0 = 0`,
  GEN_TAC THEN REWRITE_TAC[WAND] THEN
  MP_TAC(SPECL [`0`; `64`; `x:num`] BITS_MASK) THEN
  REWRITE_TAC[EXP; ARITH; MOD_1; LE_0]);;

let WAND_15 = prove
 (`!x. WAND x 15 = x MOD 16`,
  GEN_TAC THEN REWRITE_TAC[WAND] THEN
  MP_TAC(SPECL [`4`; `64`; `x:num`] BITS_MASK) THEN
  CONV_TAC NUM_REDUCE_CONV);;

let ITEM_AT_LT = prove
 (`!n x t. 5 <= n /\ n <= 12 ==> ITEM_AT n x t < 192`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ITEM_AT] THEN
  COND_CASES_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((x + n + t DIV 4096) - 4) MOD n < n` ASSUME_TAC THENL
   [REWRITE_TAC[MOD_LT_EQ] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(t DIV 256) MOD 16 * n <= 15 * n` ASSUME_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN
    MP_TAC(SPECL [`t DIV 256`; `16`] MOD_LT_EQ) THEN ARITH_TAC;
    ASM_ARITH_TAC]);;

let OUTLETS_35 = prove
 (`!A c e p s u i split sb.
     e + p < 330000 /\ i < 200000 /\ NICE sb /\ s < 256
     ==> WP (SUMP (\(c',u',i',sb').
                     c' = c /\ i' = i + 1 /\ NICE sb' /\
                     u' = (if WAND (A (e + p)) s = 0 then 2
                           else if u = 0 /\ ~(WAND (A (e + p)) s = A (e + p))
                                then 1 else u))
                  (\y. F))
            (cw_outlets_35 A c e p s u i split sb)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef outlets_defs "cw_outlets_35"] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `WADD e p = e + p /\ e + p < 345536 /\ WADD i 1 = i + 1`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `WAND (A (e + p:num)) s = 0` THEN
  ASM_REWRITE_TAC[WP; SUMP] THEN
  SUBGOAL_THEN `NICE (WOR (WMUL p 256) s)` ASSUME_TAC THENL
   [MATCH_MP_TAC NICE_WOR THEN ASM_SIMP_TAC[MOD_LT] THEN
    ASM_MESON_TAC[WAND_0]; ALL_TAC] THEN
  REPEAT(COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP]) THEN
  ASM_MESON_TAC[]);;

let OUTLETS_52 = prove
 (`!A n e x split m l c u i sb.
     5 <= n /\ n <= 12 /\ x < n /\ e + 192 < 330000 /\ m < 200000 /\
     SUF A (c + 1) l /\ c + LENGTH l < 200000 /\ i + LENGTH l = m /\
     ALL (\t. t < 18446744073709551616) l /\ NICE sb
     ==> WP (\(c',u',sb'). c' = c + LENGTH l /\ NICE sb' /\
                           u' = UVAL (\p. A (e + p)) n x u l)
            (cw_outlets_52 A n e x split m (c,u,i,sb))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  GEN_TAC THEN REWRITE_TAC[sdef outlets_defs "cw_outlets_52"] THEN
  LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC ITER_NEXT THEN
    REWRITE_TAC[sdef outlets_defs "cw_outlets_52_body"] THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th))) THEN
    REWRITE_TAC[LENGTH; ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[LT_REFL; WP; SUMP; LENGTH; UVAL; ADD_CLAUSES];
    ALL_TAC] THEN
  REWRITE_TAC[SUF_CONS; ALL; LENGTH; ADD1] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC ITER_NEXT THEN
  REWRITE_TAC[sdef outlets_defs "cw_outlets_52_body"] THEN
  SUBGOAL_THEN `i < m /\ WADD c 1 = c + 1 /\ c + 1 < 345536`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN
   `(if 65536 <= h
     then cw_outlets_35 A (c + 1) e (WADD n (WMUL n 4)) (WAND h 255) u i
            split sb
     else cw_outlets_35 A (c + 1) e
            (WADD
             (WSUB (WSUB (WADD (WADD x n) (h DIV 4096)) 4)
              (WMUL (if n = 0 then 0
                     else WSUB (WADD (WADD x n) (h DIV 4096)) 4 DIV n) n))
             (WMUL (WAND (h DIV 256) 15) n))
            (WAND h 255) u i split sb) =
    cw_outlets_35 A (c + 1) e (ITEM_AT n x h) (h MOD 256) u i split sb`
  SUBST1_TAC THENL
   [REWRITE_TAC[WAND_255; WAND_15; ITEM_AT] THEN COND_CASES_TAC THENL
     [SUBGOAL_THEN `WADD n (WMUL n 4) = 5 * n`
       (fun th -> REWRITE_TAC[th]) THEN
      CONV_ASM W_CONV THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `~(n = 0) /\ h DIV 4096 < 16` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `WSUB (WADD (WADD x n) (h DIV 4096)) 4 =
                  (x + n + h DIV 4096) - 4` SUBST1_TAC THENL
     [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `y = (x + n + h DIV 4096) - 4` THEN
    SUBGOAL_THEN `y < 40` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `j = (h DIV 256) MOD 16` THEN
    SUBGOAL_THEN `j <= 15` ASSUME_TAC THENL
     [EXPAND_TAC "j" THEN
      MP_TAC(SPECL [`h DIV 256`; `16`] MOD_LT_EQ) THEN ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`y:num`; `n:num`] DIVISION) THEN ASM_REWRITE_TAC[] THEN
    ABBREV_TAC `q = y DIV n` THEN ABBREV_TAC `r = y MOD n` THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `j * n <= 15 * n` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
    SUBGOAL_THEN `WMUL q n = q * n /\ WMUL j n = j * n` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC WMUL_SMALL THEN ASM_ARITH_TAC;
      ASM_REWRITE_TAC[]] THEN
    SUBGOAL_THEN `WADD (WSUB (q * n + r) (q * n)) (j * n) = j * n + r`
     (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `WSUB (q * n + r) (q * n) = r` SUBST1_TAC THENL
     [ASM_SIMP_TAC[WSUB_SMALL; LE_ADD; ADD_SUB2;
        ARITH_RULE `y < 40 ==> y < 18446744073709551616`] THEN
      MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `(q * n + r) - q * n` THEN
      CONJ_TAC THENL [MATCH_MP_TAC WSUB_SMALL; ARITH_TAC] THEN
      ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `j * n + r = r + j * n`] THEN
    MATCH_MP_TAC WADD_SMALL THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`A:num->num`; `c + 1`; `e:num`; `ITEM_AT n x h`;
    `h MOD 256`; `u:num`; `i:num`; `split:num`; `sb:num`] OUTLETS_35) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`n:num`; `x:num`; `h:num`]
      ITEM_AT_LT) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`h:num`; `256`] MOD_LT_EQ) THEN ASM_ARITH_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[SUMP; FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`c':num`; `u':num`; `i':num`; `sb':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 SUBST1_TAC
    STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`c + 1`; `u':num`; `i + 1`; `sb':num`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[UVAL] THEN ARITH_TAC);;

(* the rules in the data, and how many are certain (u = 0) or possible       *)

let RULES_AT = define
 `(RULES_AT (A:num->num) c [] <=> c < 200000 /\ A c = 0) /\
  (RULES_AT A c (CONS r l) <=>
     A c = LENGTH r /\ ~(LENGTH r = 0) /\ SUF A (c + 1) r /\
     c + LENGTH r < 200000 /\
     ALL (\t. t < 18446744073709551616) r /\
     RULES_AT A (c + LENGTH r + 1) l)`;;

let HOWMANY = new_definition
 `HOWMANY k S n x rs = LENGTH (FILTER (\r. UVAL S n x 0 r = k) rs)`;;

let HOWMANY_CONS = prove
 (`!k S n x r rs.
     HOWMANY k S n x [] = 0 /\
     HOWMANY k S n x (CONS r rs) =
       (if UVAL S n x 0 r = k then 1 else 0) + HOWMANY k S n x rs`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HOWMANY; LIST_FILTER; LENGTH] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

let HOWMANY_LE = prove
 (`!k S n x rs. HOWMANY k S n x rs <= LENGTH rs`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[HOWMANY_CONS; LENGTH; LE_REFL] THEN
  COND_CASES_TAC THEN ASM_ARITH_TAC);;

let OUTLETS_64 = prove
 (`!A n e x rs c split sb all some.
     5 <= n /\ n <= 12 /\ x < n /\ e + 192 < 330000 /\
     RULES_AT A c rs /\ all + LENGTH rs < 200000 /\
     some + LENGTH rs < 200000 /\ NICE split /\ NICE sb
     ==> WP (\(split',all',some').
               NICE split' /\
               all' = all + HOWMANY 0 (\p. A (e + p)) n x rs /\
               some' = some + HOWMANY 1 (\p. A (e + p)) n x rs)
            (cw_outlets_64 A n e x (c,split,sb,all,some))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[sdef outlets_defs "cw_outlets_64"] THEN
  LIST_INDUCT_TAC THENL
   [REWRITE_TAC[RULES_AT] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC ITER_NEXT THEN
    REWRITE_TAC[sdef outlets_defs "cw_outlets_64_body"] THEN
    SUBGOAL_THEN `c < 345536` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[WP; SUMP; HOWMANY_CONS; ADD_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[RULES_AT; LENGTH; ADD1; HOWMANY_CONS] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC ITER_NEXT THEN
  REWRITE_TAC[sdef outlets_defs "cw_outlets_64_body"] THEN
  SUBGOAL_THEN `c < 345536` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `n:num`; `e:num`; `x:num`; `split:num`;
    `LENGTH(h:num list)`; `h:num list`; `c:num`; `0`; `0`; `sb:num`]
    OUTLETS_52) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ADD_CLAUSES] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`c':num`; `u':num`; `sb':num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (ASSUME_TAC o SYM))) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `WADD (c + LENGTH(h:num list)) 1 = c + LENGTH h + 1 /\
    WADD all 1 = all + 1 /\ WADD some 1 = some + 1`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c + LENGTH(h:num list) + 1`) THEN
  DISCH_THEN(fun th ->
    MP_TAC(GENL [`sp:num`; `a:num`; `s:num`]
      (SPECL [`sp:num`; `sb':num`; `a:num`; `s:num`] th))) THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (LAND_CONV o TOP_DEPTH_CONV) [ADD_ASSOC] THEN
  DISCH_TAC THEN
  (ASM_CASES_TAC `u' = 0` THENL
    [FIRST_X_ASSUM SUBST_ALL_TAC;
     ASM_CASES_TAC `u' = 1` THENL [FIRST_X_ASSUM SUBST_ALL_TAC; ALL_TAC]]) THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN REPEAT COND_CASES_TAC THEN
  ASM_REWRITE_TAC[WP; SUMP; ADD_CLAUSES; ARITH_EQ; ADD_ASSOC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let OUTLETS_WP = prove
 (`!A n e x rs c.
     A 204500 = n /\ 5 <= n /\ n <= 12 /\ x < n /\ e + 192 < 330000 /\
     RULES_AT A c rs /\ LENGTH rs < 200000
     ==> WP (\(B,r). (!i. ~(i = 204300) /\ ~(i = 204301) /\ ~(i = 204302)
                          ==> B i = A i) /\
                     B 204300 = HOWMANY 1 (\p. A (e + p)) n x rs /\
                     B 204301 = HOWMANY 0 (\p. A (e + p)) n x rs /\
                     NICE (B 204302))
            (cw_outlets A c e x)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[sdef outlets_defs "cw_outlets"; WP_OBIND] THEN
  MP_TAC(SPECL [`A:num->num`; `n:num`; `e:num`; `x:num`;
    `rs:(num list)list`; `c:num`; `0`; `0`; `0`; `0`] OUTLETS_64) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NICE; ADD_CLAUSES; ARITH_EQ]; ALL_TAC] THEN
  REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN WP_USE_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[WP] THEN
  ASM_REWRITE_TAC[UPD; ARITH] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;
(* what the counts mean: the words of a rule and the bounds of INLETS etc.   *)

let ITEM_IS = new_definition
 `ITEM_IS t (j,m,lo,hi) <=>
    (if j = 5 then 65536 <= t
     else t < 65536 /\ (t DIV 256) MOD 16 = j /\ t DIV 4096 = m /\
          j <= 4 /\ m <= 10) /\
    lo <= 12 /\ hi <= 12 /\
    (!k. k < 8 ==> (BITAT (t MOD 256) k <=>
                    lo <= k + 5 /\ (hi = 12 \/ k + 5 <= hi)))`;;

(* the spoke x of the program is the spoke b + 5 of the rules *)

let SPOT_12 = prove
 (`!m i. m <= 10 /\ ((5 + 12 + m) - 4) MOD 12 = i ==> i = m + 1`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(5 + 12 + m) - 4 = 1 * 12 + (m + 1)` SUBST1_TAC THENL
   [ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(m + 1) MOD 12 = m + 1` MP_TAC THENL
   [MATCH_MP_TAC MOD_LT THEN UNDISCH_TAC `m <= 10` THEN ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let SPOT_NEXT = prove
 (`!n y i. 5 <= n /\ (y + 1) MOD n = i
           ==> (y + 2) MOD n = (i + 1) MOD n /\
               y MOD n = BEFORE n i MOD n /\
               (BEFORE n i + 1) MOD n = i`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [EXPAND_TAC "i" THEN CONV_TAC MOD_DOWN_CONV THEN
    REWRITE_TAC[GSYM ADD_ASSOC; ARITH]; ALL_TAC] THEN
  MP_TAC(SPECL [`y + 1`; `n:num`] DIVISION) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `5 <= n` THEN ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  ABBREV_TAC `q = (y + 1) DIV n` THEN STRIP_TAC THEN
  REWRITE_TAC[BEFORE] THEN COND_CASES_TAC THENL
   [SUBGOAL_THEN `?r. q = r + 1` (X_CHOOSE_THEN `r:num` SUBST_ALL_TAC) THENL
     [EXISTS_TAC `q - 1` THEN
      SUBGOAL_THEN `~(q = 0)` MP_TAC THENL
       [DISCH_THEN SUBST_ALL_TAC THEN UNDISCH_TAC `y + 1 = 0 * n + i` THEN
        ASM_REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `y = r * n + (n - 1) /\ n - 1 + 1 = n` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `y + 1 = (r + 1) * n + i` THEN UNDISCH_TAC `5 <= n` THEN
      ASM_REWRITE_TAC[RIGHT_ADD_DISTRIB] THEN ARITH_TAC;
      ASM_REWRITE_TAC[MOD_MULT_ADD; MOD_REFL]];
    SUBGOAL_THEN `y = q * n + (i - 1) /\ i - 1 + 1 = i` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `y + 1 = q * n + i` THEN UNDISCH_TAC `~(i = 0)` THEN
      ARITH_TAC;
      ASM_REWRITE_TAC[MOD_MULT_ADD] THEN MATCH_MP_TAC MOD_LT THEN
      FIRST_X_ASSUM ACCEPT_TAC]]);;

let SPOT_SPOKES = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n x b m i.
     WHEEL_AT G w v n /\ x < n /\ (n = 12 ==> x = 5 /\ b = 0) /\
     (n < 12 ==> b = (x + n) - 5) /\ m <= 10 /\
     ((x + n + m) - 4) MOD n = i /\ i < n
     ==> SPOKE G w v (b + m + 1) = SPOKE G w v i /\
         SPOKE G w v (b + m + 2) = SPOKE G w v (i + 1) /\
         SPOKE G w v (b + m) = SPOKE G w v (BEFORE n i) /\
         SPOKE G w v (BEFORE n i + 1) = SPOKE G w v i`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n = 12` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN REWRITE_TAC[LT_REFL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = m + 1` SUBST_ALL_TAC THENL
     [MATCH_MP_TAC SPOT_12 THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ADD_CLAUSES; BEFORE; ADD_EQ_0; ARITH_EQ; ADD_SUB;
                    GSYM ADD_ASSOC; ARITH]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `n < 12 /\ DEG G (w:A) = n /\ TIGHT G /\ ADJ G w v /\ 5 <= n`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[WHEEL_AT]; ALL_TAC] THEN
  ASM_SIMP_TAC[SPOKE_EQ] THEN
  SUBGOAL_THEN `((x + n) - 5 + m + 1) MOD n = i` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `5 <= n` THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `(x + n) - 5 + m`; `i:num`] SPOT_NEXT) THEN
  SUBGOAL_THEN `i MOD n = i` ASSUME_TAC THENL
   [ASM_SIMP_TAC[MOD_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let SPOT_PV = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n x b j m lo hi t.
     WHEEL_AT G w v n /\ x < n /\ (n = 12 ==> x = 5 /\ b = 0) /\
     (n < 12 ==> b = (x + n) - 5) /\ ITEM_IS t (j,m,lo,hi)
     ==> SPOT G w v b j m = PV G w v n (ITEM_AT n x t) /\
         ITEM_AT n x t <= 5 * n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ITEM_IS] THEN STRIP_TAC THEN
  SUBGOAL_THEN `5 <= n /\ n <= 12` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [WHEEL_AT]) THEN
    ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `j = 5` THENL
   [FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[SPOT; ITEM_AT; PV_HUB; LE_REFL]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_cond o concl)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ITEM_AT; GSYM NOT_LT] THEN
  ABBREV_TAC `i = ((x + n + m) - 4) MOD n` THEN
  SUBGOAL_THEN `i < n` ASSUME_TAC THENL
   [EXPAND_TAC "i" THEN REWRITE_TAC[MOD_LT_EQ] THEN
    UNDISCH_TAC `5 <= n` THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `j * n <= 4 * n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[LE_MULT_RCANCEL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `j * n <= 4 * n` THEN UNDISCH_TAC `i < n:num` THEN
    ARITH_TAC] THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `x:num`; `b:num`; `m:num`;
    `i:num`] SPOT_SPOKES) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `!i i' j. SPOKE G (w:A) v i = SPOKE G w v i' /\
                         SPOKE G w v (i + 1) = SPOKE G w v (i' + 1)
                         ==> FAN G w v i j = FAN G w v i' j`
  ASSUME_TAC THENL [SIMP_TAC[FAN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[SPOT] THEN
  ASM_CASES_TAC `j = 0` THENL
   [ASM_SIMP_TAC[MULT_CLAUSES; ADD_CLAUSES; PV_SPOKE]; ALL_TAC] THEN
  ASM_CASES_TAC `j = 1` THENL
   [ASM_SIMP_TAC[MULT_CLAUSES; PV_HAT] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ARITH_RULE `(b + m + 1) + 1 = b + m + 2`]; ALL_TAC] THEN
  SUBGOAL_THEN `2 <= j` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_SIMP_TAC[PV_OVER]] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[GSYM ADD_ASSOC]);;

let OUTLET_BIT = prove
 (`!d t j m lo hi. 5 <= d /\ ITEM_IS t (j,m,lo,hi)
     ==> (lo <= d /\ (hi = 12 \/ d <= hi) <=>
           BITAT (t MOD 256) (CLASS d - 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ITEM_IS] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `CLASS d - 1`) THEN
  REWRITE_TAC[CLASS] THEN COND_CASES_TAC THEN
  (ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
  ASM_ARITH_TAC);;

let UVAL_STEP = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n x b S t i.
     WHEEL_AT G w v n /\ x < n /\ (n = 12 ==> x = 5 /\ b = 0) /\
     (n < 12 ==> b = (x + n) - 5) /\ FITTED G w v n S /\ ITEM_IS t i
     ==> (WAND (S (ITEM_AT n x t)) (t MOD 256) = 0 ==> ~OUTLET_OK G w v b i) /\
         (WAND (S (ITEM_AT n x t)) (t MOD 256) = S (ITEM_AT n x t)
          ==> OUTLET_OK G w v b i)`,
  REPEAT GEN_TAC THEN SPEC_TAC(`i:num#num#num#num`,`i:num#num#num#num`) THEN
  REWRITE_TAC[FORALL_PAIR_THM; OUTLET_OK] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `m:num`; `lo:num`; `hi:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `x:num`; `b:num`; `j:num`;
    `m:num`; `lo:num`; `hi:num`; `t:num`] SPOT_PV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `p = ITEM_AT n x t` THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `p:num`] PV_VERT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `5 <= DEG G (PV G (w:A) v n p)` ASSUME_TAC THENL
   [ASM_MESON_TAC[WHEEL_AT]; ALL_TAC] THEN
  MP_TAC(SPECL [`DEG G (PV G (w:A) v n p)`; `t:num`; `j:num`; `m:num`;
    `lo:num`; `hi:num`] OUTLET_BIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `BITAT (S(p:num)) (CLASS (DEG G (PV G (w:A) v n p)) - 1)`
  ASSUME_TAC THENL [ASM_MESON_TAC[FITTED]; ALL_TAC] THEN
  ABBREV_TAC `k = CLASS (DEG G (PV G (w:A) v n p)) - 1` THEN
  SUBGOAL_THEN `k < 64` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`(S:num->num) p`; `t MOD 256`; `k:num`] BITAT_WAND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN CONJ_TAC THEN
  DISCH_THEN(fun h -> POP_ASSUM(MP_TAC o REWRITE_RULE[h])) THEN
  ASM_REWRITE_TAC[BITAT_0]);;

let UVAL_MEANS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n x b S.
     WHEEL_AT G w v n /\ x < n /\ (n = 12 ==> x = 5 /\ b = 0) /\
     (n < 12 ==> b = (x + n) - 5) /\ FITTED G w v n S
     ==> !l its u.
           ALL2 ITEM_IS l its
           ==> (UVAL S n x u l = 0 ==> u = 0 /\ OUTLETS_OK G w v b its) /\
               (OUTLETS_OK G w v b its /\ u <= 1 ==> UVAL S n x u l <= 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THENL
   [LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; UVAL; OUTLETS_OK; ALL];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; UVAL; OUTLETS_OK; ALL] THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `x:num`; `b:num`; `S:num->num`;
    `h:num`; `h':num#num#num#num`] UVAL_STEP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
   `if WAND (S (ITEM_AT n x h)) (h MOD 256) = 0 then 2
    else if u = 0 /\ ~(WAND (S (ITEM_AT n x h)) (h MOD 256) =
                       S (ITEM_AT n x h)) then 1 else u` o
    SPEC `t':(num#num#num#num)list` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[GSYM OUTLETS_OK] THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_THEN(fun h -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP h)) THEN
    REPEAT(COND_CASES_TAC THEN REWRITE_TAC[ARITH_EQ]) THEN
    ASM_MESON_TAC[];
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[LE_REFL]]);;

let HOWMANY_MEANS = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n x b S.
     WHEEL_AT G w v n /\ x < n /\ (n = 12 ==> x = 5 /\ b = 0) /\
     (n < 12 ==> b = (x + n) - 5) /\ FITTED G w v n S
     ==> !rs its. ALL2 (ALL2 ITEM_IS) rs its
           ==> HOWMANY 0 S n x rs <=
                 LENGTH (FILTER (OUTLETS_OK G w v b) its) /\
               LENGTH (FILTER (OUTLETS_OK G w v b) its) <=
                 HOWMANY 0 S n x rs + HOWMANY 1 S n x rs`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP UVAL_MEANS) THEN LIST_INDUCT_TAC THENL
   [LIST_INDUCT_TAC THEN
    REWRITE_TAC[ALL2; HOWMANY_CONS; LIST_FILTER; LENGTH; LE_REFL;
                ADD_CLAUSES];
    ALL_TAC] THEN
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL2; HOWMANY_CONS; LIST_FILTER] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t':((num#num#num#num)list)list` o
    check (can (find_term ((=) `HOWMANY`)) o concl)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:num list`; `h':(num#num#num#num)list`;
    `0`]) THEN
  ASM_REWRITE_TAC[LE_0] THEN
  ASM_CASES_TAC `OUTLETS_OK G (w:A) v b h'` THEN
  ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC);;

(* the two directions *)

let FLOWS_MEAN = prove
 (`!(G:(A->bool)#(A->A->bool)#(A->A->A)) w v n x S rs1 rs2.
     WHEEL_AT G w v n /\ x < n /\ (n = 12 ==> x = 5) /\ FITTED G w v n S /\
     ALL2 (ALL2 ITEM_IS) rs1 INLETS /\ ALL2 (ALL2 ITEM_IS) rs2 OUTLETS
     ==> FLOW G (SPOKE G w v x) w <=
           HOWMANY 0 S n x rs1 + HOWMANY 1 S n x rs1 /\
         HOWMANY 0 S n x rs2 <= FLOW G w (SPOKE G w v x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `TIGHT G /\ ADJ G (w:A) v /\ 5 <= n /\
                (n < 12 /\ DEG G w = n \/ n = 12)`
  (fun th -> STRIP_ASSUME_TAC(CONJUNCT1 th) THEN
    STRIP_ASSUME_TAC(CONJUNCT1(CONJUNCT2 th)) THEN
    STRIP_ASSUME_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 th))) THEN
    ASSUME_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 th)))) THENL
   [ASM_MESON_TAC[WHEEL_AT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `?b. (n = 12 ==> x = 5 /\ b = 0) /\ (n < 12 ==> b = (x + n) - 5) /\
        SPOKE G (w:A) v x = SPOKE G w v (b + 5)` STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `n = 12` THENL
     [EXISTS_TAC `0` THEN
      SUBGOAL_THEN `x = 5` (fun th -> REWRITE_TAC[th; ADD_CLAUSES]) THENL
       [ASM_MESON_TAC[]; ASM_REWRITE_TAC[LT_REFL]]; ALL_TAC] THEN
    EXISTS_TAC `(x + n) - 5` THEN
    SUBGOAL_THEN `DEG G (w:A) = n` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[SPOKE_EQ] THEN
    SUBGOAL_THEN `(x + n) - 5 + 5 = 1 * n + x` SUBST1_TAC THENL
     [UNDISCH_TAC `5 <= n` THEN ARITH_TAC; REWRITE_TAC[MOD_MULT_ADD]];
    ALL_TAC] THEN
  (ASM_SIMP_TAC[FLOW_IN; FLOW_OUT] THEN
   MP_TAC(ISPECL [wG; `w:A`; `v:A`; `n:num`; `x:num`; `b:num`; `S:num->num`]
     HOWMANY_MEANS) THEN
   ANTS_TAC THENL
    [REPEAT CONJ_TAC THEN FIRST_X_ASSUM ACCEPT_TAC; ALL_TAC] THEN
   DISCH_THEN(fun th ->
     MP_TAC(SPECL [`rs1:(num list)list`;
       `INLETS:((num#num#num#num)list)list`] th) THEN
     MP_TAC(SPECL [`rs2:(num list)list`;
       `OUTLETS:((num#num#num#num)list)list`] th)) THEN
   ASM_REWRITE_TAC[] THEN SIMP_TAC[]));;
(* flows: the spokes i < k of a set                                          *)

let PART = define
 `(PART s f 0 = 0) /\
  (PART s f (SUC k) = PART s f k +
     (if WAND (WSHR s k) 1 = 0 then 0 else f k))`;;

let PART_LE = prove
 (`!s f c k. (!i. f i <= c) ==> PART s f k <= k * c`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[PART; LE_0; MULT_CLAUSES] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN COND_CASES_TAC THEN
  ASM_ARITH_TAC);;

let UVAL_SAME = prove
 (`!S S' n x. 5 <= n /\ n <= 12 /\ (!p. p < 192 ==> S' p = S p)
              ==> !l u. UVAL S' n x u l = UVAL S n x u l`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN
  ASM_REWRITE_TAC[UVAL] THEN GEN_TAC THEN
  SUBGOAL_THEN `(S':num->num) (ITEM_AT n x h) = S (ITEM_AT n x h)`
   (fun th -> REWRITE_TAC[th]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ITEM_AT_LT]);;

let HOWMANY_SAME = prove
 (`!k S S' n x rs. 5 <= n /\ n <= 12 /\ (!p. p < 192 ==> S' p = S p)
                   ==> HOWMANY k S' n x rs = HOWMANY k S n x rs`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HOWMANY] THEN
  MP_TAC(SPECL [`S:num->num`; `S':num->num`; `n:num`; `x:num`] UVAL_SAME) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]));;

let RULES_SAME = prove
 (`!A B rs c. (!i. i < 200000 ==> B i = A i) /\ RULES_AT A c rs
              ==> RULES_AT B c rs`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[RULES_AT] THENL
   [ASM_MESON_TAC[]; GEN_TAC THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `c + LENGTH(h:num list) < 200000` THEN ARITH_TAC;
    MATCH_MP_TAC SUF_SAME THEN EXISTS_TAC `A:num->num` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* the rule tables are in the data *)

let RULED = new_definition
 `RULED (A:num->num) rs1 rs2 <=>
    RULES_AT A (A 160) rs1 /\ RULES_AT A (A 161) rs2 /\
    LENGTH rs1 <= 67 /\ LENGTH rs2 <= 67`;;

let RULED_SAME = prove
 (`!A B rs1 rs2. RULED A rs1 rs2 /\ (!i. i < 200000 ==> B i = A i)
                 ==> RULED B rs1 rs2`,
  REWRITE_TAC[RULED] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(B:num->num) 160 = A 160 /\ B 161 = A 161`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  ASM_MESON_TAC[RULES_SAME]);;

(* outlets and flows save on the stack at 345460 and 345446 only             *)

let FLOWFR = new_definition
 `FLOWFR A B <=> FRAME 204300 204313 345460 A B /\
                 B 345446 = (A:num->num) 345446`;;

let FLOWFR_REFL = prove
 (`!A. FLOWFR A A`,REWRITE_TAC[FLOWFR; FRAME_REFL]);;

let FLOWFR_TRANS = prove
 (`!A B C. FLOWFR A B /\ FLOWFR B C ==> FLOWFR A C`,
  REWRITE_TAC[FLOWFR] THEN MESON_TAC[FRAME_TRANS]);;

(* one call of outlets with the set saved on the stack *)

let OUTLETS_CALL = prove
 (`!A n e x rs c s.
     A 204500 = n /\ 5 <= n /\ n <= 12 /\ x < n /\ 210000 <= e /\
     e + 192 < 330000 /\ RULES_AT A c rs /\ LENGTH rs <= 67
     ==> WP (\(B,r). FLOWFR A B /\ B 345460 = s /\
                     B 204300 = HOWMANY 1 (\p. A (e + p)) n x rs /\
                     B 204301 = HOWMANY 0 (\p. A (e + p)) n x rs /\
                     NICE (B 204302))
            (cw_outlets (UPD A 345460 s) c e x)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `A1 = UPD A 345460 s` THEN
  SUBGOAL_THEN `!i. ~(i = 345460) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 345460 = s` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  MP_TAC(SPECL [`A1:num->num`; `n:num`; `e:num`; `x:num`;
    `rs:(num list)list`; `c:num`] OUTLETS_WP) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC RULES_SAME THEN EXISTS_TAC `A:num->num` THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC WP_MONO THEN
  FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  X_GEN_TAC `B:num->num` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[ARITH_EQ] THEN CONJ_TAC THENL
   [REWRITE_TAC[FLOWFR; FRAME] THEN ASM_SIMP_TAC[ARITH_EQ] THEN
    X_GEN_TAC `i:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(i = 204300) /\ ~(i = 204301) /\ ~(i = 204302) /\
                  ~(i = 345460)` (fun th -> ASM_SIMP_TAC[th]) THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC HOWMANY_SAME THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let FLOWS_66 = prove
 (`!A n e s rs1 rs2 S.
     A 204500 = n /\ 5 <= n /\ n <= 12 /\ 210000 <= e /\
     e + 192 < 330000 /\ RULED A rs1 rs2 /\ (\p. A (e + p)) = S
     ==> WP (\(B,f,r,sn,sp).
               FLOWFR A B /\ NICE sn /\ NICE sp /\
               f <= 1000 + 12 * 67 /\ r <= 12 * 67 /\
               f + PART s (\i. HOWMANY 0 S n i rs2) n =
                 1000 + PART s (\i. HOWMANY 0 S n i rs1) n /\
               r = PART s (\i. HOWMANY 1 S n i rs1) n)
            (cw_flows_66 e n (A,s,0,1000,0,0,0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef flows_defs "cw_flows_66"] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [RULED]) THEN
  SUBGOAL_THEN
   `!g i. i <= n
          ==> PART s (\i. HOWMANY g S n i rs1) i <= 12 * 67 /\
              PART s (\i. HOWMANY g S n i rs2) i <= 12 * 67`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC `i * 67` THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC PART_LE THEN GEN_TAC THEN REWRITE_TAC[] THEN
       ASM_MESON_TAC[HOWMANY_LE; LE_TRANS]; ASM_ARITH_TAC]); ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(B:num->num,s',i,f,r,sn,sp).
       s' = s /\ i <= n /\
       FLOWFR A B /\ NICE sn /\ NICE sp /\
       f + PART s (\i. HOWMANY 0 S n i rs2) i =
         1000 + PART s (\i. HOWMANY 0 S n i rs1) i /\
       r = PART s (\i. HOWMANY 1 S n i rs1) i`;
    `\(B:num->num,s':num,i,f:num,r:num,sn:num,sp:num). n - i:num`;
    `\(B,f,r,sn,sp).
       FLOWFR A B /\ NICE sn /\ NICE sp /\
       f <= 1000 + 12 * 67 /\ r <= 12 * 67 /\
       f + PART s (\i. HOWMANY 0 S n i rs2) n =
         1000 + PART s (\i. HOWMANY 0 S n i rs1) n /\
       r = PART s (\i. HOWMANY 1 S n i rs1) n`;
    `cw_flows_66_body e n`] ITER_WP) THEN
  ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[FLOWFR_REFL; LE_0; PART; NICE; ADD_CLAUSES; ARITH_EQ]] THEN
  REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `s':num`; `i:num`; `f:num`; `r:num`;
    `sn:num`; `sp:num`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[sdef flows_defs "cw_flows_66_body"] THEN
  SUBGOAL_THEN `f <= 1000 + 12 * 67 /\ r <= 12 * 67` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(fun th ->
      MP_TAC(MATCH_MP (SPECL [`0`; `i:num`] th) (ASSUME `i <= n:num`)) THEN
      MP_TAC(MATCH_MP (SPECL [`1`; `i:num`] th) (ASSUME `i <= n:num`))) THEN
    UNDISCH_TAC `r = PART s (\i. HOWMANY 1 S n i rs1) i` THEN
    UNDISCH_TAC `f + PART s (\i. HOWMANY 0 S n i rs2) i =
                 1000 + PART s (\i. HOWMANY 0 S n i rs1) i` THEN
    ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `r:num`)) THEN
  ASM_CASES_TAC `i:num = n` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[LT_REFL; WP; SUMP] THEN
    ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `i < n /\ i + 1 <= n /\ n - (i + 1) < n - i /\ WADD i 1 = i + 1`
  STRIP_ASSUME_TAC THENL
   [CONV_ASM W_CONV THEN UNDISCH_TAC `i <= n:num` THEN
    UNDISCH_TAC `~(i:num = n)` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ADD1; PART] THEN
  ASM_CASES_TAC `WAND (WSHR s i) 1 = 0` THENL
   [ASM_REWRITE_TAC[WP; SUMP; ADD_CLAUSES; GSYM ADD1; PART] THEN
    UNDISCH_TAC `i < n:num` THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[WP_OBIND] THEN
  SUBGOAL_THEN
   `!D. FLOWFR A D
        ==> D 204500 = n /\ RULED D rs1 rs2 /\ D 160 = A 160 /\
            D 161 = A 161 /\
            !k x rs. HOWMANY k (\p. D (e + p)) n x rs = HOWMANY k S n x rs`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[FLOWFR; FRAME] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `204500`) THEN ASM_REWRITE_TAC[ARITH];
      ALL_TAC] THEN
    SUBGOAL_THEN `!i'. i' < 200000 ==> (D:num->num) i' = A i'` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      UNDISCH_TAC `i' < 200000` THEN ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[RULED_SAME]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC HOWMANY_SAME THEN
    EXPAND_TAC "S" THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check
     (can (find_term ((=) `204313`)) o concl)) THEN
    UNDISCH_TAC `p < 192` THEN
    UNDISCH_TAC `210000 <= e` THEN UNDISCH_TAC `e + 192 < 330000` THEN
    ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `B:num->num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`B:num->num`; `n:num`; `e:num`; `i:num`;
    `rs1:(num list)list`; `(A:num->num) 160`; `s:num`] OUTLETS_CALL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[RULED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
  X_GEN_TAC `D:num->num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `FLOWFR A D` ASSUME_TAC THENL
   [ASM_MESON_TAC[FLOWFR_TRANS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_ASSUM(MP_TAC o SPEC `D:num->num`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `h0 = HOWMANY 0 S n i rs1` THEN
  ABBREV_TAC `h1 = HOWMANY 1 S n i rs1` THEN
  SUBGOAL_THEN `h0 <= 67 /\ h1 <= 67 /\ HOWMANY 0 S n i rs2 <= 67`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[HOWMANY_LE; LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `WADD r h1 = r + h1 /\ WADD f h0 = f + h0`
   (fun th -> REWRITE_TAC[th]) THENL
   [CONV_ASM W_CONV THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!sp'. NICE sp'
     ==> WP (SUMP (\(D',s',i',f',r',sn',sp'').
               s' = s /\ i' = i + 1 /\ FLOWFR A D' /\
               NICE sn' /\ NICE sp'' /\
               f' = (f + h0) - HOWMANY 0 S n i rs2 /\ r' = r + h1)
              (\y. F))
            (cw_flows_47 D s i (f + h0) (r + h1) sn sp' e)`
  ASSUME_TAC THENL
   [X_GEN_TAC `sq:num` THEN DISCH_TAC THEN
    REWRITE_TAC[sdef flows_defs "cw_flows_47"; WP_OBIND] THEN
    MP_TAC(SPECL [`D:num->num`; `n:num`; `e:num`; `i:num`;
      `rs2:(num list)list`; `(A:num->num) 161`; `s:num`] OUTLETS_CALL) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[RULED]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN WP_USE_TAC THEN
    X_GEN_TAC `E:num->num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `FLOWFR A E` ASSUME_TAC THENL
     [ASM_MESON_TAC[FLOWFR_TRANS]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    SUBGOAL_THEN `WSUB (f + h0) (HOWMANY 0 S n i rs2) =
                  (f + h0) - HOWMANY 0 S n i rs2` SUBST1_TAC THENL
     [MATCH_MP_TAC WSUB_SMALL THEN
      MP_TAC(ISPECL [`\i. HOWMANY 0 S n i rs2`; `s:num`; `SUC i`]
       (GENL [`f:num->num`; `s:num`; `k:num`] (ISPECL [`s:num`;
         `f:num->num`; `67`; `k:num`] PART_LE))) THEN
      REWRITE_TAC[PART] THEN ANTS_TAC THENL
       [ASM_MESON_TAC[HOWMANY_LE; LE_TRANS]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[WP; SUMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `WP (SUMP (\(D',s',i',f',r',sn',sp'').
               s' = s /\ i' = i + 1 /\ FLOWFR A D' /\
               NICE sn' /\ NICE sp'' /\
               f' = (f + h0) - HOWMANY 0 S n i rs2 /\ r' = r + h1)
              (\y. F))
       (if sp = 0
        then cw_flows_47 D s i (f + h0) (r + h1) sn (D 204302) e
        else cw_flows_47 D s i (f + h0) (r + h1) sn sp e)` ASSUME_TAC THENL
   [COND_CASES_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC WP_MONO THEN FIRST_X_ASSUM(fun th ->
    if is_wp(concl th) then EXISTS_TAC (rand(rator(concl th))) THEN
      CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC] else NO_TAC) THEN
  MATCH_MP_TAC sum_INDUCT THEN REWRITE_TAC[SUMP; FORALL_PAIR_THM] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[GSYM ADD1; PART] THEN
  REPEAT CONJ_TAC THENL
   [UNDISCH_TAC `i < n:num` THEN ARITH_TAC;
    ALL_TAC;
    UNDISCH_TAC `i < n:num` THEN ARITH_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(MATCH_MP (SPECL [`0`; `i + 1`] th) (ASSUME `i + 1 <= n`))) THEN
  ASM_REWRITE_TAC[GSYM ADD1; PART] THEN
  UNDISCH_TAC `f + PART s (\i. HOWMANY 0 S n i rs2) i =
               1000 + PART s (\i. HOWMANY 0 S n i rs1) i` THEN
  ARITH_TAC);;

let FLOWS_WP = prove
 (`!A n e s rs1 rs2 x30.
     A 204500 = n /\ 5 <= n /\ n <= 12 /\ 210000 <= e /\
     e + 192 < 330000 /\ RULED A rs1 rs2
     ==> WP (\(B,r).
               FRAME 204300 204313 345460 A B /\ NICE (B 204310) /\
               NICE (B 204311) /\ r < 200000 /\
               r + PART s (\i. HOWMANY 0 (\p. A (e + p)) n i rs2) n =
                 1000 + PART s (\i. HOWMANY 0 (\p. A (e + p)) n i rs1) n +
                        PART s (\i. HOWMANY 1 (\p. A (e + p)) n i rs1) n)
            (cw_flows A e s x30)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[sdef flows_defs "cw_flows"] THEN
  CONV_TAC(ONCE_DEPTH_CONV let_CONV) THEN
  ABBREV_TAC `A1 = UPD A 345446 x30` THEN
  SUBGOAL_THEN `!i. ~(i = 345446) ==> (A1:num->num) i = A i`
  ASSUME_TAC THENL [EXPAND_TAC "A1" THEN SIMP_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 345446 = x30` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN REWRITE_TAC[UPD]; ALL_TAC] THEN
  SUBGOAL_THEN `(A1:num->num) 204500 = n /\ RULED A1 rs1 rs2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[ARITH]; MATCH_MP_TAC RULED_SAME] THEN
    EXISTS_TAC `A:num->num` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x rs. HOWMANY k (\p. A (e + p)) n x rs =
             HOWMANY k (\p. (A1:num->num) (e + p)) n x rs`
   (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC HOWMANY_SAME THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC o check (fun th -> is_eq(concl th) &&
    rand(concl th) = `A1:num->num`)) THEN
  ABBREV_TAC `S = \p. (A1:num->num) (e + p)` THEN
  MP_TAC(SPECL [`A1:num->num`; `n:num`; `e:num`; `s:num`;
    `rs1:(num list)list`; `rs2:(num list)list`; `S:num->num`] FLOWS_66) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[WP_OBIND]] THEN
  DISCH_THEN WP_USE_TAC THEN
  MAP_EVERY X_GEN_TAC [`B:num->num`; `f:num`; `r:num`; `sn:num`; `sp:num`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [FLOWFR]) THEN
  FIRST_X_ASSUM(ASSUME_TAC o SYM o check (fun th ->
    is_eq(concl th) && lhand(concl th) = `r:num`)) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[UPD; ARITH_EQ; WP] THEN
  SUBGOAL_THEN `WADD f r = f + r` SUBST1_TAC THENL
   [CONV_ASM W_CONV THEN UNDISCH_TAC `f <= 1000 + 12 * 67` THEN
    UNDISCH_TAC `r <= 12 * 67` THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC FRAME_TRANS THEN EXISTS_TAC `A1:num->num` THEN CONJ_TAC THENL
     [REWRITE_TAC[FRAME] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN POP_ASSUM MP_TAC THEN
      TRY(POP_ASSUM MP_TAC) THEN ARITH_TAC;
      REWRITE_TAC[FRAME] THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(i = 204310) /\ ~(i = 204311) /\ ~(i = 204312)`
       (fun th -> REWRITE_TAC[th]) THENL
       [POP_ASSUM MP_TAC THEN ARITH_TAC;
        FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [FRAME]) THEN
        FIRST_X_ASSUM ACCEPT_TAC]];
    UNDISCH_TAC `f <= 1000 + 12 * 67` THEN
    UNDISCH_TAC `r <= 12 * 67` THEN ARITH_TAC;
    UNDISCH_TAC `f + PART s (\i. HOWMANY 0 S n i rs2) n =
                 1000 + PART s (\i. HOWMANY 0 S n i rs1) n` THEN
    ARITH_TAC]);;

type_invention_error := false;;
