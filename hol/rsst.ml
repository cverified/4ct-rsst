(* ========================================================================= *)
(* The proof of the four colour theorem by Robertson, Sanders, Seymour and   *)
(* Thomas (JCTB 70 (1997) 2-44): definitions and statements.  Numbers like   *)
(* (3.7) are those of the paper.                                             *)
(*                                                                           *)
(* A plane graph is a finite simple graph with for each vertex its           *)
(* neighbours in cyclic (clockwise) order; that it is plane is Euler's       *)
(* formula.  A drawing in the paper can have parallel edges, but a           *)
(* 4-colouring does not see them, and the triangulations that matter have    *)
(* none.  A free completion of a good configuration is given by its rows of  *)
(* neighbours in the file of the paper, as allowed after (3.6).              *)
(*                                                                           *)
(* UNPROVED makes a theorem without a proof and adds it to rsst_unproved.    *)
(* ========================================================================= *)

needs "Library/rstc.ml";;
needs "Library/isum.ml";;

(* {t | p} binds all variables that t and p share, also a graph; the types   *)
(* then come out too general, so that is an error here.                      *)

type_invention_error := true;;

let rsst_unproved = ref ([]:(string * thm) list);;

let UNPROVED name tm =
  let th = mk_thm([],tm) in
  rsst_unproved := (name,th) ::
    filter (fun (n,_) -> n <> name) !rsst_unproved; th;;

(* ------------------------------------------------------------------------- *)
(* Plane graphs: the vertices, the adjacency, and NEXT G u v, the neighbour  *)
(* of u after v.  A dart (u,v) is an edge with a direction.  FACE goes from  *)
(* a dart to the next one along the region beside it; a region is the set of *)
(* its darts.                                                                *)
(* ------------------------------------------------------------------------- *)

let VERT = new_definition
 `VERT (G:(A->bool)#(A->A->bool)#(A->A->A)) = FST G`;;
let ADJ = new_definition
 `ADJ (G:(A->bool)#(A->A->bool)#(A->A->A)) = FST (SND G)`;;
let NEXT = new_definition
 `NEXT (G:(A->bool)#(A->A->bool)#(A->A->A)) = SND (SND G)`;;

let FPOW = define
 `(FPOW (f:B->B) 0 x = x) /\ (FPOW f (SUC k) x = f (FPOW f k x))`;;

let DARTS = new_definition
 `DARTS (G:(A->bool)#(A->A->bool)#(A->A->A)) = {(u,v) | ADJ G u v}`;;

let ROTATION = new_definition
 `ROTATION (G:(A->bool)#(A->A->bool)#(A->A->A)) <=>
    FINITE (VERT G) /\
    (!u v. ADJ G u v ==> u IN VERT G /\ v IN VERT G /\ ~(u = v) /\
                         ADJ G v u /\ ADJ G u (NEXT G u v)) /\
    (!u v w. ADJ G u v /\ ADJ G u w ==> ?k. FPOW (NEXT G u) k v = w)`;;

let FACE = new_definition
 `FACE (G:(A->bool)#(A->A->bool)#(A->A->A)) d =
    (SND d,NEXT G (SND d) (FST d))`;;

let REGION = new_definition
 `REGION (G:(A->bool)#(A->A->bool)#(A->A->A)) d =
    {FPOW (FACE G) k d | k | k IN (:num)}`;;

let REGIONS = new_definition
 `REGIONS (G:(A->bool)#(A->A->bool)#(A->A->A)) =
    {REGION G d | d | d IN DARTS G}`;;

let COMPONENTS = new_definition
 `COMPONENTS (G:(A->bool)#(A->A->bool)#(A->A->A)) =
    {{v | RTC (ADJ G) u v} | u | u IN VERT G}`;;

let ISOLATED = new_definition
 `ISOLATED (G:(A->bool)#(A->A->bool)#(A->A->A)) =
    {u | u IN VERT G /\ !v. ~ADJ G u v}`;;

(* Euler's formula for every component: V - E + F = 2 (the one region of an  *)
(* isolated vertex has no darts); there are two darts per edge               *)

let PLANE = new_definition
 `PLANE (G:(A->bool)#(A->A->bool)#(A->A->A)) <=>
    ROTATION G /\
    2 * (CARD (VERT G) + CARD (REGIONS G) + CARD (ISOLATED G)) =
    CARD (DARTS G) + 4 * CARD (COMPONENTS G)`;;

let CONNECTED = new_definition
 `CONNECTED (G:(A->bool)#(A->A->bool)#(A->A->A)) <=>
    CARD (COMPONENTS G) = 1`;;

let DEG = new_definition
 `DEG (G:(A->bool)#(A->A->bool)#(A->A->A)) u = CARD {v | ADJ G u v}`;;

(* the induced subgraph on the vertices in W, drawn the same way *)

let SUB = new_definition
 `SUB (G:(A->bool)#(A->A->bool)#(A->A->A)) W =
    ((VERT G INTER W),
     (\u v. ADJ G u v /\ u IN W /\ v IN W),
     (\u v. FPOW (NEXT G u)
              (SUC (minimal k. FPOW (NEXT G u) (SUC k) v IN W)) v))`;;

(* a region with the three darts (u,v), (v,w), (w,u) *)

let TRI = new_definition
 `TRI (G:(A->bool)#(A->A->bool)#(A->A->A)) u v w <=>
    ADJ G u v /\ ADJ G v w /\ ADJ G w u /\
    NEXT G v u = w /\ NEXT G w v = u /\ NEXT G u w = v`;;

let TRIANGULATION = new_definition
 `TRIANGULATION (G:(A->bool)#(A->A->bool)#(A->A->A)) <=>
    PLANE G /\ CONNECTED G /\ ~(DARTS G = {}) /\
    !r. r IN REGIONS G ==> CARD r = 3`;;

(* out is the infinite region *)

let NEAR_TRIANGULATION = new_definition
 `NEAR_TRIANGULATION (G:(A->bool)#(A->A->bool)#(A->A->A)) out <=>
    PLANE G /\ CONNECTED G /\ out IN REGIONS G /\
    !r. r IN REGIONS G /\ ~(r = out) ==> CARD r = 3`;;

(* ------------------------------------------------------------------------- *)
(* Colourings and minimal counterexamples.                                   *)
(* ------------------------------------------------------------------------- *)

let COLOURING = new_definition
 `COLOURING (G:(A->bool)#(A->A->bool)#(A->A->A)) c <=>
    (!v. v IN VERT G ==> c v < 4) /\
    (!u v. ADJ G u v ==> ~(c u = c v))`;;

let COLOURABLE = new_definition
 `COLOURABLE (G:(A->bool)#(A->A->bool)#(A->A->A)) <=> ?c. COLOURING G c`;;

(* twice |V| + |E| *)

let SIZE = new_definition
 `SIZE (G:(A->bool)#(A->A->bool)#(A->A->A)) =
    2 * CARD (VERT G) + CARD (DARTS G)`;;

let MINIMAL_COUNTEREXAMPLE = new_definition
 `MINIMAL_COUNTEREXAMPLE (G:(A->bool)#(A->A->bool)#(A->A->A)) <=>
    PLANE G /\ ~COLOURABLE G /\
    !H:(A->bool)#(A->A->bool)#(A->A->A).
      PLANE H /\ SIZE H < SIZE G ==> COLOURABLE H`;;

(* ------------------------------------------------------------------------- *)
(* Circuits, the two discs that they bound, internally 6-connected.  SIDE is *)
(* the disc with the dart d, as the darts of its regions: from region to     *)
(* region without crossing the circuit.                                      *)
(* ------------------------------------------------------------------------- *)

let SUCC = new_definition
 `SUCC (c:A list) i = EL ((i + 1) MOD LENGTH c) c`;;

let CIRCUIT = new_definition
 `CIRCUIT (G:(A->bool)#(A->A->bool)#(A->A->A)) c <=>
    3 <= LENGTH c /\ PAIRWISE (\x y. ~(x = y)) c /\
    !i. i < LENGTH c ==> ADJ G (EL i c) (SUCC c i)`;;

let ON_CIRCUIT = new_definition
 `ON_CIRCUIT (c:A list) d <=>
    ?i. i < LENGTH c /\
        (d = (EL i c,SUCC c i) \/ d = (SUCC c i,EL i c))`;;

let SIDE = new_definition
 `SIDE (G:(A->bool)#(A->A->bool)#(A->A->A)) c =
    RTC (\d e. e = FACE G d \/
               ~ON_CIRCUIT c d /\ e = (SND d,FST d))`;;

let INSIDE = new_definition
 `INSIDE (G:(A->bool)#(A->A->bool)#(A->A->A)) c d =
    {v | ~MEM v c /\ ?w. ADJ G v w /\ SIDE G c d (v,w)}`;;

let SHORT_CIRCUIT = new_definition
 `SHORT_CIRCUIT (G:(A->bool)#(A->A->bool)#(A->A->A)) c <=>
    CIRCUIT G c /\ LENGTH c <= 5 /\
    !d. d = (EL 0 c,EL 1 c) \/ d = (EL 1 c,EL 0 c)
        ==> ~(INSIDE G c d = {}) /\
            (LENGTH c = 5 ==> 2 <= CARD (INSIDE G c d))`;;

let INTERNALLY_6_CONNECTED = new_definition
 `INTERNALLY_6_CONNECTED (G:(A->bool)#(A->A->bool)#(A->A->A)) <=>
    TRIANGULATION G /\ ~(?c. SHORT_CIRCUIT G c)`;;

(* ------------------------------------------------------------------------- *)
(* The good configurations.  C = (r,X,rows) is the free completion of a      *)
(* configuration K: the vertices are 1, ..., n (n rows), the ring 1, ..., r  *)
(* and those of K the others, row i has the neighbours of i in clockwise     *)
(* order (for i in the ring from i + 1 to i - 1), and X is the contract.     *)
(* ------------------------------------------------------------------------- *)

let RING_SIZE = new_definition
 `RING_SIZE (C:num#(num#num)list#(num list)list) = FST C`;;
let THICK = new_definition
 `THICK (C:num#(num#num)list#(num list)list) = FST (SND C)`;;
let ROWS = new_definition
 `ROWS (C:num#(num#num)list#(num list)list) = SND (SND C)`;;
let ROW = new_definition
 `ROW C i = if 1 <= i /\ i <= LENGTH (ROWS C) then EL (i - 1) (ROWS C)
            else []`;;

let NEXT_FROM = define
 `(NEXT_FROM (h:A) [] x = h) /\
  (NEXT_FROM h (CONS y t) x =
     if y = x then if t = [] then h else HD t else NEXT_FROM h t x)`;;

let NEXT_IN = new_definition
 `NEXT_IN (l:A list) x = NEXT_FROM (HD l) l x`;;

let FREE = new_definition
 `FREE C = ({i | 1 <= i /\ i <= LENGTH (ROWS C)},
            (\i j. MEM j (ROW C i)),
            (\i j. NEXT_IN (ROW C i) j))`;;

let RING = new_definition `RING C = {i | 1 <= i /\ i <= RING_SIZE C}`;;
let INNER = new_definition
 `INNER C = {i | RING_SIZE C < i /\ i <= LENGTH (ROWS C)}`;;

(* the edges of the ring, numbered from 0, and the infinite region *)

let RING_NEXT = new_definition
 `RING_NEXT C i = if i + 1 = RING_SIZE C then 1 else i + 2`;;
let OUTER = new_definition `OUTER C = REGION (FREE C) (1,2)`;;

(* C appears in G by the map f of the vertices of K: K is an induced         *)
(* subgraph, its finite regions are regions of G (all with the same or all   *)
(* with the opposite orientation) and the degrees are right                  *)

let APPEARS = new_definition
 `APPEARS C (G:(A->bool)#(A->A->bool)#(A->A->A)) f <=>
    (!u v. u IN INNER C /\ v IN INNER C /\ f u = f v ==> u = v) /\
    (!u. u IN INNER C
         ==> f u IN VERT G /\ DEG G (f u) = LENGTH (ROW C u)) /\
    (!u v. u IN INNER C /\ v IN INNER C
           ==> (ADJ (FREE C) u v <=> ADJ G (f u) (f v))) /\
    ((!u v w. u IN INNER C /\ v IN INNER C /\ w IN INNER C /\
              TRI (FREE C) u v w ==> TRI G (f u) (f v) (f w)) \/
     (!u v w. u IN INNER C /\ v IN INNER C /\ w IN INNER C /\
              TRI (FREE C) u v w ==> TRI G (f w) (f v) (f u)))`;;

(* ------------------------------------------------------------------------- *)
(* The data: the 633 configurations and the discharging rules.               *)
(* ------------------------------------------------------------------------- *)

let rsst_lines file =
  let ic = open_in file in
  let rec go acc =
    match (try Some (input_line ic) with End_of_file -> None) with
      None -> close_in ic; List.rev acc
    | Some l ->
        let l = String.map (fun c -> if c = '\t' || c = '\r' then ' '
                                     else c) l in
        go (filter ((<>) "") (String.split_on_char ' ' l) :: acc) in
  go [];;

let rsst_num s = mk_small_numeral (int_of_string s);;

let rsst_configurations =
  let conf name = function
      (n::r::_)::(_::ends)::rest ->
        let rows,_ = chop_list (int_of_string n) rest in
        let rec pairs = function
            a::b::t -> mk_pair(rsst_num a,rsst_num b) :: pairs t
          | _ -> [] in
        mk_pair(rsst_num r,
          mk_pair(mk_list(pairs ends,`:num#num`),
            mk_list(map (function (_::_::nbs) ->
                             mk_list(map rsst_num nbs,`:num`)
                           | _ -> failwith "rsst_configurations") rows,
                    `:num list`)))
    | _ -> failwith ("rsst_configurations: " ^ name) in
  let rec blocks cur = function
      [] -> if cur = [] then [] else [List.rev cur]
    | []::t -> if cur = [] then blocks [] t
               else List.rev cur :: blocks [] t
    | l::t -> blocks (l::cur) t in
  map (function ([name]::rest) -> conf name rest
              | _ -> failwith "rsst_configurations")
      (blocks [] (rsst_lines "../rsst/reduce/unavoidable.conf"));;

if length rsst_configurations <> 633 then failwith "not 633";;

let GOOD = new_definition
 (mk_eq(`GOOD:(num#(num#num)list#(num list)list)list`,
        mk_list(rsst_configurations,`:num#(num#num)list#(num list)list`)));;

(* A rule (m,l): m says that it is the mirror image, and (i,lo,hi) in l that *)
(* the degree of v_i is between lo and hi, where 12 is no upper bound.  This *)
(* is the form of the second paper (arXiv:1401.6485): the 32 rules of the    *)
(* paper with their mirror images, all of value 1.                           *)

let rsst_rules =
  let digit c = Char.code c - 48 in
  let bound k = if k = 9 then 12 else k in
  let item i s =
    let n = mk_small_numeral in
    mk_pair(n i,mk_pair(n (digit s.[0]),
      n (bound (digit s.[String.length s - 1])))) in
  let ty = `:num#num#num` in
  let rec items = function
      i::s::t -> item (int_of_string i) s :: items t
    | _ -> [] in
  let mk m l = mk_pair(m,mk_list(l,ty)) in
  let rec go k last = function
      [] -> []
    | (n::rest)::t when int_of_string n = k + 1 ->
        if rest = ["invert"] then mk `T` last :: go (k + 1) last t else
        let first = [item 0 (el 0 rest); item 1 (el 1 rest)] in
        (match t with
           l::t' when length l mod 2 = 0 && el 1 l <> "invert" &&
                      int_of_string (hd l) <> k + 2 ->
             let all = first @ items l in
             mk `F` all :: go (k + 1) all t'
         | _ -> mk `F` first :: go (k + 1) first t)
    | _ -> failwith "rsst_rules" in
  go 0 [] (filter (fun l -> l <> [] && (hd l).[0] <> '#')
             (rsst_lines "../rsst/discharge/rules"));;

if length rsst_rules <> 67 then failwith "not 67";;

(* verify.ml has another theorem with the name FILTER *)

let LIST_FILTER = FILTER;;

let RULES = new_definition
 (mk_eq(`RULES:(bool#(num#num#num)list)list`,
        mk_list(rsst_rules,`:bool#(num#num#num)list`)));;

(* ------------------------------------------------------------------------- *)
(* Tri-colourings, here maps on pairs of vertices.  X is a set of edges, out *)
(* the infinite region ({} for a triangulation).                             *)
(* ------------------------------------------------------------------------- *)

let COLOUR = new_definition
 `COLOUR (x:int) <=> x = -- &1 \/ x = &0 \/ x = &1`;;

let TRICOLOURING_MODULO = new_definition
 `TRICOLOURING_MODULO (G:(A->bool)#(A->A->bool)#(A->A->A)) out X k <=>
    (!u v. ADJ G u v ==> k u v = k v u) /\
    (!u v. ADJ G u v /\ ~X u v ==> COLOUR (k u v)) /\
    (!u v w. TRI G u v w /\ ~((u,v) IN out)
             ==> (~X u v /\ ~X v w /\ ~X w u
                  ==> ~(k u v = k v w) /\ ~(k v w = k w u) /\
                      ~(k w u = k u v)) /\
                 (X u v ==> k v w = k w u))`;;

let TRICOLOURING = new_definition
 `TRICOLOURING (G:(A->bool)#(A->A->bool)#(A->A->A)) out =
    TRICOLOURING_MODULO G out (\u v. F)`;;

let SPARSE = new_definition
 `SPARSE (G:(A->bool)#(A->A->bool)#(A->A->A)) out X <=>
    (!u v. X u v ==> ADJ G u v /\ X v u /\ ~((u,v) IN out)) /\
    (!u v w. TRI G u v w /\ X u v ==> ~X v w /\ ~X w u)`;;

(* the number of edges of the circuit c that are not in X *)

let EDGES_OFF = new_definition
 `EDGES_OFF X (c:A list) =
    CARD {i | i < LENGTH c /\ ~X (EL i c) (SUCC c i)}`;;

(* ------------------------------------------------------------------------- *)
(* Edge-colourings of a circuit with edges 0, ..., r - 1; consistent sets.   *)
(* A signed match ((i,j),s) has i < j.                                       *)
(* ------------------------------------------------------------------------- *)

let RING_COLOURINGS = new_definition
 `RING_COLOURINGS r =
    {c:num->int | !i. if i < r then COLOUR (c i) else c i = &0}`;;

let SIGNED_MATCHING = new_definition
 `SIGNED_MATCHING r (M:(num#num)#bool->bool) <=>
    (!i j s. ((i,j),s) IN M ==> i < j /\ j < r) /\
    (!i j s i' j' s'.
        ((i,j),s) IN M /\ ((i',j'),s') IN M /\ ~(((i,j),s) = ((i',j'),s'))
        ==> ~(i = i') /\ ~(i = j') /\ ~(j = i') /\ ~(j = j') /\
            ~(i < i' /\ i' < j /\ j < j'))`;;

let FITS = new_definition
 `FITS r x (c:num->int) (M:(num#num)#bool->bool) <=>
    (!i. i < r ==> (~(c i = x) <=>
                    ?j s. ((i,j),s) IN M \/ ((j,i),s) IN M)) /\
    (!i j s. ((i,j),s) IN M ==> (c i = c j <=> s))`;;

let CONSISTENT = new_definition
 `CONSISTENT r C <=>
    C SUBSET RING_COLOURINGS r /\
    !c x. c IN C /\ COLOUR x
          ==> ?M. SIGNED_MATCHING r M /\ FITS r x c M /\
                  !c'. c' IN RING_COLOURINGS r /\ FITS r x c' M
                       ==> c' IN C`;;

let MAX_CONSISTENT = new_definition
 `MAX_CONSISTENT r S = UNIONS {C | CONSISTENT r C /\ C SUBSET S}`;;

(* the restrictions to the ring of the tri-colourings modulo X *)

let RESTRICTIONS = new_definition
 `RESTRICTIONS C X =
    {c | c IN RING_COLOURINGS (RING_SIZE C) /\
         ?k. TRICOLOURING_MODULO (FREE C) (OUTER C) X k /\
             !i. i < RING_SIZE C ==> c i = k (i + 1) (RING_NEXT C i)}`;;

let CRITICAL = new_definition     (* C' in the paper *)
 `CRITICAL C =
    MAX_CONSISTENT (RING_SIZE C)
      (RING_COLOURINGS (RING_SIZE C) DIFF RESTRICTIONS C (\u v. F))`;;

let D_REDUCIBLE = new_definition
 `D_REDUCIBLE C <=> CRITICAL C = {}`;;

let EDGE_SET = new_definition
 `EDGE_SET X = \u v:num. MEM (u,v) X \/ MEM (v,u) X`;;

let CONTRACT = new_definition
 `CONTRACT C X <=>
    ~(X = []) /\ SPARSE (FREE C) (OUTER C) (EDGE_SET X) /\
    CRITICAL C INTER RESTRICTIONS C (EDGE_SET X) = {}`;;

(* ------------------------------------------------------------------------- *)
(* Projections of a free completion into G, extending f; both orientations.  *)
(* ------------------------------------------------------------------------- *)

let TRIANGLE = new_definition
 `TRIANGLE (G:(A->bool)#(A->A->bool)#(A->A->A)) out u v w <=>
    TRI G u v w /\ ~((u,v) IN out) \/ TRI G w v u /\ ~((w,v) IN out)`;;

let PROJECTION = new_definition
 `PROJECTION C (G:(A->bool)#(A->A->bool)#(A->A->A)) f g <=>
    (!u. u IN INNER C ==> g u = f u) /\
    (!u. u IN VERT (FREE C) ==> g u IN VERT G) /\
    (!u v. ADJ (FREE C) u v ==> ADJ G (g u) (g v)) /\
    (!u v. u IN VERT (FREE C) /\ v IN INNER C /\ g u = g v ==> u = v) /\
    (!u v u' v'. ADJ (FREE C) u v /\ ADJ (FREE C) u' v' /\ u IN INNER C /\
                 g u = g u' /\ g v = g v' ==> u = u' /\ v = v') /\
    (!u v w. TRIANGLE (FREE C) (OUTER C) u v w
             ==> TRIANGLE G {} (g u) (g v) (g w)) /\
    (!x y z. TRIANGLE G {} x y z /\
             (x IN IMAGE f (INNER C) \/ y IN IMAGE f (INNER C) \/
              z IN IMAGE f (INNER C))
             ==> ?u v w. TRIANGLE (FREE C) (OUTER C) u v w /\
                         x = g u /\ y = g v /\ z = g w)`;;

(* the darts e 0, ..., e (r - 1) are the boundary walk of out, either way *)

let WRAPS = new_definition
 `WRAPS r e (H:(A->bool)#(A->A->bool)#(A->A->A)) out <=>
    CARD out = r /\
    ((!i. i < r ==> e i IN out /\ FACE H (e i) = e ((i + 1) MOD r)) \/
     (!i. i < r ==> (SND (e i),FST (e i)) IN out /\
                    FACE H (SND (e ((i + 1) MOD r)),FST (e ((i + 1) MOD r)))
                    = (SND (e i),FST (e i))))`;;

let LIFTS = new_definition
 `LIFTS r e (H:(A->bool)#(A->A->bool)#(A->A->A)) out =
    {c | c IN RING_COLOURINGS r /\
         ?k. TRICOLOURING H out k /\
             !i. i < r ==> c i = k (FST (e i)) (SND (e i))}`;;

let TRIAD = new_definition
 `TRIAD C X v <=>
    v IN INNER C /\
    3 <= CARD {u | ADJ (FREE C) v u /\ ?w. X u w} /\
    (LENGTH (ROW C v) = 5
     ==> ?u w. X u w /\ ~TRIANGLE (FREE C) (OUTER C) u w v)`;;

(* ------------------------------------------------------------------------- *)
(* Discharging, directly in the triangulation as after (6.5).  TURN is the   *)
(* function T of the second paper, V_SEQ its vertices v_0, ..., v_16.        *)
(* ------------------------------------------------------------------------- *)

let PREV = new_definition
 `PREV (G:(A->bool)#(A->A->bool)#(A->A->A)) u v =
    @w. ADJ G u w /\ NEXT G u w = v`;;

let TURN = new_definition
 `TURN m (G:(A->bool)#(A->A->bool)#(A->A->A)) =
    if m then PREV G else NEXT G`;;

let V_SEQ = new_definition
 `V_SEQ (f:A->A->A) s t =
    let v2 = f s t and v3 = f t s in
    let v4 = f s v2 and v5 = f v3 s and v6 = f v2 t and v7 = f t v3 in
    let v8 = f v4 v2 and v9 = f v3 v5 and v12 = f s v4 in
    let v10 = f v8 v2 and v11 = f v3 v9 and v13 = f s v12 and
        v14 = f v5 s and v15 = f v6 t in
    let v16 = f v15 t in
    [s;t;v2;v3;v4;v5;v6;v7;v8;v9;v10;v11;v12;v13;v14;v15;v16]`;;

let OBEYS = new_definition
 `OBEYS (G:(A->bool)#(A->A->bool)#(A->A->A)) rule s t <=>
    !i lo hi. MEM (i,lo,hi) (SND rule)
              ==> let d = DEG G (EL i (V_SEQ (TURN (FST rule) G) s t)) in
                  lo <= d /\ (hi = 12 \/ d <= hi)`;;

(* what goes from s to t *)

let FLOW = new_definition
 `FLOW (G:(A->bool)#(A->A->bool)#(A->A->A)) s t =
    LENGTH (FILTER (\rule. OBEYS G rule s t) RULES)`;;

let CHARGE = new_definition       (* N_P in the paper *)
 `CHARGE (G:(A->bool)#(A->A->bool)#(A->A->A)) w =
    &10 * (&6 - &(DEG G w)) +
    isum {v | ADJ G w v} (\v. &(FLOW G v w) - &(FLOW G w v))`;;

type_invention_error := false;;
