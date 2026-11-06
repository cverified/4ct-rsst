(* ========================================================================= *)
(* The Flyspeck-Tame computation of the AFP (Bauer and Nipkow: the           *)
(* enumeration of tame plane graphs and its comparison with the archives)   *)
(* as a benchmark for NATIVE_CONV: the code equations that Isabelle's code  *)
(* generator uses (tame/code_thms.txt, exported from the theories without   *)
(* computing anything) transcribed into HOL Light.  Only the performance    *)
(* matters here: the constants are declared and their equations "proved"    *)
(* by CHEAT_TAC (tame_def).                                                 *)
(*                                                                           *)
(* Transcription: Isabelle's nat (implemented by integer) is num, with the  *)
(* built-in arithmetic of NATIVE_CONV; equal_class.equal is =; case on      *)
(* lists and options are the case constants case_list and case_option       *)
(* (compiled to lazy matches), case on pairs a paired lambda or let; the    *)
(* list functions of HOL Light whose equations are those of Isabelle are    *)
(* used for map, filter, append and hd (MAP, FILTER, APPEND, HD); the other *)
(* list functions have their Isabelle equations (rev is irev, as rev, enum  *)
(* and minimal are taken in HOL Light: irev, ienum, iminimal); IArray is a  *)
(* list (sub is nth: the tables are 9 x 9).                                 *)
(* ========================================================================= *)

needs "native.ml";;

(* a group of equations, the new names in them parsed as variables (their  *)
(* types by type inference): declare those constants, put them in place of  *)
(* the variables and assume the equations                                   *)

let tame_all = ref ([] : thm list);;

let tame_def tm =
  let heads = setify (map (fun c ->
    fst (strip_comb (lhs (snd (strip_forall c))))) (conjuncts tm)) in
  let sub = map (fun h ->
    let name,ty = dest_var h in
    let tvs = tyvars ty in
    let gen = map (fun i -> mk_vartype (String.make 1 (Char.chr (65 + i))))
                (0--(length tvs - 1)) in
    new_constant(name,type_subst (zip gen tvs) ty);
    mk_mconst(name,ty),h) heads in
  let th = prove(vsubst sub tm,CHEAT_TAC) in
  tame_all := th :: !tame_all; th;;

(* ------------------------------------------------------------------------- *)
(* Types.                                                                    *)
(* ------------------------------------------------------------------------- *)

let facetype_INDUCT,facetype_RECURSION = define_type
 "facetype = Final | Nonfinal";;

let face_INDUCT,face_RECURSION = define_type
 "face = Face (num list) facetype";;

let graph_INDUCT,graph_RECURSION = define_type
 "graph = Graph (face list) num ((face list) list) (num list)";;

let trie_INDUCT,trie_RECURSION = define_type
 "trie = Trie (B option) ((A # trie) list)";;

let iarray_INDUCT,iarray_RECURSION = define_type
 "iarray = IArray (A list)";;

let case_list = define
 `(case_list (f1:B) f2 [] = f1) /\
  (case_list f1 f2 (CONS (x:A) xs) = (f2 x xs :B))`;;

let case_option = define
 `(case_option (f1:B) f2 NONE = f1) /\
  (case_option f1 f2 (SOME (x:A)) = (f2 x :B))`;;

(* ------------------------------------------------------------------------- *)
(* Lists, options, numbers.                                                  *)
(* ------------------------------------------------------------------------- *)

let tame_fold = tame_def
 `(fold f [] s = s) /\ (fold f (CONS x xs) s = fold f xs (f x s))`;;

let tame_foldl = tame_def
 `(foldl f a [] = a) /\ (foldl f a (CONS x xs) = foldl f (f a x) xs)`;;

let tame_foldr = tame_def
 `(foldr f [] = I) /\ (foldr f (CONS x xs) = f x o foldr f xs)`;;

let tame_irev = tame_def `irev xs = fold CONS xs []`;;

let tame_concat = tame_def `concat xss = foldr APPEND xss []`;;

let tame_tl = tame_def `(tl [] = []) /\ (tl (CONS x xs) = xs)`;;

let tame_null = tame_def `(null [] <=> T) /\ (null (CONS x xs) <=> F)`;;

let tame_last = tame_def
 `last (CONS x xs) = if null xs then x else last xs`;;

let tame_member = tame_def
 `(member [] y <=> F) /\ (member (CONS x xs) y <=> x = y \/ member xs y)`;;

let tame_distinct = tame_def
 `(distinct [] <=> T) /\
  (distinct (CONS x xs) <=> ~member xs x /\ distinct xs)`;;

let tame_remdups = tame_def
 `(remdups [] = []) /\
  (remdups (CONS x xs) =
     if member xs x then remdups xs else CONS x (remdups xs))`;;

let tame_remove1 = tame_def
 `(remove1 x [] = []) /\
  (remove1 x (CONS y xs) = if x = y then xs else CONS y (remove1 x xs))`;;

let tame_replicate = tame_def
 `replicate n x = if n = 0 then [] else CONS x (replicate (n - 1) x)`;;

let tame_funpow = tame_def
 `funpow n f = if n = 0 then I else f o funpow (n - 1) f`;;

let tame_rotate1 = tame_def
 `(rotate1 [] = []) /\ (rotate1 (CONS x xs) = APPEND xs [x])`;;

let tame_rotate = tame_def `rotate n = funpow n rotate1`;;

let tame_nth = tame_def
 `nth (CONS x xs) n = if n = 0 then x else nth xs (n - 1)`;;

let tame_list_update = tame_def
 `(list_update [] i y = []) /\
  (list_update (CONS x xs) i y =
     if i = 0 then CONS y xs else CONS x (list_update xs (i - 1) y))`;;

let tame_upt = tame_def
 `upt i j = if i < j then CONS i (upt (SUC i) j) else []`;;

let tame_list_all = tame_def
 `(list_all p [] <=> T) /\
  (list_all p (CONS x xs) <=> p x /\ list_all p xs)`;;

let tame_list_ex = tame_def
 `(list_ex p [] <=> F) /\ (list_ex p (CONS x xs) <=> p x \/ list_ex p xs)`;;

let tame_maps = tame_def
 `(maps f [] = []) /\ (maps f (CONS x xs) = APPEND (f x) (maps f xs))`;;

let tame_map_filter = tame_def
 `(map_filter f [] = []) /\
  (map_filter f (CONS x xs) =
     case_option (map_filter f xs) (\y. CONS y (map_filter f xs)) (f x))`;;

let tame_length_tailrec = tame_def
 `(length_tailrec [] n = n) /\
  (length_tailrec (CONS x xs) n = length_tailrec xs (SUC n))`;;

let tame_length = tame_def `length xs = length_tailrec xs 0`;;

let tame_zip = tame_def
 `(zip [] ys = []) /\ (zip xs [] = []) /\
  (zip (CONS x xs) (CONS y ys) = CONS (x,y) (zip xs ys))`;;

let tame_min_list = tame_def
 `min_list (CONS x xs) = if null xs then x else MIN x (min_list xs)`;;

let tame_the = tame_def `the (SOME x) = x`;;

let tame_map_of = tame_def
 `(map_of [] k = NONE) /\
  (map_of (CONS (l,v) ps) k = if l = k then SOME v else map_of ps k)`;;

let tame_update_with_aux = tame_def
 `(update_with_aux v k f [] = [k,f v]) /\
  (update_with_aux v k f (CONS p ps) =
     if FST p = k then CONS (k,f (SND p)) ps
     else CONS p (update_with_aux v k f ps))`;;

let tame_all_interval = tame_def
 `all_interval p a b <=>
    (a < b ==> p a /\ all_interval p (a + 1) b) /\ (a = b ==> p a)`;;

let tame_qsort = tame_def
 `(qsort le [] = []) /\
  (qsort le (CONS x xs) =
     APPEND (qsort le (FILTER (\y. ~le x y) xs))
       (APPEND [x] (qsort le (FILTER (le x) xs))))`;;

let tame_splitAtRec = tame_def
 `(splitAtRec c bs [] = bs,[]) /\
  (splitAtRec c bs (CONS a xs) =
     if a = c then bs,xs else splitAtRec c (APPEND bs [a]) xs)`;;

let tame_splitAt = tame_def `splitAt c xs = splitAtRec c [] xs`;;

let tame_between = tame_def
 `between vs ram1 ram2 =
    let (pre1,post1) = splitAt ram1 vs in
    if member post1 ram2
    then let (pre2,post2) = splitAt ram2 post1 in pre2
    else let (pre2,post2) = splitAt ram2 pre1 in APPEND post1 pre2`;;

let tame_rotate_to = tame_def
 `rotate_to vs v =
    CONS v (APPEND (SND (splitAt v vs)) (FST (splitAt v vs)))`;;

let tame_rotate_min = tame_def `rotate_min vs = rotate_to vs (min_list vs)`;;

let tame_replace = tame_def
 `(replace x ys [] = []) /\
  (replace x ys (CONS z zs) =
     if z = x then APPEND ys zs else CONS z (replace x ys zs))`;;

let tame_mapAt = tame_def
 `(mapAt [] f xs = xs) /\
  (mapAt (CONS n ns) f xs =
     if n < length xs then mapAt ns f (list_update xs n (f (nth xs n)))
     else mapAt ns f xs)`;;

let tame_removeKey = tame_def
 `removeKey a ps = FILTER (\p. ~(a = FST p)) ps`;;

let tame_removeKeyList = tame_def
 `(removeKeyList [] ps = ps) /\
  (removeKeyList (CONS w ws) ps = removeKey w (removeKeyList ws ps))`;;

let tame_ListSum = tame_def
 `(ListSum [] f = 0) /\ (ListSum (CONS l ls) f = f l + ListSum ls f)`;;

let tame_hideDupsRec = tame_def
 `(hideDupsRec a [] = []) /\
  (hideDupsRec a (CONS b bs) =
     if a = b then CONS NONE (hideDupsRec b bs)
     else CONS (SOME b) (hideDupsRec b bs))`;;

let tame_hideDups = tame_def
 `(hideDups [] = []) /\
  (hideDups (CONS b bs) = CONS (SOME b) (hideDupsRec b bs))`;;

let tame_sub = tame_def `sub (IArray xs) n = nth xs n`;;

let tame_of_fun = tame_def `of_fun f n = IArray (MAP f (upt 0 n))`;;

let tame_tabulate2 = tame_def
 `tabulate2 m n f = of_fun (\i. of_fun (f i) n) m`;;

(* ------------------------------------------------------------------------- *)
(* Faces and graphs.                                                         *)
(* ------------------------------------------------------------------------- *)

let tame_final_face = tame_def
 `(final_face (Face vs Final) <=> T) /\
  (final_face (Face vs Nonfinal) <=> F)`;;

let tame_vertices_face = tame_def `vertices_face (Face vs f) = vs`;;

let tame_setFinal = tame_def `setFinal f = Face (vertices_face f) Final`;;

let tame_nextElem = tame_def
 `(nextElem [] b x = b) /\
  (nextElem (CONS a xs) b x =
     if x = a then case_list b (\a' xs'. a') xs else nextElem xs b x)`;;

let tame_nextVertex = tame_def
 `nextVertex f = let vs = vertices_face f in nextElem vs (HD vs)`;;

let tame_nextVertices = tame_def
 `nextVertices f n v = funpow n (nextVertex f) v`;;

let tame_faces = tame_def `faces (Graph fs n f h) = fs`;;
let tame_countVertices = tame_def `countVertices (Graph fs n f h) = n`;;
let tame_faceListAt = tame_def `faceListAt (Graph fs n f h) = f`;;
let tame_heights = tame_def `heights (Graph fs n f h) = h`;;
let tame_vertices_graph = tame_def
 `vertices_graph (Graph fs n f h) = upt 0 n`;;

let tame_facesAt = tame_def `facesAt g v = nth (faceListAt g) v`;;
let tame_height = tame_def `height g v = nth (heights g) v`;;
let tame_degree = tame_def `degree g v = length (facesAt g v)`;;

let tame_nonFinals = tame_def
 `nonFinals g = FILTER (\f. ~final_face f) (faces g)`;;

let tame_final_graph = tame_def `final_graph g <=> null (nonFinals g)`;;

let tame_finals = tame_def `finals g = FILTER final_face (faces g)`;;

let tame_neighbors = tame_def
 `neighbors g v = MAP (\f. nextVertex f v) (facesAt g v)`;;

let tame_graph = tame_def
 `graph n =
    let vs = upt 0 n in
    let fs = [Face vs Final; Face (irev vs) Nonfinal] in
    Graph fs n (replicate n fs) (replicate n 0)`;;

let tame_maxGon = tame_def `maxGon p = p + 3`;;

let tame_Seed = tame_def `Seed p = graph (maxGon p)`;;

let tame_directedLength = tame_def
 `directedLength f a b =
    if a = b then 0 else length (between (vertices_face f) a b) + 1`;;

let tame_split_face = tame_def
 `split_face f ram1 ram2 newVs =
    let vs = vertices_face f in
    let f1 = APPEND [ram1] (APPEND (between vs ram1 ram2) [ram2]) in
    let f2 = APPEND [ram2] (APPEND (between vs ram2 ram1) [ram1]) in
    Face (APPEND (irev newVs) f1) Nonfinal,
    Face (APPEND f2 newVs) Nonfinal`;;

let tame_replacefacesAt = tame_def
 `replacefacesAt ns fa fs f = mapAt ns (replace fa fs) f`;;

let tame_heightsNewVertices = tame_def
 `heightsNewVertices h1 h2 n =
    MAP (\i. MIN (h1 + i + 1) (h2 + n - i)) (upt 0 n)`;;

let tame_splitFace = tame_def
 `splitFace g ram1 ram2 oldF newVs =
    let fs = faces g in
    let n = countVertices g in
    let Fs = faceListAt g in
    let h = heights g in
    let vs1 = between (vertices_face oldF) ram1 ram2 in
    let vs2 = between (vertices_face oldF) ram2 ram1 in
    let (f1,f2) = split_face oldF ram1 ram2 newVs in
    let Fs = replacefacesAt vs1 oldF [f1] Fs in
    let Fs = replacefacesAt vs2 oldF [f2] Fs in
    let Fs = replacefacesAt [ram1] oldF [f2; f1] Fs in
    let Fs = replacefacesAt [ram2] oldF [f1; f2] Fs in
    let Fs = APPEND Fs (replicate (length newVs) [f1; f2]) in
    f1,f2,
    Graph (APPEND (replace oldF [f2] fs) [f1]) (n + length newVs) Fs
      (APPEND h (heightsNewVertices (nth h ram1) (nth h ram2)
                   (length newVs)))`;;

let tame_makeFaceFinalFaceList = tame_def
 `makeFaceFinalFaceList f fs = replace f [setFinal f] fs`;;

let tame_makeFaceFinal = tame_def
 `makeFaceFinal f g =
    Graph (makeFaceFinalFaceList f (faces g)) (countVertices g)
      (MAP (makeFaceFinalFaceList f) (faceListAt g)) (heights g)`;;

let tame_subdivFace' = tame_def
 `(subdivFace' g f u n [] = makeFaceFinal f g) /\
  (subdivFace' g f u n (CONS vo vos) =
     case_option (subdivFace' g f u (SUC n) vos)
       (\v. if nextVertex f u = v /\ n = 0 then subdivFace' g f v 0 vos
            else let ws = upt (countVertices g) (countVertices g + n) in
                 let (f1,f2,g') = splitFace g u v f ws in
                 subdivFace' g' f2 v 0 vos)
       vo)`;;

let tame_subdivFace = tame_def
 `subdivFace g f vos = subdivFace' g f (the (HD vos)) 0 (tl vos)`;;

(* ------------------------------------------------------------------------- *)
(* The enumeration of polygons.                                              *)
(* ------------------------------------------------------------------------- *)

let tame_enumBase = tame_def
 `enumBase nmax = MAP (\i. [i]) (upt 0 (SUC nmax))`;;

let tame_enumAppend = tame_def
 `enumAppend nmax iss =
    maps (\is. MAP (\n. APPEND is [n]) (upt (last is) (SUC nmax))) iss`;;

let tame_enumerator = tame_def
 `enumerator inner outer =
    let nmax = outer - 2 in
    let k = inner - 3 in
    MAP (\is. APPEND [0] (APPEND is [outer - 1]))
      (funpow k (enumAppend nmax) (enumBase nmax))`;;

let tame_enumTab = tame_def `enumTab = tabulate2 9 9 enumerator`;;

let tame_ienum = tame_def
 `ienum inner outer =
    if inner < 9 /\ outer < 9 then sub (sub enumTab inner) outer
    else enumerator inner outer`;;

(* ------------------------------------------------------------------------- *)
(* Tameness.                                                                 *)
(* ------------------------------------------------------------------------- *)

let tame_squanderTarget = tame_def `squanderTarget = 15410`;;

let tame_excessTCount = tame_def `excessTCount = 6295`;;

let tame_squanderVertex = tame_def
 `squanderVertex p q =
    if p = 0 /\ q = 3 then 6177
    else if p = 0 /\ q = 4 then 9696
    else if p = 1 /\ q = 2 then 6557
    else if p = 1 /\ q = 3 then 6176
    else if p = 2 /\ q = 1 then 7967
    else if p = 2 /\ q = 2 then 4116
    else if p = 2 /\ q = 3 then 12846
    else if p = 3 /\ q = 1 then 3106
    else if p = 3 /\ q = 2 then 8165
    else if p = 4 /\ q = 0 then 3466
    else if p = 4 /\ q = 1 then 3655
    else if p = 5 /\ q = 0 then 395
    else if p = 5 /\ q = 1 then 11354
    else if p = 6 /\ q = 0 then 6854
    else if p = 7 /\ q = 0 then 14493
    else squanderTarget`;;

let tame_squanderFace = tame_def
 `squanderFace n =
    if n = 3 then 0
    else if n = 4 then 2058
    else if n = 5 then 4819
    else if n = 6 then 7120
    else squanderTarget`;;

let tame_d3_const = tame_def `d3_const = squanderFace 3`;;
let tame_d4_const = tame_def `d4_const = squanderFace 4`;;

let tame_tri = tame_def
 `tri g v = length (FILTER (\f. final_face f /\ length (vertices_face f) = 3)
                     (facesAt g v))`;;

let tame_quad = tame_def
 `quad g v = length (FILTER (\f. final_face f /\ length (vertices_face f) = 4)
                      (facesAt g v))`;;

let tame_except = tame_def
 `except g v =
    length (FILTER (\f. final_face f /\ 5 <= length (vertices_face f))
              (facesAt g v))`;;

let tame_vertextype = tame_def
 `vertextype g v = tri g v,quad g v,except g v`;;

let tame_tame10 = tame_def
 `tame10 g <=> let n = countVertices g in 13 <= n /\ n <= 15`;;

let tame_tame10ub = tame_def `tame10ub g <=> countVertices g <= 15`;;

let tame_tame11a = tame_def
 `tame11a g <=> list_all (\v. 3 <= degree g v) (vertices_graph g)`;;

let tame_tame11b = tame_def
 `tame11b g <=>
    list_all (\v. degree g v <= (if except g v = 0 then 7 else 6))
      (vertices_graph g)`;;

let tame_tame12o = tame_def
 `tame12o g <=>
    list_all (\v. ~(except g v = 0) /\ degree g v = 6
                  ==> vertextype g v = (5,0,1))
      (vertices_graph g)`;;

let tame_faceSquanderLowerBound = tame_def
 `faceSquanderLowerBound g =
    ListSum (finals g) (\f. squanderFace (length (vertices_face f)))`;;

let tame_excessAtType = tame_def
 `excessAtType t q e =
    if e = 0
    then if 7 < t + q then squanderTarget
         else squanderVertex t q - t * d3_const - q * d4_const
    else if ~(t + q + e = 6) then 0
    else if t = 5 then excessTCount else squanderTarget`;;

let tame_finalVertex = tame_def
 `finalVertex g v <=> list_all final_face (facesAt g v)`;;

let tame_ExcessAt = tame_def
 `ExcessAt g v =
    if ~finalVertex g v then 0
    else excessAtType (tri g v) (quad g v) (except g v)`;;

let tame_ExcessTable = tame_def
 `ExcessTable g =
    map_filter (\v. let e = ExcessAt g v in
                    if 0 < e then SOME (v,e) else NONE)`;;

let tame_deleteAround = tame_def
 `deleteAround g v ps =
    let vs = (\f. let n = nextVertex f v in
                  if length (vertices_face f) = 4 then [n; nextVertex f n]
                  else [n]) in
    removeKeyList (maps vs (facesAt g v)) ps`;;

let tame_ExcessNotAtRec = tame_def
 `(ExcessNotAtRec [] = \g. 0) /\
  (ExcessNotAtRec (CONS (x,y) ps) =
     \g. MAX (ExcessNotAtRec ps g)
             (y + ExcessNotAtRec (deleteAround g x ps) g))`;;

let tame_ExcessNotAt = tame_def
 `ExcessNotAt g v_opt =
    let ps = ExcessTable g (vertices_graph g) in
    case_option (ExcessNotAtRec ps g)
      (\v. ExcessNotAtRec (deleteAround g v ps) g) v_opt`;;

let tame_squanderLowerBound = tame_def
 `squanderLowerBound g = faceSquanderLowerBound g + ExcessNotAt g NONE`;;

let tame_is_tame13a = tame_def
 `is_tame13a g <=> squanderLowerBound g < squanderTarget`;;

let tame_notame = tame_def `notame g <=> ~(tame10ub g /\ tame11b g)`;;

let tame_containsUnacceptableEdgeSnd = tame_def
 `(containsUnacceptableEdgeSnd n v [] <=> F) /\
  (containsUnacceptableEdgeSnd n v (CONS w ws) <=>
     case_list F
       (\w' ws'. if v < w /\ w < w' /\ n w w' then T
                 else containsUnacceptableEdgeSnd n w ws)
       ws)`;;

let tame_containsUnacceptableEdge = tame_def
 `(containsUnacceptableEdge n [] <=> F) /\
  (containsUnacceptableEdge n (CONS v vs) <=>
     case_list F
       (\w ws. if v < w /\ n v w then T
               else containsUnacceptableEdgeSnd n v vs)
       vs)`;;

let tame_duplicateEdge = tame_def
 `duplicateEdge g f a b <=>
    2 <= directedLength f a b /\ 2 <= directedLength f b a /\
    member (neighbors g a) b`;;

let tame_containsDuplicateEdge = tame_def
 `containsDuplicateEdge g f v is <=>
    containsUnacceptableEdge
      (\i j. duplicateEdge g f (nextVertices f i v) (nextVertices f j v)) is`;;

let tame_indexToVertexList = tame_def
 `indexToVertexList f v is = hideDups (MAP (\k. nextVertices f k v) is)`;;

let tame_generatePolygonTame = tame_def
 `generatePolygonTame n v f g =
    let enumeration = ienum n (length (vertices_face f)) in
    let enumeration =
      FILTER (\is. ~containsDuplicateEdge g f v is) enumeration in
    let vertexLists = MAP (indexToVertexList f v) enumeration in
    FILTER (\g'. ~notame g') (MAP (subdivFace g f) vertexLists)`;;

let tame_polysizes = tame_def
 `polysizes p g =
    let lb = squanderLowerBound g in
    FILTER (\n. lb + squanderFace n < squanderTarget)
      (upt 3 (SUC (maxGon p)))`;;

let tame_iminimal = tame_def
 `iminimal m (CONS x xs) =
    if null xs then x
    else let mxs = iminimal m xs in if m x <= m mxs then x else mxs`;;

let tame_minimalFace = tame_def
 `minimalFace = iminimal (length o vertices_face)`;;

let tame_minimalVertex = tame_def
 `minimalVertex g f = iminimal (height g) (vertices_face f)`;;

let tame_next_tame0 = tame_def
 `next_tame0 p g =
    let fs = nonFinals g in
    if null fs then []
    else let f = minimalFace fs in
         let v = minimalVertex g f in
         maps (\i. generatePolygonTame i v f g) (polysizes p g)`;;

let tame_is_tame = tame_def
 `is_tame g <=> tame10 g /\ tame11a g /\ tame12o g /\ is_tame13a g`;;

let tame_next_tame = tame_def
 `next_tame p = FILTER (\g. ~final_graph g \/ is_tame g) o next_tame0 p`;;

(* ------------------------------------------------------------------------- *)
(* Isomorphism test.                                                         *)
(* ------------------------------------------------------------------------- *)

let tame_compat = tame_def
 `compat ia i <=>
    list_all (\(x,y). list_all (\(x',y'). (x = x') <=> (y = y')) i) ia`;;

let tame_merge = tame_def
 `(merge [] i = i) /\
  (merge (CONS xy xys) i =
     let (x,y) = xy in
     if list_all (\(x',y'). ~(x = x')) i then CONS xy (merge xys i)
     else merge xys i)`;;

let tame_pr_iso_test_rec = tame_def
 `(pr_iso_test_rec i [] fs2 <=> null fs2) /\
  (pr_iso_test_rec i (CONS f1 fs1) fs2 <=>
     list_ex
       (\F2. length f1 = length F2 /\
             (let d = length F2 - 1 in
              d < length F2 /\
              ~all_interval
                 ((~) o
                  (\n. let I' = zip f1 (rotate n F2) in
                       compat I' i /\
                       pr_iso_test_rec (merge I' i) fs1 (remove1 F2 fs2)))
                 0 d))
       fs2)`;;

let tame_pr_iso_test = tame_def
 `pr_iso_test fs1 fs2 <=> pr_iso_test_rec [] fs1 fs2`;;

let tame_iso_test = tame_def
 `iso_test g1 g2 <=> pr_iso_test g1 g2 \/ pr_iso_test g1 (MAP irev g2)`;;

let tame_pre_iso_test = tame_def
 `pre_iso_test fs <=>
    ~member fs [] /\ list_all distinct fs /\ distinct (MAP rotate_min fs)`;;

(* ------------------------------------------------------------------------- *)
(* Tries, worklist, comparison with the archive.                             *)
(* ------------------------------------------------------------------------- *)

let tame_empty_trie = tame_def `empty_trie = Trie NONE []`;;

let tame_lookup_trie = tame_def
 `(lookup_trie (Trie v m) [] = v) /\
  (lookup_trie (Trie v m) (CONS k ks) =
     case_option NONE (\st. lookup_trie st ks) (map_of m k))`;;

let tame_lookup_tries = tame_def
 `lookup_tries t ks = case_option [] (\vs. vs) (lookup_trie t ks)`;;

let tame_update_with_trie = tame_def
 `(update_with_trie [] f (Trie v ps) = Trie (SOME (f v)) ps) /\
  (update_with_trie (CONS k ks) f (Trie v ps) =
     Trie v (update_with_aux empty_trie k (update_with_trie ks f) ps))`;;

let tame_update_trie = tame_def
 `update_trie ks v = update_with_trie ks (\x. v)`;;

let tame_insert_tries = tame_def
 `insert_tries ks v = update_with_trie ks (case_option [v] (CONS v))`;;

let tame_inserts_tries = tame_def
 `inserts_tries key = fold (\v. insert_tries (key v) v)`;;

let tame_tries_of_list = tame_def
 `tries_of_list key vs = inserts_tries key vs (Trie NONE [])`;;

let tame_all_trie = tame_def
 `all_trie p (Trie v ps) <=>
    case_option T (\x. p x) v /\ list_all (\(k,y). all_trie p y) ps`;;

let tame_all_tries = tame_def `all_tries p = all_trie (list_all p)`;;

let tame_nof_vertices = tame_def
 `nof_vertices = length o remdups o concat`;;

let tame_fgraph = tame_def `fgraph g = MAP vertices_face (faces g)`;;

let tame_hash = tame_def
 `hash fs =
    let n = nof_vertices fs in
    APPEND [n; length fs]
      (qsort (\x y. y < x)
         (MAP (\i. foldl (+) 0
                     (map_filter (\x. if member x i then SOME (length x)
                                      else NONE) fs))
            (upt 0 n)))`;;

let tame_worklist_tree_aux = tame_def
 `worklist_tree_aux succs f (ws,s) =
    case_list (SOME ([],s))
      (\x ws'. worklist_tree_aux succs f (APPEND (succs x) ws',f x s)) ws`;;

let tame_worklist_tree = tame_def
 `worklist_tree succs f ws s =
    case_option NONE (\(ws,xa). SOME xa) (worklist_tree_aux succs f (ws,s))`;;

let tame_insert_mod_trie = tame_def
 `insert_mod_trie x m =
    let k = hash x in
    let ys = lookup_tries m k in
    if list_ex (iso_test x) ys then m else update_trie k (CONS x ys) m`;;

let tame_insert_mod2_trie = tame_def
 `insert_mod2_trie p f x s =
    if p x then insert_mod_trie (f x) s else s`;;

let tame_worklist_tree_coll_aux_trie = tame_def
 `worklist_tree_coll_aux_trie succs p f =
    worklist_tree succs (insert_mod2_trie p f)`;;

let tame_worklist_tree_coll_trie = tame_def
 `worklist_tree_coll_trie succs p f ws =
    worklist_tree_coll_aux_trie succs p f ws (Trie NONE [])`;;

let tame_enum_filter_finals = tame_def
 `enum_filter_finals succs =
    worklist_tree_coll_trie succs final_graph fgraph`;;

let tame_tameEnumFilter = tame_def
 `tameEnumFilter p = enum_filter_finals (next_tame p) [Seed p]`;;

let tame_samet = tame_def
 `samet fgto ags <=>
    case_option F
      (\tfgs. let tags = tries_of_list hash ags in
              all_tries
                (\fg. list_ex (iso_test fg) (lookup_tries tags (hash fg)))
                tfgs /\
              all_tries
                (\ag. list_ex (iso_test ag) (lookup_tries tfgs (hash ag)))
                tags)
      fgto`;;

(* all the equations, for NATIVE_CONV *)

let tame_eqs = case_list :: case_option :: rev !tame_all;;

(* ------------------------------------------------------------------------- *)
(* The archives (the files of the AFP entry, in SML syntax: nested lists of  *)
(* numbers) as terms of type num list list list.                            *)
(* ------------------------------------------------------------------------- *)

let tame_afp = ref "/usr/local/src/afp-2026-05-13/thys/Flyspeck-Tame";;

let tame_archive name =
  let s = native_read_file
            (Filename.concat !tame_afp ("Archives/" ^ name ^ ".ML")) in
  let n = String.length s in
  let i = ref (String.index s '[') in
  let nums = Array.init 64 (fun k -> mk_small_numeral k) in
  let numeral k = if k < 64 then nums.(k) else mk_small_numeral k in
  let rec skip () =
    while !i < n && (s.[!i] = ' ' || s.[!i] = '\n' || s.[!i] = ',') do
      incr i
    done in
  (* a list of the elements read by elt, of type ty *)
  let rec list elt ty =
    skip (); if s.[!i] <> '[' then failwith "tame_archive";
    incr i;
    let rec items acc =
      skip ();
      if s.[!i] = ']' then (incr i; List.rev acc)
      else items (elt () :: acc) in
    mk_list(items [],ty)
  and number () =
    let j = !i in
    while !i < n && s.[!i] >= '0' && s.[!i] <= '9' do incr i done;
    numeral (int_of_string (String.sub s j (!i - j))) in
  let lty ty = mk_type("list",[ty]) in
  let face () = list number `:num` in
  let graph () = list face (lty `:num`) in
  list graph (lty (lty `:num`));;
