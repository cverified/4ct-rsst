(* interp.cml (Candle's compute interpreter) in OCaml, numbers with
   Zarith (zequal, zlt, zzero from interp_z.ml or interp_zfast.ml). *)
type cv = Num of Z.t | Pair of cv * cv

type ce = Const of Z.t
        | Var of int
        | Monop of (cv -> cv) * ce
        | Binop of (cv -> cv -> cv) * ce * ce
        | App of int * ce list
        | If of ce * ce * ce
        | Let of ce * ce

exception Timeout

let rec env_lookup n = function
  | [] -> Num Z.zero
  | x :: xs -> if n = 0 then x else env_lookup (n - 1) xs

let get_code f funs =
  if f < Array.length funs then funs.(f) else raise Timeout

let rec exec funs env ck e =
  match e with
  | Const n -> Num n
  | Var n -> env_lookup n env
  | Monop (m, x) -> m (exec funs env ck x)
  | Binop (b, x, y) ->
      let v = exec funs env ck x in
      let w = exec funs env ck y in
      b v w
  | App (f, xs) ->
      if ck = 0 then raise Timeout
      else
        let vs = exec_list funs env ck xs [] in
        let c = get_code f funs in
        exec funs vs (ck - 1) c
  | Let (x, y) ->
      if ck = 0 then raise Timeout
      else
        let v = exec funs env ck x in exec funs (v :: env) (ck - 1) y
  | If (x, y, z) ->
      let v = exec funs env ck x in
      exec funs env ck
        (match v with Num n -> if zzero n then z else y | Pair _ -> z)
and exec_list funs env ck xs acc =
  match xs with
  | [] -> acc
  | x :: xs -> let v = exec funs env ck x in exec_list funs env ck xs (v :: acc)

let monop_fst = function Pair (y, _) -> y | _ -> Num Z.zero
let monop_snd = function Pair (_, z) -> z | _ -> Num Z.zero
let monop_ispair = function Pair _ -> Num Z.one | _ -> Num Z.zero
let to_num = function Pair _ -> Z.zero | Num n -> n
let cv_T = Num Z.one
let cv_F = Num Z.zero
let binop_add x y = Num (Z.add (to_num x) (to_num y))
let binop_sub x y =
  let d = Z.sub (to_num x) (to_num y) in
  Num (if zlt d Z.zero then Z.zero else d)
let binop_mul x y = Num (Z.mul (to_num x) (to_num y))
let binop_div x y =
  Num (let k = to_num y in if zzero k then Z.zero else Z.div (to_num x) k)
let binop_mod x y =
  Num (let k = to_num y in if zzero k then to_num x else Z.rem (to_num x) k)
let rec equal a b =
  match a, b with
  | Num a, Num b -> zequal a b
  | Pair (a1, b1), Pair (a2, b2) -> equal a1 a2 && equal b1 b2
  | _ -> false
let binop_eq x y = if equal x y then cv_T else cv_F
let binop_less x y =
  match x, y with
  | Num n, Num m -> if zlt n m then cv_T else cv_F
  | _ -> cv_F
let binop_pair x y = Pair (x, y)
