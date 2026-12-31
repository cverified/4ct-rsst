(* interp.cml (Candle's compute interpreter) in Standard ML. *)
datatype cv = Num of IntInf.int | Pair of cv * cv;

datatype ce = Const of IntInf.int
            | Var of int
            | Monop of (cv -> cv) * ce
            | Binop of (cv -> cv -> cv) * ce * ce
            | App of int * ce list
            | If of ce * ce * ce
            | Let of ce * ce;

exception Timeout;

fun env_lookup n [] = Num 0
  | env_lookup n (x :: xs) = if n = 0 then x else env_lookup (n - 1) xs;

fun get_code f funs =
  if f < Vector.length funs then Vector.sub (funs, f) else raise Timeout;

fun exec funs env ck e =
  case e of
    Const n => Num n
  | Var n => env_lookup n env
  | Monop (m, x) => m (exec funs env ck x)
  | Binop (b, x, y) =>
      let
        val v = exec funs env ck x
        val w = exec funs env ck y
      in b v w end
  | App (f, xs) =>
      if ck = 0 then raise Timeout
      else
        let
          val vs = exec_list funs env ck xs []
          val c = get_code f funs
        in exec funs vs (ck - 1) c end
  | Let (x, y) =>
      if ck = 0 then raise Timeout
      else
        let val v = exec funs env ck x in exec funs (v :: env) (ck - 1) y end
  | If (x, y, z) =>
      let val v = exec funs env ck x in
        exec funs env ck
          (case v of Num n => if n = 0 then z else y | Pair _ => z)
      end
and exec_list funs env ck [] acc = acc
  | exec_list funs env ck (x :: xs) acc =
      let val v = exec funs env ck x in exec_list funs env ck xs (v :: acc) end;

fun monop_fst (Pair (y, z)) = y | monop_fst _ = Num 0;
fun monop_snd (Pair (y, z)) = z | monop_snd _ = Num 0;
fun monop_ispair (Pair _) = Num 1 | monop_ispair _ = Num 0;
fun to_num (Pair _) = 0 | to_num (Num n) = n;
val cv_T = Num 1;
val cv_F = Num 0;
fun binop_add x y = Num (to_num x + to_num y);
fun binop_sub x y =
  let val d = to_num x - to_num y in Num (if d < 0 then 0 else d) end;
fun binop_mul x y = Num (to_num x * to_num y);
fun binop_div x y =
  Num (let val k = to_num y in if k = 0 then 0 else to_num x div k end);
fun binop_mod x y =
  Num (let val k = to_num y in if k = 0 then to_num x else to_num x mod k end);
fun binop_eq (x:cv) y = if x = y then cv_T else cv_F;
fun binop_less (Num n) (Num m) = if n < m then cv_T else cv_F
  | binop_less _ _ = cv_F;
fun binop_pair x y = Pair (x, y);
