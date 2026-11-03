(* Zarith operations for interp.ml: inline fast paths for small numbers,
   as in cv_runtime_fast.ml. *)
let small (x : Z.t) = Obj.is_int (Obj.repr x)
let to_int (x : Z.t) : int = Obj.magic x
let zequal a b = a == b || (not (small a && small b) && Z.equal a b)
let zlt a b = if small a && small b then to_int a < to_int b else Z.lt a b
let zzero n = n == Z.zero
