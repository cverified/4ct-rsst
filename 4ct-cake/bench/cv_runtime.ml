(* OCaml version of ../standalone-sml/cv-runtime.sml, with Zarith for the
   arbitrary-precision naturals. *)
type cv = Num of Z.t | Pair of cv * cv

let cv_zero = Num Z.zero
let cv_one = Num Z.one
let cv_number = function Num n -> n | Pair _ -> Z.zero
let cv_truth = function Num n -> not (Z.equal n Z.zero) | Pair _ -> false
let cv_fst = function Pair (a, _) -> a | _ -> cv_zero
let cv_snd = function Pair (_, b) -> b | _ -> cv_zero
let cv_ispair = function Pair _ -> cv_one | _ -> cv_zero
let cv_add a b = Num (Z.add (cv_number a) (cv_number b))
let cv_sub a b = Num (Z.max Z.zero (Z.sub (cv_number a) (cv_number b)))
let cv_mul a b = Num (Z.mul (cv_number a) (cv_number b))
let cv_div a b =
  if Z.equal (cv_number b) Z.zero then cv_zero
  else Num (Z.div (cv_number a) (cv_number b))
let cv_mod a b =
  if Z.equal (cv_number b) Z.zero then Num (cv_number a)
  else Num (Z.rem (cv_number a) (cv_number b))
let cv_lt a b =
  match a, b with
  | Num a, Num b -> if Z.lt a b then cv_one else cv_zero
  | _ -> cv_zero
let rec equal a b =
  match a, b with
  | Num a, Num b -> Z.equal a b
  | Pair (a1, b1), Pair (a2, b2) -> equal a1 a2 && equal b1 b2
  | _ -> false
let cv_eq a b = if equal a b then cv_one else cv_zero
