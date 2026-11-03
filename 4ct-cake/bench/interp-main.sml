(* Benchmark driver (Poly/ML, MLton; Candle interpreter): run the three
   checks n times. *)
val ck = 1000000000;

fun check e =
  (case exec funs [] ck e of Num n => n <> 0 | Pair _ => false)
  handle Timeout => false;

fun bench n =
  let
    fun b true = 1 | b false = 0
    fun loop i acc =
      if i = 0 then acc
      else loop (i - 1)
        (acc + b (check check_cf001_ce) + b (check check_cf002_ce) +
         b (check check_cf003_ce))
    val c = loop n 0
  in
    print (Int.toString c ^ " of " ^ Int.toString (3 * n) ^ " checks true\n");
    OS.Process.exit
      (if c = 3 * n then OS.Process.success else OS.Process.failure)
  end;

fun main () =
  case CommandLine.arguments () of
    [s] => bench (valOf (Int.fromString s))
  | _ => bench 1;
