(* Benchmark driver (Poly/ML, MLton): run the three checks n times. *)
fun bench n =
  let
    fun b true = 1 | b false = 0
    fun loop i acc =
      if i = 0 then acc
      else loop (i - 1)
        (acc + b (check_cf001 ()) + b (check_cf002 ()) + b (check_cf003 ()))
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
