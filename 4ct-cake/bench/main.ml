(* Benchmark driver (OCaml): run the three checks n times. *)
let () =
  let n = if Array.length Sys.argv = 2 then int_of_string Sys.argv.(1)
    else 1 in
  let b x = if x then 1 else 0 in
  let rec loop i acc =
    if i = 0 then acc
    else loop (i - 1)
      (acc + b (check_cf001 ()) + b (check_cf002 ()) + b (check_cf003 ())) in
  let c = loop n 0 in
  Printf.printf "%d of %d checks true\n" c (3 * n);
  exit (if c = 3 * n then 0 else 1)
