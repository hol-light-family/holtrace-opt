(* Two equations are turned round, chained, and the result is turned back. *)
let TURNED =
  let ba = SYM (ASSUME `a:A = b`) and cb = SYM (ASSUME `b:A = c`) in
  SYM (TRANS cb ba);;
