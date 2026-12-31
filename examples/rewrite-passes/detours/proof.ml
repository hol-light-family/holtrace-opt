(* DISCH introduces an implication, and MP takes it apart again. *)
let DETOUR =
  let imp = DISCH `a:A = b` (TRANS (ASSUME `a:A = b`) (ASSUME `b:A = c`)) in
  MP imp (SYM (ASSUME `b:A = a`));;
