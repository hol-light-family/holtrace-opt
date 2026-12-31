(* A fact is assumed, used, and discharged at the very end. *)
let LATE_CUT =
  let a = ASSUME `(\z:A. z) x = x` in
  let b = AP_TERM `f:A->A` a in
  let c = AP_TERM `g:A->A` b in
  PROVE_HYP (BETA_CONV `(\z:A. z) x`) c;;
