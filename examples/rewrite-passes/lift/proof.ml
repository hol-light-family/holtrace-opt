(* Both premises of TRANS are instances with the same values. *)
let INSTANCES =
  let a = BETA_CONV `(\z:A. f z:A) x` and b = ASSUME `f (x:A) = g x:A` in
  TRANS (INST [`h (y:A):A`,`x:A`] a) (INST [`h (y:A):A`,`x:A`] b);;
