(* The same steps for three terms. No result is an instance of another one. *)
let FST_CONV = RATOR_CONV BETA_CONV THENC BETA_CONV;;

let USE_1 = FST_CONV `(\x y:A. x:A) (f p) q`;;
let USE_2 = FST_CONV `(\x y:A. x:A) (g p q) q`;;
let USE_3 = FST_CONV `(\x y:A. x:A) p (h q)`;;
