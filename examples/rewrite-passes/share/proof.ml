(* A conversion proves a fact, and later an instance of it from scratch. *)
let FST_CONV = RATOR_CONV BETA_CONV THENC BETA_CONV;;

let GENERAL = FST_CONV `(\x y:A. x:A) p q`;;
let INSTANCE = FST_CONV `(\x y:A. x:A) (f p) (g q)`;;
