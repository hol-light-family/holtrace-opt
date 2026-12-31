(* A function of two variables gets its arguments one after the other. *)
let APPLY = RATOR_CONV BETA_CONV THENC BETA_CONV;;

let APPLY_1 = APPLY `(\x y:A. f y x:A) s t`;;
let APPLY_2 = APPLY `(\x y:A. f y x:A) (g s) (g t)`;;
