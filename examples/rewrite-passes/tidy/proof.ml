(* ALPHA changes a bound name, and the next step works without the change. *)
let named_x = INST [`\x:A. g (f (a:A) x:A):A`,`u:A->A`] (BETA_CONV `(\z:A->A. z) u`);;
let named_y = TRANS named_x (ALPHA `\x:A. g (f (a:A) x:A):A` `\y:A. g (f (a:A) y:A):A`);;

let APPLIED = TRANS (AP_THM named_y `b:A`) (BETA_CONV `(\y:A. g (f (a:A) y:A):A) b`);;
