(* The third equation follows from the first two, but is proved again. *)
let ab = ASSUME `a:A = b` and bc = ASSUME `b:A = c`;;

let FIRST = AP_TERM `f:A->A` ab;;
let SECOND = AP_TERM `f:A->A` bc;;
let THIRD = AP_TERM `f:A->A` (TRANS ab bc);;
