(* The same eight steps, each time from a fact with another proof. *)
let CHAIN = funpow 8 (AP_TERM `f:A->A`);;

let CHAIN_1 = CHAIN (BETA_CONV `(\z:A. z) a`);;
let CHAIN_2 = CHAIN (TRANS (ASSUME `b:A = c`) (ASSUME `c:A = d`));;
let CHAIN_3 = CHAIN (AP_TERM `g:A->A` (ASSUME `p:A = q`));;
