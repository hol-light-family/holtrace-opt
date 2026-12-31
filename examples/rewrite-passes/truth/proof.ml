(* CONJ instantiates a theorem with both statements. They are long, and no
   other step writes them. *)
let CHAIN = funpow 8 (AP_TERM `f:A->A`);;

let BOTH = CONJ (CHAIN (ASSUME `a:A = b`)) (CHAIN (ASSUME `b:A = c`));;
