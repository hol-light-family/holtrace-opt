(* The two theorems meet in a function with the bound name x in one, and y in
   the other. *)
let left = AP_TERM `k:A->A` (SYM (BETA_CONV `(\x:A. g (f (a:A) x:A):A) b`));;
let right = AP_TERM `k:A->A`
  (TRANS (BETA_CONV `(\y:A. g (f (a:A) y:A):A) b`) (ASSUME `g (f (a:A) (b:A):A):A = h`));;

let NAMES = TRANS left right;;
