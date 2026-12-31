(* Four instances whose values have the same form. *)
let GENERAL = BETA_CONV `(\z:A. z) x`;;
let VALUE a = INST [subst [a,`a:A`] `p (q (r (a:A) (c:A):A) (d:A):A) (e:A):A`,`x:A`] GENERAL;;

let VALUE_1 = VALUE `a1:A`;;
let VALUE_2 = VALUE `a2:A`;;
let VALUE_3 = VALUE `a3:A`;;
let VALUE_4 = VALUE `a4:A`;;
