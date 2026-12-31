(* Four instances of a theorem that differ in the value of a only. *)
let GENERAL = AP_TERM `f:A->A` (ASSUME `r (a:A) (s:A) (t:A) (u:A) (v:A) = (w:A)`);;
let PART a = INST [a,`a:A`; `s4:A`,`s:A`; `s5:A`,`t:A`; `s6:A`,`u:A`; `s7:A`,`v:A`; `s8:A`,`w:A`] GENERAL;;

let PART_1 = PART `a1:A`;;
let PART_2 = PART `a2:A`;;
let PART_3 = PART `a3:A`;;
let PART_4 = PART `a4:A`;;
