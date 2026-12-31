(* Two theorems with the same content and other variables. *)
let ADD_0_COMM = prove
 (`x + y + 0 = y + x`,
  REWRITE_TAC[ADD_CLAUSES] THEN MATCH_ACCEPT_TAC ADD_SYM);;

let RENAMED = prove
 (`a * b + c + 0 = c + a * b`,
  MATCH_ACCEPT_TAC ADD_0_COMM);;
