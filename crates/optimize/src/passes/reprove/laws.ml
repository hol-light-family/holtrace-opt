(* laws.ml: the laws from which the theories in this directory build proofs. *)
(*                                                                           *)
(* The program contains their proofs, in laws.50. After a change here, run   *)
(* record-laws.sh here and commit both files. The script makes laws.50       *)
(* from this file with the versions of HOL Light and of the recorder that it *)
(* names, and gives the same bytes each time. The proofs are not shortened:  *)
(* as recorded, they have most of their steps in common with the library     *)
(* part of other traces, and what a trace has already costs nothing.         *)
(*                                                                           *)
(* A law with hypotheses is a rule: the hypotheses are its premises. The     *)
(* program looks the laws up by these names, and finds the constants of      *)
(* arithmetic in their statements.                                           *)
(*                                                                           *)
(* A trace has a law only if it has all definitions that the proof of the    *)
(* law unfolds. So proofs with few of them are better than short ones.       *)

let laws = ref ([]:(string*thm)list);;
let law s th =
  if can (assoc s) !laws then failwith("two laws "^s)
  else laws := (s,th)::!laws;;

(* From |- h1 /\ .. /\ hk ==> c: h1, .., hk |- c.                            *)
let premises th = UNDISCH_ALL(PURE_REWRITE_RULE[GSYM IMP_IMP] (SPEC_ALL th));;
let rule s tm tac = law s (premises(prove(tm,tac)));;
let taut s tm = law s (premises(TAUT tm))
and by_rule s tm = law s (premises(INTEGER_RULE tm))
and by_arith s tm = law s (premises(INT_ARITH tm));;

(* ------------------------------------------------------------------------- *)
(* Logic.                                                                    *)
(* ------------------------------------------------------------------------- *)

law "B_TRUE" TRUTH;;
law "B_EQ_TRUE" (EQT_INTRO(ASSUME `p:bool`));;      (* p |- p <=> T          *)
law "B_AND" (CONJ (ASSUME `p:bool`) (ASSUME `q:bool`));;
law "B_AND_1" (CONJUNCT1 (ASSUME `p /\ q`));;
law "B_AND_2" (CONJUNCT2 (ASSUME `p /\ q`));;
law "B_IMP_2" (MP (ASSUME `p ==> q`) (ASSUME `p:bool`));;

(* A formula with a sign is split into its parts, or loses a part that is    *)
(* known to be false.                                                        *)
taut "B_NOT_NOT" `~ ~p <=> p`;;
taut "B_DOUBLE" `p ==> ~ ~p`;;
taut "B_NOT_OR_1" `~(p \/ q) ==> ~p`;;
taut "B_NOT_OR_2" `~(p \/ q) ==> ~q`;;
taut "B_NOT_IMP_1" `~(p ==> q) ==> p`;;
taut "B_NOT_IMP_2" `~(p ==> q) ==> ~q`;;
taut "B_OR_1" `(p \/ q) /\ ~q ==> p`;;
taut "B_OR_2" `(p \/ q) /\ ~p ==> q`;;
taut "B_NOT_AND_1" `~(p /\ q) /\ q ==> ~p`;;
taut "B_NOT_AND_2" `~(p /\ q) /\ p ==> ~q`;;
taut "B_IMP_1" `(p ==> q) /\ ~q ==> ~p`;;
taut "B_IFF_1" `(p <=> q) /\ ~q ==> ~p`;;
taut "B_IFF_2" `(p <=> q) /\ p ==> q`;;
taut "B_IFF_3" `(p <=> q) /\ q ==> p`;;
taut "B_IFF_4" `(p <=> q) /\ ~p ==> ~q`;;
taut "B_NOT_IFF_1" `~(p <=> q) /\ ~q ==> p`;;
taut "B_NOT_IFF_2" `~(p <=> q) /\ ~p ==> q`;;
taut "B_NOT_IFF_3" `~(p <=> q) /\ q ==> ~p`;;
taut "B_NOT_IFF_4" `~(p <=> q) /\ p ==> ~q`;;
taut "B_OR" `p ==> p \/ q`;;
taut "B_IMP" `((p /\ q) <=> p) <=> (p ==> q)`;;
taut "B_FALSE" `F ==> p`;;
taut "B_CLASH" `p /\ ~p ==> F`;;
taut "B_NOT" `(p <=> F) <=> ~p`;;
taut "B_CONTRA" `(~p <=> F) <=> p`;;

(* ------------------------------------------------------------------------- *)
(* Rings: num, int and real.                                                 *)
(* ------------------------------------------------------------------------- *)

let ring pre ty (acomm,aassoc,mcomm,massoc,ldist,zadd,addz,mulz,onem,mulo) =
  let law s th = law (pre^"_"^s) th in
  let x = mk_var("x",ty) and y = mk_var("y",ty) and z = mk_var("z",ty) in
  law "add_comm" (SPECL [x;y] acomm);               (* x + y = y + x           *)
  law "add_assoc" (SYM(SPECL [x;y;z] aassoc));      (* (x + y) + z = x + y + z *)
  law "mul_comm" (SPECL [x;y] mcomm);               (* x * y = y * x           *)
  law "mul_assoc" (SPECL [x;y;z] massoc);           (* x * y * z = (x * y) * z *)
  law "distrib" (SPECL [x;y;z] ldist);              (* x * (y + z) = x * y + x * z *)
  law "zero_add" (SPEC x zadd);                     (* 0 + x = x               *)
  law "add_zero" (SPEC x addz);                     (* x + 0 = x               *)
  law "mul_zero" (SPEC x mulz);                     (* x * 0 = 0               *)
  law "one_mul" (SPEC x onem);                      (* 1 * x = x               *)
  law "mul_one" (SPEC x mulo);;                     (* x * 1 = x               *)

ring "num" `:num`
 (ADD_SYM,ADD_ASSOC,MULT_SYM,MULT_ASSOC,LEFT_ADD_DISTRIB,
  el 0 (CONJUNCTS ADD_CLAUSES),el 1 (CONJUNCTS ADD_CLAUSES),
  el 1 (CONJUNCTS MULT_CLAUSES),el 2 (CONJUNCTS MULT_CLAUSES),
  el 3 (CONJUNCTS MULT_CLAUSES));;
ring "int" `:int`
 (INT_ADD_SYM,INT_ADD_ASSOC,INT_MUL_SYM,INT_MUL_ASSOC,INT_ADD_LDISTRIB,
  INT_ADD_LID,INT_ADD_RID,INT_MUL_RZERO,INT_MUL_LID,INT_MUL_RID);;
ring "real" `:real`
 (REAL_ADD_SYM,REAL_ADD_ASSOC,REAL_MUL_SYM,REAL_MUL_ASSOC,REAL_ADD_LDISTRIB,
  REAL_ADD_LID,REAL_ADD_RID,REAL_MUL_RZERO,REAL_MUL_LID,REAL_MUL_RID);;

(* x pow 0 = 1 and x pow 1 = x *)
law "num_pow_zero" (prove(`x EXP 0 = 1`,REWRITE_TAC[EXP]));;
law "num_pow_one" (SPEC `x:num` EXP_1);;
law "int_pow_zero" (prove(`(x:int) pow 0 = &1`,REWRITE_TAC[INT_POW]));;
law "int_pow_one" (SPEC `x:int` INT_POW_1);;
law "real_pow_zero" (prove(`x pow 0 = &1`,REWRITE_TAC[real_pow]));;
law "real_pow_one" (SPEC `x:real` REAL_POW_1);;

(* From m + n = p: x pow m * x pow n = x pow p. *)
let pow_add pre th op x =
  law (pre^"_pow_add")
   (TRANS (SYM(SPECL [x;`m:num`;`n:num`] th))
          (AP_TERM (mk_comb(op,x)) (ASSUME `m + n = p:num`)));;
pow_add "num" EXP_ADD `(EXP)` `x:num`;;
pow_add "int" INT_POW_ADD `(pow):int->num->int` `x:int`;;
pow_add "real" REAL_POW_ADD `(pow):real->num->real` `x:real`;;

(* x - y = x + -- &1 * y  and  --x = -- &1 * x *)
law "int_sub" (TRANS (SPECL [`x:int`;`y:int`] INT_SUB)
                     (AP_TERM `(+) (x:int)` (SPEC `y:int` INT_NEG_MINUS1)));;
law "real_sub" (TRANS (SPECL [`x:real`;`y:real`] real_sub)
                      (AP_TERM `(+) (x:real)` (SPEC `y:real` REAL_NEG_MINUS1)));;
law "int_neg" (SPEC `x:int` INT_NEG_MINUS1);;
law "real_neg" (SPEC `x:real` REAL_NEG_MINUS1);;
law "real_div" (SPECL [`x:real`;`y:real`] real_div);;

(* ------------------------------------------------------------------------- *)
(* Literals &n and -- &n of int and real, from m * n = p or m + n = p.       *)
(* ------------------------------------------------------------------------- *)

let literals pre ofn neg (ofadd,ofmul,lneg,rneg,negneg)
             (comm,assoc,rinv,rid,negadd) =
  let law s th = law (pre^"_"^s) th in
  let m = mk_comb(ofn,`m:num`) and n = mk_comb(ofn,`n:num`) in
  let p = mk_comb(ofn,`p:num`) and minus t = mk_comb(neg,t) in
  let mn = TRANS (SPECL [`m:num`;`n:num`] ofmul)
                 (AP_TERM ofn (ASSUME `m * n = p:num`)) in
  let right = TRANS (SPECL [m;n] rneg) (AP_TERM neg mn) in
  law "mul_pp" mn;                                  (* &m * &n = &p            *)
  law "mul_pn" right;                               (* &m * -- &n = -- &p      *)
  law "mul_np" (TRANS (SPECL [m;n] lneg) (AP_TERM neg mn));
  law "mul_nn" (TRANS (SPECL [m;minus n] lneg)      (* -- &m * -- &n = &p      *)
                 (TRANS (AP_TERM neg right) (SPEC p negneg)));
  let sum = TRANS (SPECL [`m:num`;`n:num`] ofadd)
                  (AP_TERM ofn (ASSUME `m + n = p:num`)) in
  let plus = rator(rator(lhand(concl sum))) in
  law "add_pp" sum;                                 (* &m + &n = &p            *)
  law "add_nn" (TRANS (SYM(SPECL [m;n] negadd)) (AP_TERM neg sum));
  let add_pn =                                      (* &p + -- &n = &m         *)
    TRANS (AP_THM (AP_TERM plus (SYM sum)) (minus n))
     (TRANS (SYM(SPECL [m;n;minus n] assoc))
      (TRANS (AP_TERM (mk_comb(plus,m)) (SPEC n rinv)) (SPEC m rid))) in
  let sub_np =                                      (* -- &p + &n = -- &m      *)
    TRANS (AP_TERM (mk_comb(plus,minus p)) (SYM(SPEC n negneg)))
     (TRANS (SYM(SPECL [p;minus n] negadd)) (AP_TERM neg add_pn)) in
  law "add_pn" add_pn;
  law "add_np" (TRANS (SPECL [minus n;p] comm) add_pn);
  law "sub_np" sub_np;
  law "sub_pn" (TRANS (SPECL [n;minus p] comm) sub_np);;

literals "int" `(&):num->int` `(--):int->int`
 (INT_OF_NUM_ADD,INT_OF_NUM_MUL,INT_MUL_LNEG,INT_MUL_RNEG,INT_NEG_NEG)
 (INT_ADD_SYM,INT_ADD_ASSOC,INT_ADD_RINV,INT_ADD_RID,INT_NEG_ADD);;
literals "real" `(&):num->real` `(--):real->real`
 (REAL_OF_NUM_ADD,REAL_OF_NUM_MUL,REAL_MUL_LNEG,REAL_MUL_RNEG,REAL_NEG_NEG)
 (REAL_ADD_SYM,REAL_ADD_ASSOC,REAL_ADD_RINV,REAL_ADD_RID,REAL_NEG_ADD);;

(* ------------------------------------------------------------------------- *)
(* Binary digits. x, y, z stand for numerals without the constant NUMERAL.   *)
(* ------------------------------------------------------------------------- *)

let bit b = if b = 0 then `BIT0` else `BIT1`;;
let clause th tm =                                  (* the clause for tm = ..  *)
  let left th = lhand(snd(strip_forall(concl th))) in
  SPEC_ALL(find (fun th -> aconv tm (left th)) (CONJUNCTS th));;
let xy = INST [`x:num`,`m:num`; `y:num`,`n:num`];;
let sum_xy = ASSUME `x + y = z:num` and suc_xy = ASSUME `SUC(x + y) = z`;;

(* digit_add_ab:     BITa x + BITb y = BITc z                                *)
(* digit_suc_add_ab: SUC(BITa x + BITb y) = BITc z                           *)
(* from x + y = z, or from SUC(x + y) = z where there is a carry             *)
do_list (fun (a,b) ->
  let l = mk_binop `(+)` (mk_comb(bit a,`m:num`)) (mk_comb(bit b,`n:num`))
  and name s = s^string_of_int a^string_of_int b in
  let th = xy(clause ARITH_ADD l) in
  let suc c h =                                     (* SUC(BITc w) = ..        *)
    let w = if c = 0 then lhand(concl h) else rand(lhand(concl h)) in
    let eq = clause ARITH_SUC (mk_comb(`SUC`,mk_comb(bit c,`n:num`))) in
    TRANS (INST [w,`n:num`] eq) (AP_TERM (bit (1 - c)) h) in
  law (name "digit_add_")
    (TRANS th (if a + b = 2 then AP_TERM (bit 0) suc_xy
               else AP_TERM (bit (a + b)) sum_xy));
  law (name "digit_suc_add_")
    (TRANS (AP_TERM `SUC` th)
           (if a + b = 2 then suc 0 suc_xy else
            if a + b = 1 then suc 1 suc_xy else suc 0 sum_xy)))
 [0,0; 0,1; 1,0; 1,1];;

let add_0 = SPEC `x:num` (el 1 (CONJUNCTS ADD_CLAUSES))
and zero_add = SPEC `x:num` (el 0 (CONJUNCTS ADD_CLAUSES))
and mul_0 = SPEC `x:num` (el 1 (CONJUNCTS MULT_CLAUSES))
and mul_1 = SPEC `x:num` (el 3 (CONJUNCTS MULT_CLAUSES))
and zero = SPEC `_0` NUMERAL and one = SPEC `BIT1 _0` NUMERAL;;
let digit_add_zero =                                (* x + _0 = x              *)
  TRANS (AP_TERM `(+) (x:num)` (SYM zero)) add_0
and digit_zero_add =                                (* _0 + x = x              *)
  TRANS (AP_THM (AP_TERM `(+):num->num->num` (SYM zero)) `x:num`) zero_add
and suc_x = ASSUME `SUC x = z`;;
law "digit_add_zero" digit_add_zero;;
law "digit_zero_add" digit_zero_add;;
law "digit_suc_add_zero" (TRANS (AP_TERM `SUC` digit_add_zero) suc_x);;
law "digit_suc_zero_add" (TRANS (AP_TERM `SUC` digit_zero_add) suc_x);;
law "digit_suc_zero" (clause ARITH_SUC `SUC _0`);;
law "digit_suc_0" (INST [`x:num`,`n:num`] (clause ARITH_SUC `SUC(BIT0 n)`));;
law "digit_suc_1"
 (TRANS (INST [`x:num`,`n:num`] (clause ARITH_SUC `SUC(BIT1 n)`))
        (AP_TERM `BIT0` suc_x));;

(* x * y = z |- x * BIT0 y = BIT0 z                                          *)
let prod_xy = ASSUME `x * y = z:num`;;
law "digit_mul_0"
 (TRANS (AP_TERM `( * ) (x:num)` (SPEC `y:num` BIT0))
  (TRANS (SPECL [`x:num`;`y:num`;`y:num`] LEFT_ADD_DISTRIB)
   (TRANS (SYM(SPEC `x * y:num` BIT0)) (AP_TERM `BIT0` prod_xy))));;
(* w + c = u, x * w = p, x * c = e, p + e = z |- x * u = z                   *)
law "digit_mul_split"
 (TRANS (AP_TERM `( * ) (x:num)` (SYM(ASSUME `w + c = u:num`)))
  (TRANS (SPECL [`x:num`;`w:num`;`c:num`] LEFT_ADD_DISTRIB)
   (TRANS (MK_COMB(AP_TERM `(+):num->num->num` (ASSUME `x * w = p:num`),
                   ASSUME `x * c = e:num`))
          (ASSUME `p + e = z:num`))));;
law "digit_mul_one"                                 (* x * BIT1 _0 = x         *)
 (TRANS (AP_TERM `( * ) (x:num)` (SYM one)) mul_1);;
law "digit_mul_zero"                                (* x * _0 = _0             *)
 (TRANS (AP_TERM `( * ) (x:num)` (SYM zero)) (TRANS mul_0 zero));;
law "digit_mul_comm"
 (TRANS (SPECL [`x:num`;`y:num`] MULT_SYM) (ASSUME `y * x = z:num`));;

(* The same for numerals: x + y = z |- NUMERAL x + NUMERAL y = NUMERAL z     *)
let numerals s op h =
  let num t = SPEC t NUMERAL in
  law s (TRANS (MK_COMB(AP_TERM op (num `x:num`),num `y:num`))
               (TRANS h (SYM(num `z:num`))));;
numerals "numeral_add" `(+):num->num->num` sum_xy;;
numerals "numeral_mul" `( * ):num->num->num` prod_xy;;

(* ------------------------------------------------------------------------- *)
(* Relations of num, int and real. In the texts below, @ stands for the      *)
(* type, & for the embedding of the natural numbers, which num does not      *)
(* have, and m, n, p for natural numbers.                                    *)
(* ------------------------------------------------------------------------- *)

let relations ty tac =
  let num = (ty = "num") in
  let text s =
    String.concat "" (map (fun c -> if c = "@" then ty
                                    else if c = "&" && num then "" else c)
                          (explode s)) in
  let law name s = rule (ty^"_"^name) (parse_term(text s)) tac in
  law "GE" "(x:@) >= y <=> y <= x";
  law "GT" "(x:@) > y <=> y < x";
  law "NOT_LE" "~((x:@) <= y) <=> y < x";
  law "NOT_LT" "~((x:@) < y) <=> y <= x";
  law "NOT_GE" "~((x:@) >= y) <=> x < y";
  law "NOT_GT" "~((x:@) > y) <=> x <= y";
  law "EQ_LE" "(x:@) = y ==> x <= y";
  law "EQ_GE" "(x:@) = y ==> y <= x";
  law "NE_1" "~((x:@) = y) /\\ ~(y < x) ==> x < y";
  law "NE_2" "~((x:@) = y) /\\ ~(x < y) ==> y < x";
  law "ANTI" "(x:@) <= y /\\ y <= x ==> x = y";
  (* the sum of two facts, and a multiple of one *)
  law "ADD" "(a:@) <= b /\\ c <= d ==> a + c <= b + d";
  law "MUL" "(a:@) <= b ==> &n * a <= &n * b";
  (* the end: the sum of all facts is false, or it is the goal *)
  law "FALSE_0" "(a:@) <= b /\\ a = b + &1 ==> F";
  law "FALSE" "(a:@) <= b /\\ a = (b + &p) + &1 ==> F";
  law "LE_0" "(a:@) <= b /\\ r + a = l + b ==> l <= r";
  law "LE" "(a:@) <= b /\\ r + a = (l + b) + &p ==> l <= r";
  law "LT_0" "(a:@) <= b /\\ r + a = (l + b) + &1 ==> l < r";
  law "LT" "(a:@) <= b /\\ r + a = ((l + b) + &p) + &1 ==> l < r";
  law "LE_ALONE" "(r:@) = l + &p ==> l <= r";
  law "LT_ALONE" "(r:@) = (l + &p) + &1 ==> l < r";
  if ty <> "real" then
    law "LT_LE" "(x:@) < y <=> x + &1 <= y"
  else
   (law "LT_LE" "(x:@) < y ==> x <= y";
    law "ADD_LT" "(a:@) < b /\\ c <= d ==> a + c < b + d";
    law "ADD_LE_LT" "(a:@) <= b /\\ c < d ==> a + c < b + d";
    law "ADD_LT_LT" "(a:@) < b /\\ c < d ==> a + c < b + d";
    law "MUL_LT" "(a:@) < b /\\ m + 1 = n ==> &n * a < &n * b";
    law "SFALSE_0" "(a:@) < b /\\ a = b ==> F";
    law "SFALSE" "(a:@) < b /\\ a = b + &p ==> F";
    law "SLE_0" "(a:@) < b /\\ r + a = l + b ==> l <= r";
    law "SLE" "(a:@) < b /\\ r + a = (l + b) + &p ==> l <= r";
    law "SLT_0" "(a:@) < b /\\ r + a = l + b ==> l < r";
    law "SLT" "(a:@) < b /\\ r + a = (l + b) + &p ==> l < r");;

let NONNEG =                                (* leaves out products of terms  *)
  let num = `:num` in
  fun ofn pos ->
    fun (asl,w) ->
      let vs = filter (fun v -> type_of v = num) (frees w) in
      (MAP_EVERY (fun v -> MP_TAC(SPEC v pos)) vs) (asl,w);;

(* The proofs for num unfold no other definitions than those of +, *, <= and *)
(* <, since a trace can do without subtraction or real numbers.              *)
let NUM_LAW_TAC =
  let cancel rest =
    let th = SPECL [`r:num`; rest; `a:num`] EQ_ADD_RCANCEL in
    DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o
                  GEN_REWRITE_RULE I [LE_EXISTS]) THEN
    SUBGOAL_THEN (mk_eq(`r:num`,rest)) SUBST1_TAC THENL
     [MATCH_MP_TAC(fst(EQ_IMP_RULE th)) THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ADD_AC] THEN NO_TAC;
      REWRITE_TAC[ADD_ASSOC; GSYM ADD1; LT_SUC_LE] THEN
      REWRITE_TAC[GSYM ADD_ASSOC; LE_ADD] THEN NO_TAC] in
  FIRST
   [REWRITE_TAC[GE; GT; NOT_LE; NOT_LT; GSYM ADD1; LE_SUC_LT] THEN NO_TAC;
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[GSYM ADD1; LT_SUC_LE; LE_REFL; LE_ADD] THEN NO_TAC;
    REWRITE_TAC[NOT_LT; LT_LE] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    NO_TAC;
    REWRITE_TAC[NOT_LT; LT_LE] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[EQ_SYM_EQ] THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    REWRITE_TAC[LE_ANTISYM] THEN NO_TAC;
    REWRITE_TAC[LE_ADD2] THEN NO_TAC;
    DISCH_TAC THEN ASM_REWRITE_TAC[LE_MULT_LCANCEL] THEN NO_TAC;
    DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN
    REWRITE_TAC[GSYM ADD1; LE_SUC_LT; LT_REFL; NOT_LT; LE_ADD;
                TAUT `(p ==> F) <=> ~p`] THEN NO_TAC;
    cancel `l + d:num`; cancel `(l + d) + p:num`; cancel `(l + d) + 1`;
    cancel `((l + d) + p) + 1`];;

relations "num" NUM_LAW_TAC;;
relations "int"
 (NONNEG `&` INT_POS THEN
  (INT_ARITH_TAC ORELSE
   REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_LE_LMUL THEN ASM_REWRITE_TAC[]));;
relations "real"
 (NONNEG `&` REAL_POS THEN
  (REAL_ARITH_TAC ORELSE
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
   (REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_LMUL THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN EXPAND_TAC "n" THEN
    REWRITE_TAC[GSYM ADD1; LT_0])));;

(* Natural numbers as integers or reals are not negative. *)
law "int_POS" (SPEC `n:num` INT_POS);;
law "real_POS" (SPEC `n:num` REAL_POS);;

(* ------------------------------------------------------------------------- *)
(* Congruences modulo n.                                                     *)
(* ------------------------------------------------------------------------- *)

by_rule "C_REFL" `(x:int == x) (mod n)`;;
by_rule "C_TRANS" `(x:int == y) (mod n) /\ (y == z) (mod n) ==> (x == z) (mod n)`;;
by_rule "C_SYM" `(x:int == y) (mod n) ==> (y == x) (mod n)`;;
by_rule "C_ADD"
 `(a:int == c) (mod n) /\ (b == d) (mod n) ==> (a + b == c + d) (mod n)`;;
by_rule "C_PROD"
 `(a:int == x) (mod n) /\ (b == y) (mod n) /\ (x * y == z) (mod n)
  ==> (a * b == z) (mod n)`;;
by_rule "C_COMM" `(x * y:int == z) (mod n) ==> (y * x == z) (mod n)`;;
rule "C_EQ" `x:int = y ==> (x == y) (mod n)`
 (DISCH_THEN SUBST1_TAC THEN CONV_TAC INTEGER_RULE);;

(* A factor z goes down to the atoms x, where it meets a coefficient c.      *)
by_rule "C_SCALE"
 `(z * a:int == c) (mod n) /\ (z * b == d) (mod n)
  ==> (z * (a + b) == c + d) (mod n)`;;
by_rule "C_LEAF" `(z * c:int == d) (mod n) ==> (z * (x * c) == x * d) (mod n)`;;
by_rule "C_SUBST"
 `(b:int == c) (mod n) /\ (s == z) (mod n) /\ (z * c == d) (mod n)
  ==> (s * b == d) (mod n)`;;
by_rule "C_VAR" `(s:int == z) (mod n) ==> (s * x == x * z) (mod n)`;;
by_rule "C_VAR1" `(x:int == x * &1) (mod n)`;;
by_rule "C_GIVEN" `(s:int == c) (mod n) ==> (x * c == x * s) (mod n)`;;

(* Remainders                                                                *)
let REM_TAC = REWRITE_TAC[GSYM INT_REM_EQ; INT_REM_REM];;
rule "C_REM" `(x == x rem n) (mod n)` REM_TAC;;
rule "C_REMC" `(x == c) (mod n) ==> (x rem n == c) (mod n)` REM_TAC;;

(* Forms of a term that the laws above fit                                   *)
by_arith "E_COMM" `x * y:int = y * x`;;
by_arith "E_ASSOC" `x * (y * z):int = (x * y) * z`;;
by_arith "E_NEG" `--(x:int) = --(&1) * x`;;
by_arith "E_NEGM" `--(x * y:int) = --x * y`;;
by_arith "E_SUB" `x - y:int = x + --y`;;

(* Order of summands: x and y are split into a part a for the left half of a *)
(* sum and a part b for the right one.                                       *)
by_arith "A_COMM" `x + y:int = y + x`;;
by_arith "A_AC4" `x:int = a + b /\ y = c + d ==> x + y = (a + c) + (b + d)`;;
by_arith "A_ACL" `x:int = a + b ==> x + y = (a + y) + b`;;
by_arith "A_ACR" `x:int = a + b ==> x + y = a + (b + y)`;;
by_arith "A_BCL" `y:int = a + b ==> x + y = (x + a) + b`;;
by_arith "A_BCR" `y:int = a + b ==> x + y = a + (x + b)`;;

(* ------------------------------------------------------------------------- *)
(* Literals modulo n, from equations between numerals without NUMERAL.       *)
(* ------------------------------------------------------------------------- *)

let by_digits s tm = rule s tm
 (REWRITE_TAC[NUMERAL; GSYM INT_OF_NUM_CLAUSES] THEN CONV_TAC INTEGER_RULE);;

by_digits "L_MUL"
 `z * c = p /\ q * n = m /\ m + d = p
  ==> (&(NUMERAL z) * &(NUMERAL c):int == &(NUMERAL d)) (mod &(NUMERAL n))`;;
by_digits "L_MUL0"
 `z * c = d
  ==> (&(NUMERAL z) * &(NUMERAL c):int == &(NUMERAL d)) (mod &(NUMERAL n))`;;
by_digits "L_RED"
 `q * n = m /\ m + d = p
  ==> (&(NUMERAL p):int == &(NUMERAL d)) (mod &(NUMERAL n))`;;
by_digits "L_NEG"
 `a + b = n ==> (--(&(NUMERAL a)):int == &(NUMERAL b)) (mod &(NUMERAL n))`;;
by_rule "L_NEGC" `(a:int == b) (mod n) /\ (--b == c) (mod n) ==> (--a == c) (mod n)`;;

(* ------------------------------------------------------------------------- *)
(* Powers of a number g modulo n, with digits for the exponents.             *)
(* ------------------------------------------------------------------------- *)

let REFL_TAC' = REWRITE_TAC[INTEGER_RULE `(x:int == x) (mod n)`];;
rule "P_ONE" `((x:int) pow (NUMERAL(BIT1 _0)) == x) (mod n)`
 (REWRITE_TAC[INT_POW_1] THEN REFL_TAC');;
rule "P_ZERO" `((x:int) pow (NUMERAL _0) == &1) (mod n)`
 (REWRITE_TAC[INT_POW] THEN REFL_TAC');;
rule "P_NUM"
 `(&(NUMERAL b) pow (NUMERAL e) == (c:int)) (mod &(NUMERAL n))
  ==> (&((NUMERAL b EXP NUMERAL e) MOD NUMERAL n) == c) (mod &(NUMERAL n))`
 (REWRITE_TAC[GSYM INT_OF_NUM_REM; GSYM INT_OF_NUM_POW] THEN REM_TAC);;

(* P_ADD: g^i == a, g^j == b, i + j = k, g^k == c |- a * b == c              *)
(* P_MUL: g^i == a, g^j == b, i + j = k, a * b == c |- g^k == c              *)
let c_mul = premises(INTEGER_RULE
 `(a:int == c) (mod n) /\ (b == d) (mod n) ==> (a * b == c * d) (mod n)`)
and c_sym = assoc "C_SYM" !laws and c_trans = assoc "C_TRANS" !laws;;
let p_add,p_mul =
  let u = `u:int` and v = `v:int` and pow t = mk_comb(`(pow) (g:int)`,mk_comb(`NUMERAL`,t)) in
  let uv =                                          (* u == a, v == b |- u * v == a * b *)
    INST [u,`a:int`; `a:int`,`c:int`; v,`b:int`; `b:int`,`d:int`] c_mul in
  let xy = [`u * v:int`,`x:int`; `a * b:int`,`y:int`] in
  let back = PROVE_HYP uv (INST xy c_sym)
  and trans x y = INST [x,`x:int`; y,`y:int`; `c:int`,`z:int`] c_trans in
  let ij = INST [pow `i:num`,u; pow `j:num`,v] in
  let add = prove(`i + j = k ==> NUMERAL i + NUMERAL j = NUMERAL k`,
                  REWRITE_TAC[NUMERAL]) in
  let g_k = TRANS (SYM(SPECL [`g:int`;`NUMERAL i`;`NUMERAL j`] INT_POW_ADD))
                  (AP_TERM `(pow) (g:int)` (UNDISCH add)) in
  let eq = AP_THM (AP_THM (AP_TERM `(==):int->int->(int->int->bool)->bool` g_k)
                          `c:int`) `(mod n):int->int->bool` in
  PROVE_HYP (EQ_MP (SYM eq) (ASSUME(rand(concl eq))))
            (ij (PROVE_HYP back (trans `a * b:int` `u * v:int`))),
  EQ_MP eq (ij (PROVE_HYP uv (trans `u * v:int` `a * b:int`)));;
law "P_ADD" p_add;;
law "P_MUL" p_mul;;

(* If g^m == 1, exponents count modulo m.                                    *)
let POW_ONE = prove
 (`!q. (x:int == &1) (mod n) ==> (x pow q == &1) (mod n)`,
  INDUCT_TAC THEN REWRITE_TAC[INT_POW] THEN REFL_TAC' THEN
  DISCH_THEN(fun th -> POP_ASSUM(MP_TAC o C MATCH_MP th) THEN MP_TAC th) THEN
  CONV_TAC INTEGER_RULE);;
let p_per =
  let one = ASSUME `((g:int) pow (NUMERAL m) == &1) (mod n)`
  and rest = ASSUME `((g:int) pow (NUMERAL r) == c) (mod n)` in
  let prod = INTEGER_RULE
   `!a b c n:int. (a == &1) (mod n) /\ (b == c) (mod n) ==> (a * b == c) (mod n)` in
  let th = MATCH_MP prod (CONJ (SPEC `NUMERAL q` (MATCH_MP POW_ONE one)) rest) in
  let e = prove
   (`m * q = p ==> p + r = e
     ==> ((g:int) pow NUMERAL m) pow NUMERAL q * g pow NUMERAL r =
         (g:int) pow NUMERAL e`,
    REWRITE_TAC[NUMERAL] THEN REPEAT(DISCH_THEN(SUBST1_TAC o SYM)) THEN
    REWRITE_TAC[INT_POW_ADD; INT_POW_POW]) in
  EQ_MP (AP_THM (AP_THM (AP_TERM `(==):int->int->(int->int->bool)->bool` (UNDISCH_ALL e))
                        `c:int`) `(mod n):int->int->bool`) th;;
law "P_PER" p_per;;

by_rule "P_LEFT"
 `(b:int == y) (mod n) /\ (h * y == z) (mod n) ==> (h * b == z) (mod n)`;;

(* The same as P_ADD if the second factor is h times a power of g.           *)
let p_cos =
  let e = prove
   (`i + j = k ==> (g:int) pow NUMERAL i * h * g pow NUMERAL j = h * g pow NUMERAL k`,
    REWRITE_TAC[NUMERAL] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[INT_POW_ADD] THEN CONV_TAC INT_ARITH) in
  let th = premises(INTEGER_RULE
   `(u:int == a) (mod n) /\ (v == b) (mod n) /\ (w == c) (mod n) /\ u * v = w
    ==> (a * b == c) (mod n)`) in
  PROVE_HYP (UNDISCH e)
   (INST [`(g:int) pow NUMERAL i`,`u:int`; `h * (g:int) pow NUMERAL j`,`v:int`;
          `h * (g:int) pow NUMERAL k`,`w:int`] th);;
law "P_COS" p_cos;;

(* ------------------------------------------------------------------------- *)
(* Nested sums as sums of powers: composition of functions, and digits       *)
(* without the constant NUMERAL.                                             *)
(* ------------------------------------------------------------------------- *)

needs "Library/isum.ml";;

law "O_APPLY" (SPEC_ALL o_THM);;                    (* (f o g) x = f (g x)   *)
law "D_NUMERAL" (SYM(SPEC `n:num` NUMERAL));;       (* n = NUMERAL n         *)
law "D_ZERO"                                        (* BIT0 _0 = _0          *)
 (find (fun th -> aconv (lhand(concl th)) `BIT0 _0`) (CONJUNCTS ARITH_ZERO));;

(* ------------------------------------------------------------------------- *)
(* Numbers of the form a + b * j.                                            *)
(* ------------------------------------------------------------------------- *)

rule "N_VAR" `j = 0 + 1 * j` (REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES]);;
rule "N_CONST" `x = a ==> x = a + 0 * j`
 (DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ADD_CLAUSES; MULT_CLAUSES]);;
let LINEAR_TAC =
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2
   (CONJUNCTS_THEN SUBST1_TAC) (SUBST1_TAC o SYM)) (SUBST1_TAC o SYM)) THEN
  REWRITE_TAC[LEFT_ADD_DISTRIB; RIGHT_ADD_DISTRIB] THEN
  REWRITE_TAC[ADD_AC; MULT_AC];;
rule "N_ADD"
 `((x = a + b * j /\ y = c + d * j) /\ a + c = e) /\ b + d = f
  ==> x + y = e + f * j` LINEAR_TAC;;
rule "N_MUL"
 `((x = a + b * j /\ y = k) /\ a * k = e) /\ b * k = f
  ==> x * y = e + f * j` LINEAR_TAC;;
rule "N_LMUL"
 `((y = k /\ x = a + b * j) /\ k * a = e) /\ k * b = f
  ==> y * x = e + f * j` LINEAR_TAC;;

(* ------------------------------------------------------------------------- *)
(* Weights c * z pow j modulo n.                                             *)
(* ------------------------------------------------------------------------- *)

let CONG_POW = prove
 (`!j. (x:int == y) (mod n) ==> (x pow j == y pow j) (mod n)`,
  INDUCT_TAC THEN REWRITE_TAC[INT_POW] THENL
   [DISCH_TAC THEN CONV_TAC INTEGER_RULE; ALL_TAC] THEN
  DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o C MATCH_MP
   (ASSUME `(x:int == y) (mod n)`)) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE);;

rule "W_POW"
 `e = a + b * j /\ ((x:int) pow a == c) (mod n) /\ (x pow b == z) (mod n)
  ==> (x pow e == c * z pow j) (mod n)`
 (DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC (CONJUNCTS_THEN2 MP_TAC
   (MP_TAC o SPEC `j:num` o MATCH_MP CONG_POW))) THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_POW] THEN CONV_TAC INTEGER_RULE);;
by_rule "W_MUL"
 `(u:int == s) (mod n) /\ (v == c * w) (mod n) /\ (s * c == d) (mod n)
  ==> (u * v == d * w) (mod n)`;;
by_rule "W_RMUL"
 `(u:int == s) (mod n) /\ (v == c * w) (mod n) /\ (s * c == d) (mod n)
  ==> (v * u == d * w) (mod n)`;;
let TERM_TAC =
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN SUBST1_TAC) MP_TAC) THEN
  CONV_TAC INTEGER_RULE;;
rule "W_TERM"
 `(f = x * v:int /\ g = x) /\ (v == w) (mod n) ==> (f == g * w) (mod n)`
 TERM_TAC;;
rule "W_RTERM"
 `(f = v * x:int /\ g = x) /\ (v == w) (mod n) ==> (f == g * w) (mod n)`
 TERM_TAC;;

(* ------------------------------------------------------------------------- *)
(* Sums of g i * (c * z pow i) for i = 0, .., k. The even and the odd terms  *)
(* are sums of the same kind, with half as many terms.                       *)
(* ------------------------------------------------------------------------- *)

let ISUM_CLAUSES =
  REWRITE_RULE[GSYM isum; NEUTRAL_INT_ADD]
   (MATCH_MP ITERATE_CLAUSES_NUMSEG MONOIDAL_INT_ADD);;
let ISUM_ZERO = prove
 (`!f. isum (0..0) f = f 0`,
  REWRITE_TAC[ISUM_CLAUSES]);;
let ISUM_SUC = prove
 (`!n f. isum (0..SUC n) f = isum (0..n) f + f(SUC n)`,
  REWRITE_TAC[ISUM_CLAUSES; LE_0]);;

let ISUM_CONG = prove
 (`!k f g. (!i. (f i == g i) (mod n))
           ==> (isum (0..k) f == isum (0..k) g) (mod n)`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ISUM_ZERO; ISUM_SUC] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(a:int == c) (mod n) /\ (b == d) (mod n) ==> (a + b == c + d) (mod n)`) THEN
  ASM_SIMP_TAC[]);;

let ISUM_HALVES = prove
 (`!k f. isum (0..SUC(k + k)) f =
         isum (0..k) (\i. f(i + i)) + isum (0..k) (\i. f(SUC(i + i)))`,
  INDUCT_TAC THEN GEN_TAC THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; ISUM_SUC; ISUM_ZERO] THEN
  REWRITE_TAC[INT_ADD_AC]);;

let ISUM_SCALE = prove
 (`!k (s:int) f. s * isum (0..k) f = isum (0..k) (\i. s * f i)`,
  INDUCT_TAC THEN REPEAT GEN_TAC THEN
  ASM_REWRITE_TAC[ISUM_ZERO; ISUM_SUC; INT_ADD_LDISTRIB]);;

let POW_HALF = prove
 (`!i. (z * z == y) (mod n) ==> ((y:int) pow i == z pow (i + i)) (mod n)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o SPEC `i:num` o MATCH_MP CONG_POW) THEN
  REWRITE_TAC[INT_POW_ADD; INT_POW_MUL] THEN CONV_TAC INTEGER_RULE);;

law "S_TERMS" (prove
 (`(\i. (f i == g i * (c * z pow i)) (mod n)) = (\i. T)
   ==> (isum (0..NUMERAL k) f ==
        isum (0..NUMERAL k) (\i. g i * (c * z pow i))) (mod n)`,
  REWRITE_TAC[FUN_EQ_THM] THEN DISCH_TAC THEN
  MATCH_MP_TAC ISUM_CONG THEN ASM_REWRITE_TAC[]));;

(* The program does not read a named theorem with a bound variable in a      *)
(* hypothesis. So what is said about sums stays in front of an implication.  *)
let undisch k th = funpow k UNDISCH (PURE_REWRITE_RULE[GSYM IMP_IMP] th);;

law "S_SCALE" (undisch 1 (prove
 (`(s * c == d) (mod n) /\
   (b == isum (0..NUMERAL k) (\i. g i * (c * z pow i))) (mod n)
   ==> (s * b == isum (0..NUMERAL k) (\i. g i * (d * z pow i))) (mod n)`,
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(s * t:int == u) (mod n) ==> (b == t) (mod n) ==> (s * b == u) (mod n)`) THEN
  REWRITE_TAC[ISUM_SCALE] THEN MATCH_MP_TAC ISUM_CONG THEN
  GEN_TAC THEN REWRITE_TAC[] THEN POP_ASSUM MP_TAC THEN
  CONV_TAC INTEGER_RULE)));;

let ISUM_PAIR = prove
 (`isum (0..NUMERAL(BIT1 _0)) f = f 0 + f 1`,
  REWRITE_TAC[ONE; ISUM_SUC; ISUM_ZERO]);;
let BIT_PAIR = prove
 (`((g:num->A) o BIT0) _0 = g 0 /\ (g o BIT1) _0 = g 1`,
  REWRITE_TAC[o_THM; NUMERAL; ARITH_ZERO]);;
let NUMERAL_HALF = prove
 (`NUMERAL(BIT1 k) = SUC(NUMERAL k + NUMERAL k)`,
  REWRITE_TAC[NUMERAL; BIT1]);;

rule "S_PAIR"
 `((g o BIT0) _0 = a /\ (g o BIT1) _0 = b) /\ (c * z == d) (mod n)
  ==> (a * c + b * d ==
       isum (0..NUMERAL(BIT1 _0)) (\i. g i * (c * z pow i))) (mod n)`
 (REWRITE_TAC[ISUM_PAIR; BIT_PAIR; INT_POW; INT_POW_1] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN(SUBST1_TAC o SYM)) MP_TAC) THEN
  CONV_TAC INTEGER_RULE);;

law "S_NODE" (undisch 2 (prove
 (`((c * z == d) (mod n) /\ (z * z == y) (mod n)) /\
   (a == isum (0..NUMERAL k) (\i. (g o BIT0) i * (c * y pow i))) (mod n) /\
   (b == isum (0..NUMERAL k) (\i. (g o BIT1) i * (d * y pow i))) (mod n)
   ==> (a + b ==
        isum (0..NUMERAL(BIT1 k)) (\i. g i * (c * z pow i))) (mod n)`,
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC MP_TAC) THEN
  REWRITE_TAC[NUMERAL_HALF; ISUM_HALVES] THEN
  MATCH_MP_TAC(INTEGER_RULE
   `(s == u) (mod n) /\ (t == v) (mod n)
    ==> (a:int == s) (mod n) /\ (b == t) (mod n)
        ==> (a + b == u + v) (mod n)`) THEN
  CONJ_TAC THEN MATCH_MP_TAC ISUM_CONG THEN GEN_TAC THEN
  REWRITE_TAC[o_THM; BIT0; BIT1; INT_POW] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o MATCH_MP POW_HALF) THEN
  POP_ASSUM MP_TAC THEN CONV_TAC INTEGER_RULE)));;

(* ------------------------------------------------------------------------- *)
(* Words: the number of bits of a type.                                      *)
(* ------------------------------------------------------------------------- *)

needs "Library/words.ml";;

let NUMERAL_TAC =
  SUBST1_TAC(TRANS (SPEC `BIT0 n` NUMERAL) (SPEC `n:num` BIT0)) THEN
  SUBST1_TAC(TRANS (SPEC `BIT1 n` NUMERAL) (SPEC `n:num` BIT1));;
rule "W_ONE" `dimindex(:1) = NUMERAL(BIT1 _0)` (REWRITE_TAC[DIMINDEX_1]);;
rule "W_BIT0" `dimindex(:N) = NUMERAL n ==> dimindex(:N tybit0) = NUMERAL(BIT0 n)`
 (DISCH_TAC THEN ASM_REWRITE_TAC[DIMINDEX_TYBIT0] THEN
  SUBST1_TAC(SPEC `n:num` NUMERAL) THEN NUMERAL_TAC THEN ARITH_TAC);;
rule "W_BIT1" `dimindex(:N) = NUMERAL n ==> dimindex(:N tybit1) = NUMERAL(BIT1 n)`
 (DISCH_TAC THEN ASM_REWRITE_TAC[DIMINDEX_TYBIT1] THEN
  SUBST1_TAC(SPEC `n:num` NUMERAL) THEN NUMERAL_TAC THEN ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Words: sums x # (y # (.. # 0)) and products x & (y & (.. & ~0)), and laws *)
(* to begin one, to end one and to merge two of them.                        *)
(* ------------------------------------------------------------------------- *)

let BOOLE_TAC =
  REPEAT STRIP_TAC THEN REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN
  CONV_TAC WORD_BITWISE_RULE;;
rule "X_LEFT" `word_xor (x:N word) y = z ==> word_xor (word_xor a x) y = word_xor a z` BOOLE_TAC;;
rule "X_RIGHT" `word_xor (x:N word) y = z ==> word_xor x (word_xor a y) = word_xor a z` BOOLE_TAC;;
rule "X_BOTH" `word_xor (x:N word) y = z ==> word_xor (word_xor a x) (word_xor a y) = z` BOOLE_TAC;;
rule "X_ZERO" `word_xor (x:N word) (word 0) = x` BOOLE_TAC;;
rule "X_ZERO_LEFT" `word_xor (word 0) (x:N word) = x` BOOLE_TAC;;
rule "X_END" `x:N word = word_xor x (word 0)` BOOLE_TAC;;
rule "A_LEFT" `word_and (x:N word) y = z ==> word_and (word_and a x) y = word_and a z` BOOLE_TAC;;
rule "A_RIGHT" `word_and (x:N word) y = z ==> word_and x (word_and a y) = word_and a z` BOOLE_TAC;;
rule "A_BOTH" `word_and (x:N word) y = z ==> word_and (word_and a x) (word_and a y) = word_and a z` BOOLE_TAC;;
rule "A_ONES" `word_and (x:N word) (word_not(word 0)) = x` BOOLE_TAC;;
rule "A_ONES_LEFT" `word_and (word_not(word 0)) (x:N word) = x` BOOLE_TAC;;
rule "A_END" `x:N word = word_and x (word_not(word 0))` BOOLE_TAC;;
rule "A_ZERO" `word_and (x:N word) (word 0) = word 0`
 (REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_0]);;
rule "A_ZERO_LEFT" `word_and (word 0) (x:N word) = word 0`
 (REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_AND; BIT_WORD_0]);;
rule "N_LEFT" `word_xor (x:N word) y = z ==> word_xor (word_not x) y = word_not z` BOOLE_TAC;;
rule "N_RIGHT" `word_xor (x:N word) y = z ==> word_xor x (word_not y) = word_not z` BOOLE_TAC;;
rule "N_BOTH" `word_xor (x:N word) y = z ==> word_xor (word_not x) (word_not y) = z` BOOLE_TAC;;
rule "N_NOT" `word_not(word_not (x:N word)) = x` BOOLE_TAC;;
rule "N_OR" `word_or (x:N word) y = word_not(word_and (word_not x) (word_not y))` BOOLE_TAC;;

(* ------------------------------------------------------------------------- *)
(* Words: rotations.                                                         *)
(* ------------------------------------------------------------------------- *)

let ROL_TAC =
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_ROL; BIT_WORD_XOR; BIT_WORD_AND;
              BIT_WORD_OR; BIT_WORD_NOT] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(TAUT `p ==> (p /\ q <=> q)`) THEN ASM_ARITH_TAC;;
rule "R_XOR" `word_rol (word_xor (x:N word) y) k = word_xor (word_rol x k) (word_rol y k)` ROL_TAC;;
rule "R_AND" `word_rol (word_and (x:N word) y) k = word_and (word_rol x k) (word_rol y k)` ROL_TAC;;
rule "R_OR" `word_rol (word_or (x:N word) y) k = word_or (word_rol x k) (word_rol y k)` ROL_TAC;;
rule "R_NOT" `word_rol (word_not (x:N word)) k = word_not(word_rol x k)` ROL_TAC;;
rule "R_ZERO" `word_rol (x:N word) 0 = x`
 (REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_ROL; MOD_0; SUB_0; CONJUNCT1 LT] THEN
  SIMP_TAC[]);;
rule "R_NIL" `word_rol (word 0:N word) k = word 0`
 (REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_ROL; BIT_WORD_0] THEN MESON_TAC[]);;
rule "R_ONES" `word_rol (word_not(word 0):N word) k = word_not(word 0)`
 (REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_ROL; BIT_WORD_NOT; BIT_WORD_0] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;
rule "R_ADD" `j + k = m ==> word_rol (word_rol (x:N word) j) k = word_rol x m`
 (REWRITE_TAC[WORD_ROL_COMPOSE] THEN DISCH_THEN SUBST1_TAC THEN REFL_TAC);;
rule "R_WRAP" `dimindex(:N) = n /\ j + k = e /\ n + m = e
  ==> word_rol (word_rol (x:N word) j) k = word_rol x m`
 (REWRITE_TAC[WORD_ROL_COMPOSE] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC WORD_ROL_PERIODIC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN CONV_TAC NUMBER_RULE);;
rule "R_MOD" `dimindex(:N) = n /\ a * n = e /\ e + m = k ==> word_rol (x:N word) k = word_rol x m`
 (STRIP_TAC THEN MATCH_MP_TAC WORD_ROL_PERIODIC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN CONV_TAC NUMBER_RULE);;
rule "R_ROR_MOD" `dimindex(:N) = n /\ a * n = e /\ e + m = k ==> word_ror (x:N word) k = word_ror x m`
 (STRIP_TAC THEN MATCH_MP_TAC WORD_ROR_PERIODIC THEN ASM_REWRITE_TAC[] THEN
  REPEAT(FIRST_X_ASSUM(SUBST1_TAC o SYM)) THEN CONV_TAC NUMBER_RULE);;
rule "R_ROR" `dimindex(:N) = n /\ j + k = n ==> word_ror (x:N word) j = word_rol x k`
 (STRIP_TAC THEN MP_TAC(ISPECL [`x:N word`; `j:num`] WORD_ROR_ROL) THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `j <= n /\ n - j:num = k`
   (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;
rule "R_ROR_ZERO" `word_ror (x:N word) 0 = x`
 (REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_ROR; MOD_0; SUB_0; ADD_CLAUSES] THEN
  SIMP_TAC[]);;
rule "R_OR_SHIFTS" `dimindex(:N) = n /\ i + j = n
  ==> word_or (word_shl (x:N word) i) (word_ushr x j) = word_rol x i`
 (STRIP_TAC THEN MP_TAC(ISPECL [`x:N word`; `i:num`] WORD_ROL_SHIFTS) THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `i <= n /\ n - i:num = j`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN REFL_TAC]);;
rule "R_XOR_SHIFTS" `dimindex(:N) = n /\ i + j = n
  ==> word_xor (word_shl (x:N word) i) (word_ushr x j) = word_rol x i`
 (STRIP_TAC THEN MP_TAC(ISPECL [`x:N word`; `i:num`] WORD_ROL_SHIFTS) THEN
  ASM_REWRITE_TAC[] THEN SUBGOAL_THEN `i <= n /\ n - i:num = j`
   (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_XOR; BIT_WORD_OR; BIT_WORD_SHL; BIT_WORD_USHR] THEN
  X_GEN_TAC `b:num` THEN DISCH_TAC THEN ASM_CASES_TAC `i:num <= b` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`x:N word`; `b + j:num`] BIT_TRIVIAL) THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN(fun th -> REWRITE_TAC[th])]);;
rule "R_OR_SWAP" `word_or (x:N word) y = word_or y x` BOOLE_TAC;;
rule "R_XOR_SWAP" `word_xor (x:N word) y = word_xor y x` BOOLE_TAC;;

(* ------------------------------------------------------------------------- *)
(* Words: fields. `word_subword x (p,k):(K)word` has the k bits of x from p  *)
(* on.                                                                       *)
(* ------------------------------------------------------------------------- *)

let FIELD_TAC =
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_ZX; BIT_WORD_USHR;
              BIT_WORD_SHL; BIT_WORD_JOIN; BIT_WORD_DUPLICATE; BIT_WORD_0;
              BIT_WORD_XOR; BIT_WORD_AND; BIT_WORD_OR; BIT_WORD_NOT] THEN
  ASM_REWRITE_TAC[ARITH_RULE `i < MIN a b <=> i < a /\ i < b`; ADD_CLAUSES] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i:num < k` THEN ASM_REWRITE_TAC[];;
(* from equations between numbers of bits *)
let SAME_BIT_TAC = AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;;
let IN_RANGE p = SUBGOAL_THEN p ASSUME_TAC THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];;

rule "S_XOR" `word_subword (word_xor (x:N word) y) (p,k):K word
  = word_xor (word_subword x (p,k)) (word_subword y (p,k))`
 (REWRITE_TAC[WORD_SUBWORD_XOR; WORD_SUBWORD_AND; WORD_SUBWORD_OR]);;
rule "S_AND" `word_subword (word_and (x:N word) y) (p,k):K word
  = word_and (word_subword x (p,k)) (word_subword y (p,k))`
 (REWRITE_TAC[WORD_SUBWORD_XOR; WORD_SUBWORD_AND; WORD_SUBWORD_OR]);;
rule "S_OR" `word_subword (word_or (x:N word) y) (p,k):K word
  = word_or (word_subword x (p,k)) (word_subword y (p,k))`
 (REWRITE_TAC[WORD_SUBWORD_XOR; WORD_SUBWORD_AND; WORD_SUBWORD_OR]);;
rule "S_NOT" `dimindex(:N) = n /\ dimindex(:K) = k /\ p + k = e /\ e + d = n
  ==> word_subword (word_not (x:N word)) (p,k):K word = word_not(word_subword x (p,k))`
 (FIELD_TAC THEN IN_RANGE `p + i:num < n`);;
rule "S_ROL" `dimindex(:N) = n /\ dimindex(:K) = k /\ s + j = p /\ p + k = e /\ e + d = n
  ==> word_subword (word_rol (x:N word) j) (p,k):K word = word_subword x (s,k)`
 (FIELD_TAC THENL
   [ASM_REWRITE_TAC[BIT_WORD_ROL] THEN
    SUBGOAL_THEN `j MOD n = j` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    IN_RANGE `~(p + i:num < j) /\ p + i < n` THEN SAME_BIT_TAC;
    ASM_ARITH_TAC]);;
rule "S_ROL_BACK" `dimindex(:N) = n /\ dimindex(:K) = k /\ s + j = e /\ n + p = e /\
     p + k = f /\ f + d = j /\ j + c = n
  ==> word_subword (word_rol (x:N word) j) (p,k):K word = word_subword x (s,k)`
 (FIELD_TAC THENL
   [ASM_REWRITE_TAC[BIT_WORD_ROL] THEN
    ASM_CASES_TAC `c = 0` THENL
     [SUBGOAL_THEN `j:num = n` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[MOD_REFL] THEN IN_RANGE `~(p + i:num < 0) /\ p + i < n` THEN SAME_BIT_TAC;
      SUBGOAL_THEN `j MOD n = j` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
      IN_RANGE `p + i:num < j` THEN SAME_BIT_TAC];
    ASM_ARITH_TAC]);;
rule "S_SUB" `dimindex(:M) = m /\ q + p = s /\ p + k = e /\ e + a = l /\ e + b = m
  ==> word_subword (word_subword (x:N word) (q,l):M word) (p,k):K word = word_subword x (s,k)`
 (FIELD_TAC THEN IN_RANGE `p + i:num < l /\ p + i < m` THEN SAME_BIT_TAC);;
rule "S_TRIM" `dimindex(:K) = k /\ k + d = l
  ==> word_subword (x:N word) (q,l):K word = word_subword x (q,k)`
 (FIELD_TAC THEN IN_RANGE `i:num < l`);;
rule "S_FULL" `dimindex(:N) = n ==> word_subword (x:N word) (0,n):N word = x`
 (REPEAT STRIP_TAC THEN MATCH_MP_TAC WORD_SUBWORD_TRIVIAL THEN ASM_ARITH_TAC);;
rule "S_ZX" `dimindex(:K) = k ==> word_zx (x:N word):K word = word_subword x (0,k)`
 FIELD_TAC;;
rule "S_USHR" `dimindex(:N) = k ==> word_ushr (x:N word) j = word_subword x (j,k)`
 (FIELD_TAC THENL [REWRITE_TAC[ADD_SYM]; ASM_ARITH_TAC]);;
rule "S_SHL" `dimindex(:N) = n /\ s + j = p /\ p + k = e /\ e + d = n
  ==> word_subword (word_shl (x:N word) j) (p,k):K word = word_subword x (s,k)`
 (FIELD_TAC THEN IN_RANGE `j <= p + i /\ p + i:num < n` THEN SAME_BIT_TAC);;
rule "S_TWICE" `word_add (x:N word) x = word_shl x 1`
 (REWRITE_TAC[word_add; modular; word_shl; EXP_1; ONCE_REWRITE_RULE[MULT_SYM] MULT_2]);;
rule "S_LOW" `dimindex(:N) = n /\ dimindex(:P) = w /\ p + k = e /\ e + a = n /\ e + b = w
  ==> word_subword (word_join (y:M word) (x:N word):P word) (p,k):K word = word_subword x (p,k)`
 (FIELD_TAC THEN IN_RANGE `p + i:num < w /\ p + i < n`);;
rule "S_HIGH" `dimindex(:N) = n /\ dimindex(:P) = w /\ n + s = p /\ p + k = e /\ e + b = w
  ==> word_subword (word_join (x:M word) (y:N word):P word) (p,k):K word = word_subword x (s,k)`
 (FIELD_TAC THEN IN_RANGE `p + i:num < w /\ ~(p + i < n)` THEN SAME_BIT_TAC);;
rule "S_TURN" `dimindex(:N) = n /\ dimindex(:P) = w /\ p + j = n /\ p + n = e /\ e + b = w
  ==> word_subword (word_join (x:N word) x:P word) (p,n):N word = word_rol x j`
 (REPEAT STRIP_TAC THEN
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD_JOIN; BIT_WORD_ROL] THEN
  ASM_REWRITE_TAC[ARITH_RULE `i < MIN a b <=> i < a /\ i < b`] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN ASM_CASES_TAC `j:num = n` THENL
   [ASM_REWRITE_TAC[MOD_REFL; CONJUNCT1 LT; SUB_0] THEN
    IN_RANGE `p + i:num < w /\ p + i < n` THEN SAME_BIT_TAC;
    SUBGOAL_THEN `j MOD n = j` SUBST1_TAC THENL [MATCH_MP_TAC MOD_LT THEN ASM_ARITH_TAC; ALL_TAC] THEN
    IN_RANGE `p + i:num < w` THEN ASM_CASES_TAC `i:num < j` THENL
     [IN_RANGE `p + i:num < n` THEN ASM_REWRITE_TAC[] THEN SAME_BIT_TAC;
      IN_RANGE `~(p + i:num < n)` THEN ASM_REWRITE_TAC[] THEN SAME_BIT_TAC]]);;
rule "S_COPY" `dimindex(:N) = n /\ dimindex(:P) = w /\ a * n = c /\ c + s = p /\ s + k = e /\ e + b = n /\ p + k = f /\ f + d = w
  ==> word_subword (word_duplicate (x:N word):P word) (p,k):K word = word_subword x (s,k)`
 (FIELD_TAC THEN IN_RANGE `p + i:num < w` THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC MOD_UNIQ THEN EXISTS_TAC `a:num` THEN ASM_ARITH_TAC);;
rule "Z_SHL" `p + k = e /\ e + d = j ==> word_subword (word_shl (x:N word) j) (p,k):K word = word 0`
 (FIELD_TAC THEN IN_RANGE `~(j <= p + i:num)`);;
rule "Z_NIL" `word_subword (word 0:N word) (p,k):K word = word 0` FIELD_TAC;;
rule "Z_SUB" `l + d = p ==> word_subword (word_subword (x:N word) (q,l):M word) (p,k):K word = word 0`
 (FIELD_TAC THEN IN_RANGE `~(p + i:num < l)`);;
rule "Z_END" `dimindex(:N) = n /\ q + p = s /\ n + d = s
  ==> word_subword (word_subword (x:N word) (q,l):M word) (p,k):K word = word 0`
 (FIELD_TAC THEN MATCH_MP_TAC(TAUT `~q ==> ~(p /\ q)`) THEN
  MATCH_MP_TAC(REWRITE_RULE[] BIT_TRIVIAL) THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Words: literals. The digits of n from p on are those of m if              *)
(* n DIV 2 EXP p = m. If k zeros come first and then the digits of u,        *)
(* m = 2 EXP k * u; if it is k ones, m + 1 = 2 EXP k * (u + 1).              *)
(* ------------------------------------------------------------------------- *)

rule "L_FIRST" `NUMERAL n DIV 2 EXP 0 = n`
 (SUBST1_TAC(SPEC `n:num` NUMERAL) THEN REWRITE_TAC[EXP; DIV_1]);;
rule "L_ZERO" `BIT0 m = 2 EXP 1 * m`
 (SUBST1_TAC(SPEC `m:num` BIT0) THEN REWRITE_TAC[EXP_1] THEN ARITH_TAC);;
rule "L_ONE" `BIT1 m + 1 = 2 EXP 1 * (m + 1)`
 (SUBST1_TAC(SPEC `m:num` BIT1) THEN REWRITE_TAC[EXP_1] THEN ARITH_TAC);;
rule "L_ZEROS" `m = 2 EXP i * u /\ u = 2 EXP j * v /\ i + j = k ==> m = 2 EXP k * v`
 (REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EXP_ADD; MULT_ASSOC]);;
rule "L_ONES" `m + 1 = 2 EXP i * (u + 1) /\ u + 1 = 2 EXP j * (v + 1) /\ i + j = k
  ==> m + 1 = 2 EXP k * (v + 1)`
 (REPEAT(DISCH_THEN(CONJUNCTS_THEN2 SUBST1_TAC MP_TAC)) THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[EXP_ADD; MULT_ASSOC]);;
law "L_END" (REWRITE_RULE[SPEC `_0` NUMERAL] (prove(`0 = 2 EXP k * 0`,REWRITE_TAC[MULT_CLAUSES])));;
rule "L_SKIP0" `n DIV 2 EXP p = m /\ m = 2 EXP k * u /\ p + k = q ==> n DIV 2 EXP q = u`
 (STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN MATCH_MP_TAC DIV_MULT THEN
  REWRITE_TAC[EXP_EQ_0; ARITH_EQ]);;
let ONES_DIV = prove
 (`!i j m v. m + 1 = 2 EXP (i + j) * (v + 1) ==> m DIV 2 EXP i + 1 = 2 EXP j * (v + 1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[EXP_ADD; GSYM MULT_ASSOC] THEN
  SPEC_TAC(`2 EXP j * (v + 1)`,`x:num`) THEN GEN_TAC THEN
  STRUCT_CASES_TAC(SPEC `x:num` num_CASES) THENL [REWRITE_TAC[MULT_CLAUSES] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ADD1; EQ_ADD_RCANCEL] THEN MATCH_MP_TAC DIV_UNIQ THEN
  EXISTS_TAC `2 EXP i - 1` THEN
  MP_TAC(SPECL [`2`; `i:num`] EXP_EQ_0) THEN REWRITE_TAC[ARITH_EQ] THEN
  FIRST_X_ASSUM MP_TAC THEN
  REWRITE_TAC[MULT_CLAUSES; SPECL [`2 EXP i`; `n:num`] MULT_SYM] THEN ARITH_TAC);;
rule "L_SKIP1" `n DIV 2 EXP p = m /\ m + 1 = 2 EXP k * (u + 1) /\ p + k = q ==> n DIV 2 EXP q = u`
 (STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  MP_TAC(SPECL [`k:num`; `0`; `m:num`; `u:num`] ONES_DIV) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES; EXP; MULT_CLAUSES; EQ_ADD_RCANCEL]);;
let LITERAL_TAC =
  REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; BIT_WORD; BIT_WORD_0; BIT_WORD_NOT];;
rule "L_FIELD0" `n DIV 2 EXP p = m /\ m = 2 EXP k * u
  ==> word_subword (word n:N word) (p,k):K word = word 0`
 (LITERAL_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `i:num < k` THENL [ALL_TAC; ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o REWRITE_RULE[LT_EXISTS]) THEN
  ASM_REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN
  REWRITE_TAC[GSYM MULT_ASSOC] THEN
  SIMP_TAC[DIV_MULT; EXP_EQ_0; ARITH_EQ] THEN
  REWRITE_TAC[EXP; ODD_MULT; GSYM MULT_ASSOC; ARITH_ODD]);;
rule "L_FIELD1" `dimindex(:N) = w /\ dimindex(:K) = k /\ p + k = e /\ e + d = w /\
    n DIV 2 EXP p = m /\ m + 1 = 2 EXP k * (u + 1)
  ==> word_subword (word n:N word) (p,k):K word = word_not(word 0)`
 (LITERAL_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_ARITH_TAC THEN
  REWRITE_TAC[EXP_ADD; GSYM DIV_DIV] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC o REWRITE_RULE[LT_EXISTS]) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ONES_DIV) THEN
  DISCH_THEN(MP_TAC o AP_TERM `ODD`) THEN
  REWRITE_TAC[ODD_ADD; EXP; ODD_MULT; GSYM MULT_ASSOC; ARITH_ODD]);;
rule "L_ALL" `dimindex(:N) = k /\ n + 1 = 2 EXP k * (u + 1)
  ==> word(NUMERAL n):N word = word_not(word 0)`
 (SUBST1_TAC(SPEC `n:num` NUMERAL) THEN
  LITERAL_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `c:num` SUBST_ALL_TAC o REWRITE_RULE[LT_EXISTS]) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP ONES_DIV) THEN
  DISCH_THEN(MP_TAC o AP_TERM `ODD`) THEN
  REWRITE_TAC[ODD_ADD; EXP; ODD_MULT; GSYM MULT_ASSOC; ARITH_ODD]);;

(* ------------------------------------------------------------------------- *)
(* Words: equality from equal fields that cover both words.                  *)
(* ------------------------------------------------------------------------- *)

rule "G_NONE" `word_subword (x:N word) (0,0):N word = word_subword (y:N word) (0,0)`
 (REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; ARITH_RULE `~(i < MIN 0 a)`]);;
rule "G_NEXT" `dimindex(:K) = k /\ a + k = c /\
     word_subword (x:N word) (0,a):N word = word_subword (y:N word) (0,a) /\
     word_subword x (a,k):K word = word_subword y (a,k)
  ==> word_subword x (0,c):N word = word_subword y (0,c)`
 (REWRITE_TAC[WORD_EQ_BITS_ALT; BIT_WORD_SUBWORD; ADD_CLAUSES;
              ARITH_RULE `i < MIN a b <=> i < a /\ i < b`] THEN
  STRIP_TAC THEN X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i - a:num`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i:num < c` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i:num < a` THEN ASM_REWRITE_TAC[] THENL
   [DISCH_THEN(fun th -> REWRITE_TAC[th]);
    SUBGOAL_THEN `i - a:num < k /\ a + i - a = i` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC]);;
rule "G_ALL" `dimindex(:N) = n /\ word_subword (x:N word) (0,n):N word = word_subword y (0,n) ==> x = y`
 (STRIP_TAC THEN FIRST_X_ASSUM MP_TAC THEN
  SUBGOAL_THEN `!z:N word. word_subword z (0,n):N word = z` (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC WORD_SUBWORD_TRIVIAL THEN ASM_ARITH_TAC);;

(* For the script, which gives the theorems of the trace these names.        *)
let all_laws = rev !laws;;
