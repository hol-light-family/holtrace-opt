// Evaluation of proof and term expressions.
//
// A theorem is returned in w0 (left side), w1 (right side) and w2
// (hypotheses). If its conclusion is no equation, w0 is the conclusion and
// w1 is 0. A goal is passed in w0 (kind) and w1, w2 (terms).
//
// Handlers for the symbols are entered with the goal in w0 to w2 and return
// to the caller of ev. Their labels are a letter and the code of the symbol:
// E for proofs, T for terms, S for the lemma after ;. The tables at the end
// of the program are built from the labels. All functions here may change x0
// to x17.

	.macro	DISPATCH table
	DEPTH
	ldrb	w9, [P], #1
	JUMP	\table
	.endm

// Symbols that move the position in the input, for the reader \name whose
// handlers start with \pre and keep w0 to w4.
	.macro	CURSOR name, pre
\pre\()10:				// end of a line or a macro body
	sub	P, P, #1
	ldr	x9, [G, #g_fsbase]
	cmp	FS, x9
	b.eq	err_ends
	ldr	P, [FS, #-8]!
	b	\name
\pre\()33:				// ! calls a macro
	NUM	w9
	ldr	w10, [G, #g_nmacros]
	cmp	w9, w10
	b.hs	err_macro
	ldr	w10, [G, #g_forward]
	cbnz	w10, 3f
1:	ldrb	w10, [P]
	ldp	x11, x12, [G, #g_fsbase]	// and its limit
	cmp	w10, #10
	ccmp	FS, x11, #4, eq
	b.ne	2f			// nothing is left in the present body
	cmp	FS, x12
	b.hs	err_deep
	str	P, [FS], #8
2:	ldr	x10, [G, #g_macros]
	BODY	P, x9, x10, x11
	b	\name
3:	stp	x30, x9, [sp, #-48]!
	stp	x0, x1, [sp, #16]
	stp	x2, x3, [sp, #32]
	bl	checkmacros
	ldp	x0, x1, [sp, #16]
	ldp	x2, x3, [sp, #32]
	ldp	x30, x9, [sp], #48
	b	1b
\pre\()63:				// ? reads an argument of the macro
	ldr	x9, [G, #g_fsbase]
	cmp	FS, x9
	b.eq	err_arg
	stp	x30, P, [sp, #-16]!
	ldr	P, [FS, #-8]!
	bl	\name
	ldr	x9, [G, #(g_fsbase + 8)]
	cmp	FS, x9
	b.hs	err_deep
	str	P, [FS], #8
	ldp	x30, P, [sp], #16
	ret
	.endm

// ----------------------------------------------------------------- terms

FUNC tm
	DISPATCH jt_term
	CURSOR	tm, T

T37:	NUM	w0			// % n
	ldr	w1, [G, #g_nterms]
	cmp	w0, w1
	b.hs	err_term
	ldr	x1, [G, #g_terms]
	ldr	w0, [x1, x0, lsl #2]
	ret
T126:	NUM	w0			// ~ n
	ldr	w1, [G, #g_nterms]
	cbz	w0, err_term
	subs	w0, w1, w0
	b.lo	err_term
	ldr	x1, [G, #g_terms]
	ldr	w0, [x1, x0, lsl #2]
	ret
T36:	NUM	w0			// $ n
	ldr	x1, [G, #g_scbase]
	sub	x1, SC, x1
	cmp	x0, x1, lsr #3
	b.hs	err_scope
	sub	x1, SC, x0, lsl #3
	ldp	w0, w1, [x1, #-8]
	b	termof
T64:	str	x30, [sp, #-16]!	// @
	bl	tm
	str	w0, [sp, #8]
	bl	tm
	mov	w1, w0
	ldr	w0, [sp, #8]
	ldr	x30, [sp], #16
	b	app
T92:	str	x30, [sp, #-16]!	// abstraction
	bl	tm
	str	w0, [sp, #8]
	bl	tm
	mov	w1, w0
	ldr	w0, [sp, #8]
	ldr	x30, [sp], #16
	NODE	x2, x0
	ldrb	w2, [x2, #N_KF]
	and	w2, w2, #7
	cmp	w2, #VAR
	b.eq	mkabs
	b	err_abs
T42:	str	x30, [sp, #-16]!	// *
	bl	tm
	ldr	x30, [sp], #16
// w0 = term: give it the next number
addterm:
	ldr	w1, [G, #g_nterms]
	add	w2, w1, #1
	cbz	w2, err_terms
	str	w2, [G, #g_nterms]
	ldr	x2, [G, #g_terms]
	str	w0, [x2, x1, lsl #2]
	ret
T88:	NUM	w0			// X n
	ldr	w1, [G, #g_digits + 8]
	cbz	w1, err_digits
	clz	w2, w0
	mov	w3, #32
	sub	w2, w3, w2
	b	numeral
T89:	NUM	w0			// Y n
	lsr	w1, w0, #30
	cbnz	w1, err_big
	stp	x30, x0, [sp, #-16]!
	bl	tm
	mov	w1, w0
	ldp	x30, x0, [sp], #16
	ldr	w2, [G, #g_digits + 8]
	cbz	w2, err_digits
	mov	w2, #30
// w0 = number, w1 = term, w2 = number of digits to put in front of it
numeral:
	cbz	w2, 2f
	stp	x30, x0, [sp, #-32]!
	str	w2, [sp, #16]
1:	ldr	w2, [sp, #16]
	subs	w2, w2, #1
	str	w2, [sp, #16]
	b.lo	3f
	ldr	w0, [sp, #8]
	lsr	w0, w0, w2
	and	x0, x0, #1
	add	x2, G, #g_digits
	ldr	w0, [x2, x0, lsl #2]
	bl	app
	mov	w1, w0
	b	1b
3:	ldr	x30, [sp], #32
2:	mov	w0, w1
	ret

// Read a type: w0 = type
FUNC tyarg
	DEPTH
	ldrb	w9, [P], #1
	cmp	w9, #'&'
	b.ne	1f
	NUM	w0
	ldr	w1, [G, #g_ntyrefs]
	cmp	w0, w1
	b.hs	err_type
	ldr	x1, [G, #g_tyrefs]
	ldr	w0, [x1, x0, lsl #2]
	ret
1:	adr	x10, tyarg
	mov	w11, #'&'
	b	other_symbol

// Read $ n as a number: w0 = n
FUNC hyparg
	DEPTH
	ldrb	w9, [P], #1
	cmp	w9, #'$'
	b.ne	1f
	NUM	w0
	ret
1:	adr	x10, hyparg
	mov	w11, #'$'

// Handle a symbol w9 that moves the position, then continue at x10.
other_symbol:
	cmp	w9, #10
	b.eq	E10_
	cmp	w9, #'!'
	b.eq	1f
	cmp	w9, #'?'
	b.ne	err_symbol
	ldr	x9, [G, #g_fsbase]
	cmp	FS, x9
	b.eq	err_arg
	stp	x30, P, [sp, #-16]!
	ldr	P, [FS, #-8]!
	blr	x10
	ldr	x9, [G, #(g_fsbase + 8)]
	cmp	FS, x9
	b.hs	err_deep
	str	P, [FS], #8
	ldp	x30, P, [sp], #16
	ret
E10_:	sub	P, P, #1
	ldr	x9, [G, #g_fsbase]
	cmp	FS, x9
	b.eq	err_ends
	ldr	P, [FS, #-8]!
	br	x10
1:	NUM	w9
	ldr	w12, [G, #g_nmacros]
	cmp	w9, w12
	b.hs	err_macro
	ldr	w12, [G, #g_forward]
	cbz	w12, 2f
	stp	x30, x9, [sp, #-32]!
	str	x10, [sp, #16]
	bl	checkmacros
	ldr	x10, [sp, #16]
	ldp	x30, x9, [sp], #32
2:	ldr	x12, [G, #g_fsbase + 8]
	cmp	FS, x12
	b.hs	err_deep
	str	P, [FS], #8
	ldr	x12, [G, #g_macros]
	BODY	P, x9, x12, x11
	br	x10

// ---------------------------------------------------------------- proofs

// Evaluate with goal: evp has w3 = 1 for a premise that is a hypothesis of
// the lemma. If it is written u, w2 = -1 and (w0, w1) is its statement.
FUNC ev
	mov	w3, #0
evp:	DISPATCH jt_proof
	CURSOR	evp, E

E35:	NUM	w0			// # n
	ldr	w1, [G, #g_nthms]
	cmp	w0, w1
	b.hs	err_thm
theorem:
	ldr	x1, [G, #g_thms]
	add	x1, x1, x0, lsl #4
	str	x1, [G, #g_latest]
	ldr	w2, [x1, #8]
	ldp	w0, w1, [x1]
	ret
E45:	NUM	w0			// - n
	ldr	w1, [G, #g_nthms]
	cbz	w0, err_thm
	subs	w0, w1, w0
	b.hs	theorem
	b	err_thm
E95:	mov	w0, #GANY		// _
	b	ev
E42:	str	x30, [sp, #-16]!	// *
	bl	ev
	ldr	x30, [sp], #16
// (w0, w1, w2) = theorem: give it the next number. Keeps w0 to w2.
addthm:
	ldr	w3, [G, #g_nthms]
	add	w4, w3, #1
	cbz	w4, err_terms
	str	w4, [G, #g_nthms]
	ldr	x5, [G, #g_thms]
	add	x5, x5, x3, lsl #4
	stp	w0, w1, [x5]
	stp	w2, wzr, [x5, #8]	// no plan yet
	ldr	w9, [G, #g_dot]
	cbz	w9, 1f
	mov	w5, #4			// offset in an entry of g_rs
	b	record_keys
1:	ret

// Every result that recall can find goes through here.
rec:
	ldr	w9, [G, #g_dot]
	cbnz	w9, record
	ret
FUNC record
	ldr	w4, [G, #g_nrec]
	adds	w4, w4, #1
	b.cs	err_stamps
	str	w4, [G, #g_nrec]
	ldr	w5, [G, #g_logmask]
	and	w5, w4, w5
	ldr	x6, [G, #g_log]
	add	x6, x6, x5, lsl #4
	stp	w0, w1, [x6]
	str	w2, [x6, #8]
	mov	w5, #0
// w4 = number + 1, x5 = 0 for a recent result, 4 for a numbered theorem
record_keys:
	NODE	x6, x0
	ldr	w6, [x6, #N_T]
	cbz	w1, 1f
	ldr	x7, [G, #g_rk]
	add	x7, x7, x5, lsl #1
	add	x8, x7, x0, lsl #4
	str	w4, [x8]
	add	x8, x7, x1, lsl #4
	str	w4, [x8, #4]
	NODE	x7, x1
	ldr	w7, [x7, #N_T]
	orr	w6, w6, w7
	tbnz	w6, #(KSH + 3), 2f
	ret
1:	ldr	x7, [G, #g_rs]
	add	x7, x7, x5
	add	x7, x7, x0, lsl #3
	str	w4, [x7]
	tbnz	w6, #(KSH + 3), 2f
	ret
2:	// list the keys that contain abstractions, once each
	mov	w3, w0
	mov	w6, w1
3:	NODE	x7, x3
	ldrb	w8, [x7, #N_KF]
	tbz	w8, #3, 4f
	tbnz	w8, #6, 4f		// F_AK
	orr	w8, w8, #F_AK
	strb	w8, [x7, #N_KF]
	ldr	w8, [G, #g_nakeys]
	adds	w9, w8, #1
	b.cs	err_terms
	str	w9, [G, #g_nakeys]
	ldr	x7, [G, #g_akeys]
	add	x7, x7, x8, lsl #3
	str	w3, [x7]
4:	mov	w3, w6
	mov	w6, #0
	cbnz	w3, 3b
	ret

// . finds an earlier theorem
E46:	cmp	w0, #GEQ
	b.eq	3f
	b.hi	4f
	cbz	w0, err_recall_goal
	ldr	x3, [G, #g_rk]		// left or right
	sub	w4, w0, #GLEFT
	add	x3, x3, x4, lsl #2
	add	x3, x3, x1, lsl #4
	ldr	w4, [x3]
	ldr	w5, [x3, #8]
1:	ldp	w6, w7, [G, #g_nrec]	// and the width
	cbz	w4, 2f
	add	x7, x7, x4
	cmp	x7, x6
	b.ls	2f
	ldr	w5, [G, #g_logmask]
	and	w4, w4, w5
	ldr	x5, [G, #g_log]
	add	x5, x5, x4, lsl #4
	ldp	w0, w1, [x5]
	ldr	w2, [x5, #8]
	ret
2:	cbz	w5, err_recall
	sub	w0, w5, #1
	b	theorem
3:	ldr	x3, [G, #g_rk]		// whole equation: check the other side
	add	x3, x3, x1, lsl #4
	ldr	w4, [x3]
	ldr	w5, [x3, #8]
	mov	w3, w2
	ldp	w6, w7, [G, #g_nrec]
	cbz	w4, 5f
	add	x7, x7, x4
	cmp	x7, x6
	b.ls	5f
	ldr	w6, [G, #g_logmask]
	and	w4, w4, w6
	ldr	x6, [G, #g_log]
	add	x6, x6, x4, lsl #4
	ldp	w0, w1, [x6]
	ldr	w2, [x6, #8]
	cmp	w1, w3
	b.ne	5f
	ret
5:	cbz	w5, err_recall
	sub	w0, w5, #1
	ldr	x1, [G, #g_thms]
	add	x1, x1, x0, lsl #4
	ldr	w2, [x1, #8]
	ldp	w0, w1, [x1]
	cmp	w1, w3
	b.ne	err_recall
	ret
4:	cmp	w0, #GFORM
	b.eq	recall_form
	ldr	x3, [G, #g_rs]		// whole statement
	add	x3, x3, x1, lsl #3
	ldp	w4, w5, [x3]
	b	1b

// w0 = term: a hash of its class up to bound names
bucket:	stp	x30, x0, [sp, #-16]!
	bl	ahash
	ldp	x30, x1, [sp], #16
	NODE	x1, x1
	ldr	x1, [x1, #N_BL]
	crc32cx	w0, w0, x1
	ret

// Recall for the goal shape w1. All keys with abstractions are listed. They
// are entered into a hash table here, because few files need it often.
FUNC recall_form
	stp	x30, x1, [sp, #-64]!
	ldr	w0, [G, #g_akdone]
	str	w0, [sp, #16]
1:	ldr	w0, [sp, #16]
	ldr	w1, [G, #g_nakeys]
	cmp	w0, w1
	b.hs	2f
	ldr	x2, [G, #g_akeys]
	add	x2, x2, x0, lsl #3
	ldr	w0, [x2]
	bl	bucket
	and	x0, x0, #(AKSLOTS - 1)
	ldr	x3, [G, #g_akhead]
	ldr	w4, [x3, x0, lsl #2]
	ldr	w5, [sp, #16]
	ldr	x2, [G, #g_akeys]
	add	x2, x2, x5, lsl #3
	str	w4, [x2, #4]
	add	w5, w5, #1
	str	w5, [x3, x0, lsl #2]
	str	w5, [sp, #16]
	b	1b
2:	str	w0, [G, #g_akdone]
	ldr	w0, [sp, #8]
	bl	norm
	stp	w0, w1, [sp, #20]	// sides of the goal
	stp	wzr, wzr, [sp, #28]	// latest recent and numbered result
	NODE	x2, x0
	ldrb	w2, [x2, #N_KF]
	tbnz	w2, #3, 3f
	bl	7f			// the key itself is the only candidate
	b	5f
3:	bl	bucket
	and	x0, x0, #(AKSLOTS - 1)
	ldr	x3, [G, #g_akhead]
	ldr	w4, [x3, x0, lsl #2]
4:	cbz	w4, 5f
	ldr	x2, [G, #g_akeys]
	sub	w4, w4, #1
	add	x2, x2, x4, lsl #3
	ldp	w0, w4, [x2]
	stp	w4, w0, [sp, #36]
	ldr	w1, [sp, #20]
	bl	aeq
	cbz	w0, 6f
	ldr	w0, [sp, #40]
	bl	7f
6:	ldr	w4, [sp, #36]
	b	4b
5:	ldr	w4, [sp, #28]
	ldp	w6, w7, [G, #g_nrec]
	cbz	w4, 10f
	add	x7, x7, x4
	cmp	x7, x6
	b.ls	10f
	ldr	w5, [G, #g_logmask]
	and	w4, w4, w5
	ldr	x5, [G, #g_log]
	add	x5, x5, x4, lsl #4
	bl	9f
	cbnz	w3, 11f
10:	ldr	w5, [sp, #32]
	cbz	w5, err_recall
	sub	w5, w5, #1
	ldr	x6, [G, #g_thms]
	add	x5, x6, x5, lsl #4
	bl	9f
	cbz	w3, err_recall
11:	ldr	x30, [sp], #64
	ret
	// w0 = term with the right form: note its latest results
7:	ldr	w3, [sp, #24]
	ldr	x1, [G, #g_rk]
	add	x1, x1, x0, lsl #4
	ldr	w4, [x1]
	ldr	w5, [x1, #8]
	cbnz	w3, 8f
	ldr	x1, [G, #g_rs]
	add	x1, x1, x0, lsl #3
	ldp	w4, w5, [x1]
8:	ldp	w6, w7, [sp, #28]
	cmp	w4, w6
	csel	w6, w4, w6, hi
	cmp	w5, w7
	csel	w7, w5, w7, hi
	stp	w6, w7, [sp, #28]
	ret
	// x5 = address of a theorem: w3 = 1 if its right side agrees
9:	ldp	w0, w1, [x5]
	ldr	w2, [x5, #8]
	ldr	w3, [sp, #24]
	cmp	w1, w3
	b.eq	12f
	cbz	w1, 13f
	cbz	w3, 13f
	stp	x30, x0, [sp, #-32]!
	stp	w1, w2, [sp, #16]
	mov	w0, w1
	mov	w1, w3
	bl	aeq
	mov	w3, w0
	ldp	w1, w2, [sp, #16]
	ldp	x30, x0, [sp], #32
	ret
12:	mov	w3, #1
	ret
13:	mov	w3, #0
	ret

// -------------------------------------------------------- primitive rules

// w1, w2 = sides of a goal: they need the same type
	.macro	EQGOAL a, b, t, u
	NODE	\t, \a
	NODE	\u, \b
	ldr	\t, [\t, #N_T]
	ldr	\u, [\u, #N_T]
	eor	\t, \t, \u
	tst	\t, #0xffffff
	b.ne	err_goal
	.endm

E114:	add	INF, INF, #1		// r
	cmp	w0, #GST
	b.eq	err_goal
	b.hi	1f
	cbz	w0, 1f
	mov	w0, w1
	mov	w2, #0
	ret
1:	str	x30, [sp, #-16]!
	bl	tm
	ldr	x30, [sp], #16
	mov	w1, w0
	mov	w2, #0
	ret

E117:	str	x30, [sp, #-32]!	// u
	cbnz	w3, 5f
	cmp	w0, #GEQ
	b.eq	2f
	cmp	w0, #GST
	b.eq	3f
	bl	tm
	NODE	x1, x0
	ldr	w1, [x1, #N_T]
	and	w1, w1, #0xffffff
	cmp	w1, #TYPE_BOOL
	b.ne	err_assume
	str	w0, [sp, #8]
	bl	norm
	stp	w0, w1, [sp, #16]
1:	ldr	w0, [sp, #8]
	bl	single
	mov	w2, w0
	ldp	w0, w1, [sp, #16]
	ldr	x30, [sp], #32
	add	INF, INF, #1
	ret
2:	stp	w1, w2, [sp, #16]
	mov	w0, w1
	mov	w1, w2
	bl	mkeq
	str	w0, [sp, #8]
	b	1b
3:	str	w1, [sp, #8]
	stp	w1, wzr, [sp, #16]
	NODE	x2, x1
	ldr	w2, [x2, #N_T]
	and	w2, w2, #0xffffff
	cmp	w2, #TYPE_BOOL
	b.eq	1b
	b	err_assume
5:	// a hypothesis of a lemma that stays
	cmp	w0, #GEQ
	b.eq	6f
	b.hi	7f
	bl	tm
	bl	norm
	b	8f
6:	mov	w0, w1
	mov	w1, w2
	b	8f
7:	mov	w0, w1
	mov	w1, #0
8:	mov	w2, #-1
	ldr	x30, [sp], #32
	ret

E98:	str	x30, [sp, #-16]!	// b
	cmp	w0, #GST
	b.eq	err_goal
	cmp	w0, #GLEFT
	ccmp	w0, #GEQ, #4, ne
	mov	w0, w1
	b.eq	1f
	bl	tm
1:	NODE	x1, x0
	ldr	w2, [x1, #N_T]
	tst	w2, #(7 << KSH)
	b.ne	err_beta
	str	w0, [sp, #8]
	ldp	w3, w0, [x1]		// f, x
	NODE	x3, x3
	ldrb	w4, [x3, #N_KF]
	and	w4, w4, #7
	cmp	w4, #ABS
	b.ne	err_beta
	ldp	w1, w2, [x3]		// v, s
	add	INF, INF, #1
	cmp	w0, w1
	b.eq	2f
	add	INF, INF, #1
	bl	vsubst1
	mov	w2, w0
2:	mov	w1, w2
	ldr	w0, [sp, #8]
	ldr	x30, [sp], #16
	mov	w2, #0
	ret

// e: MK_COMB. Frame: 8 goal kind, 12 left goal, 16 right goal, 20 second
// goal, 32 first theorem, 44 second theorem
E101:	str	x30, [sp, #-64]!
	str	w0, [sp, #8]
	cmp	w0, #GRIGHT
	b.ls	2f
	cmp	w0, #GST
	b.eq	err_goal
	b.hi	1f
	stp	w1, w2, [sp, #12]	// whole equation
	NODE	x3, x1
	NODE	x4, x2
	ldr	w5, [x3, #N_T]
	ldr	w6, [x4, #N_T]
	orr	w5, w5, w6
	tst	w5, #(7 << KSH)
	b.ne	err_goal
	ldp	w1, w5, [x3]
	ldp	w2, w6, [x4]
	stp	w5, w6, [sp, #20]
	EQGOAL	x1, x2, x7, x8
	bl	ev
	stp	w0, w1, [sp, #32]
	str	w2, [sp, #40]
	cbz	w1, err_noeq
	ldp	w1, w2, [sp, #20]
	EQGOAL	x1, x2, x7, x8
	mov	w0, #GEQ
	b	4f
1:	mov	w0, #GANY
2:	cbz	w0, 3f
	stp	wzr, wzr, [sp, #12]	// left or right side
	add	x3, sp, #8
	str	w1, [x3, x0, lsl #2]
	NODE	x3, x1
	ldr	w4, [x3, #N_T]
	tst	w4, #(7 << KSH)
	b.ne	err_goal
	ldp	w1, w4, [x3]
	str	w4, [sp, #20]
	bl	ev
	stp	w0, w1, [sp, #32]
	str	w2, [sp, #40]
	cbz	w1, err_noeq
	ldr	w0, [sp, #8]
	ldr	w1, [sp, #20]
	b	4f
3:	stp	wzr, wzr, [sp, #12]
	bl	ev
	stp	w0, w1, [sp, #32]
	str	w2, [sp, #40]
	cbz	w1, err_noeq
	mov	w0, #GANY
4:	bl	ev
	cbz	w1, err_noeq
	stp	w0, w1, [sp, #44]
	str	w2, [sp, #52]
	// use the terms of the goal if they are the result
	ldp	w10, w11, [sp, #32]	// f, g
	orr	x3, x10, x0, lsl #32	// f x
	orr	x4, x11, x1, lsl #32	// g y
	ldp	w12, w13, [sp, #12]
	NODE	x5, x12
	NODE	x6, x13
	ldr	x5, [x5]
	ldr	x6, [x6]
	cmp	x5, x3
	csel	w12, w12, wzr, eq	// left side or 0
	cmp	x6, x4
	csel	w13, w13, wzr, eq	// right side or 0
	orr	w5, w12, w13
	cbnz	w5, 5f
	NODE	x5, x11			// nothing is known: check the types
	NODE	x6, x1
	ldr	w5, [x5, #N_T]
	ldr	w6, [x6, #N_T]
	and	w5, w5, #0xffffff
	and	w6, w6, #0xffffff
	add	x5, TY, x5, lsl #5
	ldp	w7, w8, [x5, #Y_META]
	tbz	w7, #YF_FUN, err_app
	cmp	w8, w6
	b.ne	err_app
5:	cmp	x3, x4
	b.eq	8f
	cbnz	w13, 6f
	mov	w0, w11
	bl	mkcomb
	mov	w13, w0
6:	cbnz	w12, 7f
	ldr	w0, [sp, #32]
	ldr	w1, [sp, #44]
	bl	mkcomb
	mov	w12, w0
7:	stp	w12, w13, [sp, #12]
	ldr	w0, [sp, #40]
	ldr	w1, [sp, #52]
	UNION
	mov	w2, w0
	ldp	w0, w1, [sp, #12]
	ldr	x30, [sp], #64
	add	INF, INF, #1
	b	rec
8:	orr	w12, w12, w13		// both sides are the same
	mov	w13, w12
	cbnz	w12, 7b
	mov	w1, w0
	mov	w0, w10
	bl	mkcomb
	mov	w12, w0
	mov	w13, w0
	b	7b

// f: ABS. Frame: 8 left goal, 12 right goal, 16 theorem, 28 variable
E102:	str	x30, [sp, #-48]!
	cmp	w0, #GRIGHT
	b.ls	2f
	cmp	w0, #GST
	b.eq	err_goal
	b.hi	3f
	stp	w1, w2, [sp, #8]
	NODE	x3, x1
	NODE	x4, x2
	ldrb	w5, [x3, #N_KF]
	ldrb	w6, [x4, #N_KF]
	and	w5, w5, #7
	and	w6, w6, #7
	cmp	w5, #ABS
	ccmp	w6, #ABS, #0, eq
	b.ne	err_goal
	ldp	w5, w1, [x3]
	ldp	w6, w2, [x4]
	str	w5, [sp, #28]
	mov	w0, #GLEFT
	cmp	w5, w6
	b.ne	1f
	EQGOAL	x1, x2, x7, x8
	mov	w0, #GEQ
1:	bl	ev
	b	4f
2:	cbz	w0, 3f
	stp	wzr, wzr, [sp, #8]
	add	x3, sp, #4
	str	w1, [x3, x0, lsl #2]
	NODE	x3, x1
	ldrb	w4, [x3, #N_KF]
	and	w4, w4, #7
	cmp	w4, #ABS
	b.ne	err_goal
	ldp	w5, w1, [x3]
	str	w5, [sp, #28]
	bl	ev
	b	4f
3:	stp	wzr, wzr, [sp, #8]
	bl	tm
	str	w0, [sp, #28]
	mov	w0, #GANY
	bl	ev
	ldr	w3, [sp, #28]
	NODE	x3, x3
	ldrb	w3, [x3, #N_KF]
	and	w3, w3, #7
	cmp	w3, #VAR
	b.ne	err_abs
4:	cbz	w1, err_noeq
	stp	w0, w1, [sp, #16]
	str	w2, [sp, #24]
	ldr	w3, [sp, #28]
	NODE	x4, x3
	ldr	x4, [x4, #N_BL]
	add	x5, HS, x2, lsl #4
	ldr	x5, [x5, #H_BL]
	tst	x4, x5
	b.ne	8f
5:	orr	x4, x3, x0, lsl #32
	orr	x5, x3, x1, lsl #32
	ldp	w12, w13, [sp, #8]
	NODE	x6, x12
	NODE	x7, x13
	ldr	x6, [x6]
	ldr	x7, [x7]
	cmp	x6, x4
	csel	w12, w12, wzr, eq
	cmp	x7, x5
	csel	w13, w13, wzr, eq
	cbnz	w12, 6f
	mov	w1, w0
	mov	w0, w3
	bl	mkabs
	mov	w12, w0
6:	cbnz	w13, 7f
	ldr	w1, [sp, #20]
	ldr	w0, [sp, #28]
	bl	mkabs
	mov	w13, w0
7:	mov	w0, w12
	mov	w1, w13
	ldr	w2, [sp, #24]
	ldr	x30, [sp], #48
	add	INF, INF, #1
	b	rec
8:	str	wzr, [sp, #32]		// is it free in a hypothesis?
9:	ldr	w2, [sp, #24]
	add	x5, HS, x2, lsl #4
	ldp	w4, w5, [x5]
	and	w5, w5, #0xffffff
	ldr	w6, [sp, #32]
	cmp	w6, w5
	b.hs	10f
	add	w7, w6, #1
	str	w7, [sp, #32]
	ldr	x1, [G, #g_hel]
	add	x1, x1, x4, lsl #2
	ldr	w1, [x1, x6, lsl #2]
	ldr	w0, [sp, #28]
	bl	free
	cbz	w0, 9b
	b	err_absfree
10:	ldp	w0, w1, [sp, #16]
	ldr	w3, [sp, #28]
	b	5b

// v and w: TRANS. Frame: 8 goal, 20 first evaluated premise
E118:	stp	x30, x0, [sp, #-32]!	// v
	stp	w1, w2, [sp, #16]
	cmp	w0, #GRIGHT
	b.eq	3f
	cmp	w0, #GST
	b.eq	err_goal
	b.hi	1f
	cmp	w0, #GEQ
	b.ne	2f
	mov	w0, #GLEFT
	b	2f
1:	mov	w0, #GANY
2:	bl	ev
	cbz	w1, err_noeq
	ldr	w3, [sp, #8]
	stp	w0, w1, [sp, #8]
	ldr	w4, [sp, #20]
	str	w2, [sp, #16]
	mov	w0, #GLEFT
	cmp	w3, #GEQ
	b.ne	4f
	mov	w2, w4
	EQGOAL	x1, x2, x7, x8
	mov	w0, #GEQ
4:	bl	ev
	cbz	w1, err_noeq
	ldp	w3, w4, [sp, #8]	// s = m
	stp	w3, w1, [sp, #20]
	mov	w1, w0
	mov	w0, w4
	b	5f
E119:	stp	x30, x0, [sp, #-32]!	// w
	stp	w1, w2, [sp, #16]
	cmp	w0, #GST
	b.eq	err_goal
	cmp	w0, #GEQ
	mov	w0, #GRIGHT
	csel	w0, w0, wzr, eq
	mov	w1, w2
3:	bl	ev			// n = t
	cbz	w1, err_noeq
	ldr	w3, [sp, #8]
	ldr	w4, [sp, #16]
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	mov	w1, w0
	mov	w0, #GRIGHT
	cmp	w3, #GEQ
	b.ne	6f
	mov	w2, w1
	mov	w1, w4
	EQGOAL	x1, x2, x7, x8
	mov	w0, #GEQ
6:	bl	ev			// s = m
	cbz	w1, err_noeq
	ldp	w3, w4, [sp, #8]
	stp	w0, w4, [sp, #20]
	mov	w0, w1
	mov	w1, w3
5:	// w0 and w1 are the middle terms, 16 and w2 the hypotheses
	str	w2, [sp, #12]
	cmp	w0, w1
	b.eq	7f
	bl	aeq
	cbz	w0, err_trans
7:	ldr	w0, [sp, #16]
	ldr	w1, [sp, #12]
	UNION
	mov	w2, w0
	ldp	w0, w1, [sp, #20]
	ldr	x30, [sp], #32
	add	INF, INF, #1
	b	rec

// p and q: EQ_MP. Frame: 8 goal, 20 goal as a term or 0, 24 theorem,
// 36 sides of the statement that the equation needs, 44 hypotheses
E112:	str	x30, [sp, #-64]!	// p
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	str	wzr, [sp, #20]
	sub	w3, w0, #GEQ
	cmp	w3, #1
	b.ls	1f
	mov	w0, #GANY		// statement first
	bl	ev
	b	2f
E113:	str	x30, [sp, #-64]!	// q
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	str	wzr, [sp, #20]
	sub	w3, w0, #GEQ
	cmp	w3, #1
	mov	w0, #GANY
	b.hi	3f
	bl	ev			// statement first, whole goal
2:	stp	w0, w1, [sp, #24]
	str	w2, [sp, #32]
	bl	termof
	str	w0, [sp, #36]
	mov	w1, w0
	ldr	w3, [sp, #8]
	mov	w0, #GLEFT
	sub	w4, w3, #GEQ
	cmp	w4, #1
	b.hi	4f
	ldp	w0, w1, [sp, #12]
	cmp	w3, #GEQ
	csel	w1, w1, wzr, eq
	bl	termof
	str	w0, [sp, #20]
	mov	w2, w0
	ldr	w1, [sp, #36]
	EQGOAL	x1, x2, x7, x8
	mov	w0, #GEQ
4:	bl	ev
	cbz	w1, err_noeq
	stp	w1, w2, [sp, #40]
	ldr	w3, [sp, #36]
	cmp	w0, w3
	b.eq	7f
	bl	norm
	ldp	w2, w3, [sp, #24]
	bl	aeq2
	cbz	w0, err_eqmp
	b	7f
1:	mov	w0, w1			// equation first, goal right
	cmp	w3, #0
	csel	w1, w2, wzr, eq
	bl	termof
	str	w0, [sp, #20]
	mov	w1, w0
	mov	w0, #GRIGHT
3:	bl	ev
	cbz	w1, err_noeq
	stp	w1, w2, [sp, #40]
	bl	norm
	stp	w0, w1, [sp, #24]
	mov	w2, w1
	mov	w1, w0
	cmp	w2, #0
	mov	w0, #GST
	mov	w3, #GEQ
	csel	w0, w0, w3, eq
	bl	ev
	str	w2, [sp, #32]
	ldp	w2, w3, [sp, #24]
	cmp	w0, w2
	ccmp	w1, w3, #0, eq
	b.eq	7f
	bl	aeq2
	cbz	w0, err_eqmp
7:	// 40 right side and 44 hypotheses of the equation, 32 other hypotheses
	ldr	w0, [sp, #44]
	ldr	w1, [sp, #32]
	UNION
	mov	w5, w0
	ldr	w0, [sp, #40]
	ldr	w1, [sp, #20]
	add	INF, INF, #1
	cmp	w0, w1
	b.eq	8f
	bl	norm
9:	mov	w2, w5
	ldr	x30, [sp], #64
	b	rec
8:	ldp	w3, w0, [sp, #8]	// it is the goal
	ldr	w1, [sp, #16]
	cmp	w3, #GEQ
	csel	w1, w1, wzr, eq
	b	9b

// w0 = term: the goal whole w0, in w0 to w2
	.macro	WHOLE
	bl	norm
	mov	w2, w1
	mov	w1, w0
	cmp	w2, #0
	mov	w0, #GST
	mov	w3, #GEQ
	csel	w0, w0, w3, eq
	.endm

// z: DEDUCT_ANTISYM_RULE. Frame: 8 goal, 20 first theorem, 32 second
E122:	str	x30, [sp, #-48]!
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	cmp	w0, #GST
	b.eq	err_goal
	cmp	w0, #GEQ
	b.eq	1f
	cmp	w0, #GLEFT
	mov	w0, #GANY
	b.ne	2f
	mov	w0, w1
	WHOLE
2:	bl	ev
	stp	w0, w1, [sp, #20]
	str	w2, [sp, #28]
	SCOPE	w0, w1
	mov	w0, #GANY
	b	3f
1:	mov	w0, w2
	bl	norm
	SCOPE	w0, w1		// $0 is the right side of the goal
	ldr	w0, [sp, #12]
	WHOLE
	bl	ev
	stp	w0, w1, [sp, #20]
	str	w2, [sp, #28]
	stp	w0, w1, [SC, #-8]
	ldr	w0, [sp, #16]
	WHOLE
3:	bl	ev
	sub	SC, SC, #8
	stp	w0, w1, [sp, #32]
	str	w2, [sp, #40]
	mov	w2, w1
	mov	w1, w0
	ldr	w0, [sp, #28]
	bl	remove
	str	w0, [sp, #28]
	ldr	w0, [sp, #40]
	ldp	w1, w2, [sp, #20]
	bl	remove
	mov	w1, w0
	ldr	w0, [sp, #28]
	UNION
	str	w0, [sp, #28]
	ldp	w0, w1, [sp, #20]
	bl	termof
	str	w0, [sp, #20]
	ldp	w0, w1, [sp, #32]
	bl	termof
	mov	w1, w0
	ldr	w0, [sp, #20]
	ldr	w2, [sp, #28]
	ldr	x30, [sp], #48
	add	INF, INF, #1
	b	rec

// s and o: INST. Frame: 8 theorem, 20 pairs to read, 24 pairs, 28 symbol,
// 32 old sp, 40 arrays of values and variables
E111:	mov	w3, #1			// o
	b	1f
E115:	mov	w3, #0			// s
1:	NUM	w4
	mov	x5, sp
	add	x6, x4, #1
	bic	x6, x6, #1
	lsl	x6, x6, #3
	add	x6, x6, #64
	sub	x6, sp, x6
	cmp	x6, SL
	b.lt	err_deep
	mov	sp, x6
	stp	x30, x5, [sp]
	stp	w4, w4, [sp, #16]
	stp	wzr, w3, [sp, #24]
	mov	w0, #GANY
	bl	ev
	stp	w0, w1, [sp, #32]
	str	w2, [sp, #40]
2:	ldr	w4, [sp, #20]
	subs	w4, w4, #1
	b.lo	5f
	str	w4, [sp, #20]
	bl	tm
	str	w0, [sp, #44]
	bl	tm
	ldr	w1, [sp, #44]
	NODE	x2, x0
	NODE	x3, x1
	ldr	w2, [x2, #N_T]
	ldr	w3, [x3, #N_T]
	eor	w2, w2, w3
	tst	w2, #0xffffff
	b.ne	err_inst
	ubfx	w3, w3, #KSH, #3
	cmp	w3, #VAR
	b.ne	err_inst
	ldr	w2, [sp, #24]
	ldr	w3, [sp, #28]
	ldr	w5, [sp, #16]
	add	x6, sp, #64		// values, then variables
	add	x7, x6, x5, lsl #2
	cbnz	w3, 4f
	mov	w3, #0
3:	cmp	w3, w2
	b.hs	4f
	ldr	w5, [x7, x3, lsl #2]
	add	w3, w3, #1
	cmp	w5, w1
	b.ne	3b
	b	2b			// a later pair for the same variable
4:	str	w0, [x6, x2, lsl #2]
	str	w1, [x7, x2, lsl #2]
	add	w2, w2, #1
	str	w2, [sp, #24]
	b	2b
5:	add	INF, INF, #1
	ldr	w17, [sp, #24]
	cbz	w17, 9f
	ldr	w5, [sp, #16]
	add	x15, sp, #64
	add	x16, x15, x5, lsl #2
	bl	setpairs
	ldr	w0, [sp, #36]
	cbz	w0, 6f
	bl	vs
	str	w0, [sp, #36]
	ldr	w0, [sp, #32]
	bl	vs
	str	w0, [sp, #32]
	b	7f
6:	ldr	w0, [sp, #32]
	bl	vs
	bl	norm
	stp	w0, w1, [sp, #32]
7:	ldr	w2, [sp, #40]
	add	x3, HS, x2, lsl #4
	ldr	x3, [x3, #H_BL]
	tst	x3, x12
	b.eq	9f
	ldr	w0, [sp, #40]
	adr	x10, vs
	bl	hmap
	str	w0, [sp, #40]
9:	ldp	w0, w1, [sp, #32]
	ldr	w2, [sp, #40]
	ldp	x30, x5, [sp]
	mov	sp, x5
	b	rec

// t: INST_TYPE, with a similar frame; the arrays hold types
E116:	NUM	w4
	mov	x5, sp
	add	x6, x4, #1
	bic	x6, x6, #1
	lsl	x6, x6, #3
	add	x6, x6, #64
	sub	x6, sp, x6
	cmp	x6, SL
	b.lt	err_deep
	mov	sp, x6
	stp	x30, x5, [sp]
	stp	w4, w4, [sp, #16]
	mov	w0, #GANY
	bl	ev
	stp	w0, w1, [sp, #32]
	str	w2, [sp, #40]
1:	ldp	w5, w4, [sp, #16]
	subs	w4, w4, #1
	b.lo	2f
	str	w4, [sp, #20]
	bl	tyarg
	add	x1, TY, x0, lsl #5
	ldr	w1, [x1, #Y_NAME]
	tbz	w1, #0, err_insttype
	ldp	w5, w4, [sp, #16]
	add	x6, sp, #64
	add	x6, x6, x4, lsl #3
	str	w0, [x6]
	bl	tyarg
	ldp	w5, w4, [sp, #16]
	add	x6, sp, #64
	add	x6, x6, x4, lsl #3
	str	w0, [x6, #4]
	b	1b
2:	FRESH	w14
	FRESH	w13
	add	x6, sp, #64		// the first pair is at the end
	mov	w4, #0
3:	cmp	w4, w5
	b.hs	4f
	ldp	w0, w1, [x6], #8
	add	x0, TY, x0, lsl #5
	stp	w14, w1, [x0, #Y_ST]
	add	w4, w4, #1
	b	3b
4:	add	INF, INF, #1
	ldr	w0, [sp, #36]
	cbz	w0, 5f
	bl	inst
	str	w0, [sp, #36]
	ldr	w0, [sp, #32]
	bl	inst
	str	w0, [sp, #32]
	b	6f
5:	ldr	w0, [sp, #32]
	bl	inst
	bl	norm
	stp	w0, w1, [sp, #32]
6:	ldr	w0, [sp, #40]
	adr	x10, inst
	bl	hmap
	mov	w2, w0
	ldp	w0, w1, [sp, #32]
	ldp	x30, x5, [sp]
	mov	sp, x5
	b	rec

// --------------------------------------------------------- derived rules

E121:	str	x30, [sp, #-16]!	// y: SYM
	cmp	w0, #GST
	b.eq	err_goal
	b.hi	1f
	cmp	w0, #GEQ
	b.eq	2f
	cbz	w0, 3f
	eor	w0, w0, #(GLEFT ^ GRIGHT)
	b	3f
1:	mov	w0, #GANY
	b	3f
2:	mov	w3, w1
	mov	w1, w2
	mov	w2, w3
3:	bl	ev
	cbz	w1, err_noeq
	mov	w3, w0
	mov	w0, w1
	mov	w1, w3
	ldr	x30, [sp], #16
	add	INF, INF, #5
	b	rec

// x: Frame: 8 goal, 20 C, 32 D, 44 E
E120:	str	x30, [sp, #-64]!
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	cmp	w0, #GRIGHT
	b.eq	4f
	cmp	w0, #GST
	b.eq	err_goal
	b.hi	1f
	cbz	w0, 2f
	mov	w0, #GRIGHT
	b	2f
1:	mov	w0, #GANY
2:	bl	ev			// C: a = b
	cbz	w1, err_noeq
	stp	w0, w1, [sp, #20]
	str	w2, [sp, #28]
	mov	w1, w0
	mov	w0, #GLEFT
	bl	ev			// D: a = r
	cbz	w1, err_noeq
	stp	w0, w1, [sp, #32]
	str	w2, [sp, #40]
	ldr	w3, [sp, #8]
	mov	w0, #GLEFT
	cmp	w3, #GEQ
	b.ne	3f
	ldr	w2, [sp, #16]
	EQGOAL	x1, x2, x7, x8
	mov	w0, #GEQ
3:	bl	ev			// E: r = s
	cbz	w1, err_noeq
	stp	w0, w1, [sp, #44]
	str	w2, [sp, #52]
	b	5f
4:	bl	ev
	cbz	w1, err_noeq
	stp	w0, w1, [sp, #44]
	str	w2, [sp, #52]
	mov	w1, w0
	mov	w0, #GRIGHT
	bl	ev
	cbz	w1, err_noeq
	stp	w0, w1, [sp, #32]
	str	w2, [sp, #40]
	mov	w1, w0
	mov	w0, #GLEFT
	bl	ev
	cbz	w1, err_noeq
	stp	w0, w1, [sp, #20]
	str	w2, [sp, #28]
5:	ldr	w0, [sp, #20]
	ldr	w1, [sp, #32]
	bl	aeq
	cbz	w0, err_conv
	ldr	w0, [sp, #44]
	ldr	w1, [sp, #36]
	bl	aeq
	cbz	w0, err_conv
	ldr	w0, [sp, #28]
	ldr	w1, [sp, #52]
	UNION
	ldr	w1, [sp, #40]
	UNION
	mov	w2, w0
	ldr	w0, [sp, #24]
	ldr	w1, [sp, #48]
	ldr	x30, [sp], #64
	add	INF, INF, #4
	b	rec

// A goal up to the names of bound variables is none, except for the symbols
// that pass it on to a recall.
	.macro	NOFORM
	cmp	w0, #GFORM
	csel	w0, wzr, w0, eq
	.endm

// h: PROVE_HYP. Frame: 8 goal, 20 A, 32 B
E104:	str	x30, [sp, #-48]!
	NOFORM
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	mov	w0, #GANY
	bl	ev
	stp	w0, w1, [sp, #20]
	str	w2, [sp, #28]
	SCOPE	w0, w1
	ldp	w0, w1, [sp, #8]
	ldr	w2, [sp, #16]
	bl	ev
	sub	SC, SC, #8
cut:	stp	w0, w1, [sp, #32]
	mov	w0, w2
	ldp	w1, w2, [sp, #20]
	bl	remove
	mov	w1, w0
	ldr	w0, [sp, #28]
	UNION
	mov	w2, w0
	ldp	w0, w1, [sp, #32]
	ldr	x30, [sp], #48
	add	INF, INF, #2
	b	rec

E103:	str	x30, [sp, #-48]!	// g
	NOFORM
	bl	ev
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	bl	hyparg
	ldr	w2, [sp, #16]
	add	x3, HS, x2, lsl #4
	ldp	w4, w5, [x3]
	and	w5, w5, #0xffffff
	cmp	w0, w5
	b.hs	err_hyp
	ldr	x3, [G, #g_hel]
	add	x3, x3, x4, lsl #2
	ldr	w0, [x3, x0, lsl #2]
	NODE	x1, x0
	ldrb	w1, [x1, #N_KF]
	tbnz	w1, #3, 1f
	WHOLE
	b	2f
1:	mov	w1, w0
	mov	w0, #GFORM
2:	bl	ev
	stp	w0, w1, [sp, #20]
	str	w2, [sp, #28]
	ldp	w0, w1, [sp, #8]
	ldr	w2, [sp, #16]
	b	cut

// (w0, w1) = conclusion a OP b: w0 = a, w1 = b
FUNC split
	ldr	w2, [G, #g_mp]
	cbz	w2, err_nomp
	NODE	x3, x0
	cbnz	w1, 1f
	ldr	w4, [x3, #N_T]
	tst	w4, #(7 << KSH)
	b.ne	err_mp
	ldp	w5, w1, [x3]
	NODE	x5, x5
	ldr	w4, [x5, #N_T]
	tst	w4, #(7 << KSH)
	b.ne	err_mp
	ldp	w5, w0, [x5]
	cmp	w5, w2
	b.ne	err_mp
	ret
1:	NODE	x2, x2			// an equation: is OP the constant = ?
	ldr	w4, [x2]
	cmp	w4, #NAME_EQ
	b.ne	err_mp
	ldr	w4, [x2, #N_T]
	and	w4, w4, #0xffffff
	add	x4, TY, x4, lsl #5
	ldr	w4, [x4, #Y_A0]
	ldr	w3, [x3, #N_T]
	and	w3, w3, #0xffffff
	cmp	w3, w4
	b.ne	err_mp
	ret

// (w0, w1, w2) = theorem a OP b, (w3, w4, w5) = theorem for a:
// modus ponens. Another theorem than a is accepted; a stays.
FUNC modusponens
	stp	x30, x2, [sp, #-48]!
	stp	w3, w4, [sp, #16]
	str	w5, [sp, #24]
	bl	split
	stp	w0, w1, [sp, #28]
	bl	norm
	ldp	w2, w3, [sp, #16]
	cmp	w0, w2
	ccmp	w1, w3, #0, eq
	b.eq	1f
	bl	aeq2
	cbnz	w0, 1f
	ldr	w0, [sp, #28]
	bl	single
	mov	w1, w0
	ldr	w0, [sp, #24]
	UNION
	b	2f
1:	ldr	w0, [sp, #24]
2:	ldr	w1, [sp, #8]
	UNION
	mov	w5, w0
	ldr	w0, [sp, #32]
	bl	norm
	mov	w2, w5
	ldr	x30, [sp], #48
	add	INF, INF, #4
	ret

E97:	NUM	w4			// a
	str	x30, [sp, #-32]!
	str	w4, [sp, #8]
	ldr	w0, [G, #g_mp]
	cbz	w0, err_nomp
	mov	w0, #GANY
	bl	ev
1:	ldr	w4, [sp, #8]
	subs	w4, w4, #1
	b.lo	2f
	str	w4, [sp, #8]
	stp	w0, w1, [sp, #16]
	str	w2, [sp, #24]
	bl	split
	WHOLE
	bl	ev
	mov	w3, w0
	mov	w4, w1
	mov	w5, w2
	ldp	w0, w1, [sp, #16]
	ldr	w2, [sp, #24]
	bl	modusponens
	b	1b
2:	ldr	x30, [sp], #32
	b	rec

E109:	mov	w0, #GANY		// m
E110:	str	x30, [sp, #-48]!	// n
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	mov	w0, #GANY
	bl	ev
	stp	w0, w1, [sp, #20]
	str	w2, [sp, #28]
	ldr	w3, [sp, #8]
	sub	w4, w3, #GEQ
	cmp	w4, #1
	mov	w3, #GANY
	b.hi	1f
	bl	termof			// goal a OP t
	mov	w1, w0
	ldr	w0, [G, #g_mp]
	cbz	w0, err_nomp
	bl	app
	str	w0, [sp, #32]
	ldr	w3, [sp, #8]
	ldp	w0, w1, [sp, #12]
	cmp	w3, #GEQ
	csel	w1, w1, wzr, eq
	bl	termof
	mov	w1, w0
	ldr	w0, [sp, #32]
	bl	app
	WHOLE
	mov	w3, w0
1:	mov	w0, w3
	bl	ev
	ldp	w3, w4, [sp, #20]
	ldr	w5, [sp, #28]
	bl	modusponens
	ldr	x30, [sp], #48
	b	rec
