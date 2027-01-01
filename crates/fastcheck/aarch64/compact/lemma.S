// Theorems as rules: i j k l { } [ ] ; and ,
//
// A plan holds what the uses of one theorem with one symbol have in common.
// During a use, the values of the variables are in the frame. They are
// written to the nodes of the variables (N_ST, N_M) before each matching or
// substitution, because the premises may use the same theorem again.

// (w0, w1, w2) = theorem, w3 = number of premises * 16 + symbol (0 to 7):
// x0 = address of the plan
FUNC getplan
	orr	x4, x0, x1, lsl #32
	orr	x5, x2, x3, lsl #32
	// a numbered theorem remembers its latest plan (offset / 8)
	ldr	x13, [G, #g_latest]
	ldp	x7, x9, [x13]
	ldr	x8, [G, #g_plans]
	lsr	x10, x9, #32
	add	x10, x8, x10, lsl #3
	cmp	x7, x4
	ccmp	w9, w2, #0, eq
	csel	x13, x13, xzr, eq
	b.ne	4f
	ldp	x11, x12, [x10]
	cmp	x11, x4
	ccmp	x12, x5, #0, eq
	b.ne	4f
	mov	x0, x10
	ret
4:	crc32cx	w6, wzr, x4
	crc32cx	w6, w6, x5
	ldp	x7, x9, [G, #(g_plantab + W_NUM)]
	cmp	x7, x9
	b.hs	6f
1:	ldp	x7, x14, [G, #g_plantab]	// slots { offset / 8, hash }
	ldr	x8, [G, #g_plans]
	mov	w15, w6
2:	and	x15, x15, x14
	ldr	x9, [x7, x15, lsl #3]
	cbz	x9, 3f
	add	x15, x15, #1
	lsr	x10, x9, #32
	cmp	w10, w6
	b.ne	2b
	mov	w9, w9
	add	x10, x8, x9, lsl #3
	ldp	x11, x12, [x10]
	cmp	x11, x4
	ccmp	x12, x5, #0, eq
	b.ne	2b
	mov	x0, x10
	cbz	x13, 5f
	str	w9, [x13, #12]
5:	ret
6:	stp	x30, x0, [sp, #-16]!
	add	x0, G, #g_plantab
	bl	grow
	ldp	x30, x0, [sp], #16
	b	1b
3:	// a new plan. Frame: 8 plan, 16 hash slot, 24 hash
	str	x30, [sp, #-32]!
	add	x7, x7, x15, lsl #3
	stp	x7, x6, [sp, #16]
	ldr	x10, [G, #g_plantop]
	str	x10, [sp, #8]
	lsr	w11, w3, #4		// number of premises
	mov	x12, #(PL_PR + 64)
	mov	x13, #(PR_SIZE + 4)
	madd	x12, x11, x13, x12
	add	x12, x10, x12
	ldr	x13, [G, #g_planend]
	cmp	x12, x13
	b.hs	err_plans
	stp	x4, x5, [x10]
	str	w11, [x10, #PL_NP]
	str	w2, [x10, #PL_BH]
	add	x12, x10, #PL_PR	// next premise
	ubfx	w9, w3, #LO_EQ, #1
	subs	w11, w11, w9
	b.lo	err_premises
	tbz	w3, #LO_HYP, 5f
	str	wzr, [x10, #PL_BH]	// all hypotheses are premises
	add	x4, HS, x2, lsl #4
	ldp	w5, w6, [x4]
	and	w6, w6, #0xffffff
	subs	w11, w11, w6
	b.lo	err_premises
	ldr	x7, [G, #g_hel]
	add	x5, x7, x5, lsl #2
	mov	w13, w0
	mov	w14, w1
4:	cbz	w6, 41f
	ldr	w0, [x5], #4
	sub	w6, w6, #1
	mov	w7, #(1 << PF_HYP)
	bl	addpremise
	b	4b
41:	mov	w0, w13
	mov	w1, w14
5:	mov	w4, #5
	mul	w4, w11, w4
	add	w4, w4, #1
	str	x4, [x10, #PL_INF]
6:	cbz	w11, 7f
	bl	split			// keeps x6 to x17
	mov	w13, w1
	mov	w7, #0
	bl	addpremise
	mov	w0, w13
	bl	norm
	sub	w11, w11, #1
	b	6b
7:	ldr	w3, [x10, #PL_KEY]
	tbz	w3, #LO_EQ, 8f
	cbz	w1, err_lemma_eq
	mov	w13, w1
	mov	w7, #0
	bl	addpremise
	mov	w0, w13
	bl	norm
8:	stp	w0, w1, [x10, #PL_CL]
	// variables, in the order of their first occurrence
	str	x12, [x10, #PL_VARS]
	mov	x10, x12
	mov	w11, #0
	mov	x16, #0
	ldr	x12, [G, #g_fst]
	FRESH	w13
	FRESH	w17
	ldr	x15, [sp, #8]
	ldr	w0, [x15, #PL_L]
	bl	collect
	ldr	w0, [x15, #PL_R]
	bl	collect
	ldr	w2, [x15, #PL_H]
	add	x3, HS, x2, lsl #4
	ldp	w4, w5, [x3]
	and	w5, w5, #0xffffff
	ldr	x6, [G, #g_hel]
	add	x6, x6, x4, lsl #2
9:	cbz	w5, 10f
	ldr	w0, [x6], #4
	sub	w5, w5, #1
	bl	collect
	b	9b
10:	str	w11, [x15, #PL_NV]
	ldr	x4, [G, #g_planend]
	add	x5, x10, x11, lsl #2
	add	x5, x5, #7
	and	x5, x5, #~7
	cmp	x5, x4
	b.hs	err_plans
	str	x5, [G, #g_plantop]
	mov	x4, #0			// N_BL of all variables
	mov	w5, #0
11:	cmp	w5, w11
	b.hs	12f
	ldr	w0, [x10, x5, lsl #2]
	NODE	x1, x0
	ldr	x1, [x1, #N_BL]
	orr	x4, x4, x1
	add	w5, w5, #1
	b	11b
12:	str	x4, [x15, #PL_BL]
	// masks of the statements
	ldr	w14, [x15, #PL_NP]
	add	x13, x15, #PL_PR
	cmp	w11, #64
	b.hi	14f			// computed when needed, see bigmasks
13:	cbz	w14, 14f
	sub	w14, w14, #1
	ldr	w0, [x13, #PR_P]
	bl	varmask
	str	x12, [x13, #PR_MP]
	ldr	w0, [x13, #PR_L]
	bl	varmask
	str	x12, [x13, #PR_ML]
	ldr	w0, [x13, #PR_R]
	bl	varmask
	str	x12, [x13, #PR_MR]
	add	x13, x13, #PR_SIZE
	b	13b
14:	mov	x0, x15			// enter it into the hash table
	ldp	x7, x6, [sp, #16]
	ldr	x8, [G, #g_plans]
	sub	x9, x0, x8
	lsr	x9, x9, #3
	orr	x9, x9, x6, lsl #32
	str	x9, [x7]
	ldr	x9, [G, #(g_plantab + W_NUM)]
	add	x9, x9, #1
	str	x9, [G, #(g_plantab + W_NUM)]
	ldr	x30, [sp], #32
	ret

// w0 = statement, w7 = its first flag: add it at x12. Changes x0 to x4,
// x7 to x9.
addpremise:
	str	x30, [sp, #-16]!
	mov	w8, w0
	bl	norm
	cmp	w1, #0
	csel	w0, w0, wzr, ne
	stp	w8, w0, [x12, #PR_P]
	NODE	x2, x8
	NODE	x3, x0
	NODE	x4, x1
	ldr	w2, [x2, #N_T]
	ldr	w3, [x3, #N_T]
	ldr	w4, [x4, #N_T]
	tbz	w7, #PF_HYP, 1f
	ubfx	w2, w2, #(KSH + 3), #1
	ubfx	w3, w3, #(KSH + 3), #1
	ubfx	w4, w4, #(KSH + 3), #1
	orr	w7, w7, w2, lsl #PF_ABS
	orr	w7, w7, w3, lsl #PF_LABS
	orr	w7, w7, w4, lsl #PF_RABS
1:	stp	w1, w7, [x12, #PR_R]
	add	x12, x12, #PR_SIZE
	ldr	x30, [sp], #16
	ret

// w0 = term, x10 = variables, w11 = their number: x12 = mask of those that
// are free in the term. Changes x0 to x9 and x16, x17.
varmask:
	str	x30, [sp, #-16]!
	mov	x12, #0
	cbz	w0, 2f
	mov	w17, w0
	mov	w16, #0
1:	cmp	w16, w11
	b.hs	2f
	ldr	w0, [x10, x16, lsl #2]
	mov	w1, w17
	bl	free
	lsl	x0, x0, x16
	orr	x12, x12, x0
	add	w16, w16, #1
	b	1b
2:	ldr	x30, [sp], #16
	ret

// w0 = term: append its free variables to the list x10, whose length is
// w11, if they lack stamp w13. x16 = list of bound variables, x12 = array of
// stamps, w17 = stamp for visited terms. Changes x0 to x4, x11, x16, x17.
FUNC collect
	NODE	x1, x0
	ldr	x2, [x1, #N_BL]
	cbz	x2, 9f
	ldrb	w3, [x1, #N_KF]
	and	w3, w3, #7
	cmp	w3, #VAR
	b.eq	3f
	ldr	w2, [x12, x0, lsl #2]
	cmp	w2, w17
	b.eq	9f
	str	w17, [x12, x0, lsl #2]
	ldp	w0, w1, [x1]
	cbnz	w3, 1f
	DEPTH
	stp	x30, x1, [sp, #-16]!
	bl	collect
	ldp	x30, x0, [sp], #16
	b	collect
1:	cmp	w3, #ABS
	mov	w2, w0
	mov	w0, w1
	b.ne	collect
	DEPTH
	stp	x16, x2, [sp, #-32]!
	stp	x30, x17, [sp, #16]
	mov	x16, sp
	FRESH	w17
	bl	collect
	ldp	x30, x17, [sp, #16]
	ldr	x16, [sp], #32
	ret
3:	mov	x4, x16
4:	cbz	x4, 5f
	ldr	w2, [x4, #8]
	ldr	x4, [x4]
	cmp	w2, w0
	b.ne	4b
	ret
5:	ldr	w2, [x1, #N_ST]
	cmp	w2, w13
	b.eq	9f
	str	w13, [x1, #N_ST]
	ldr	x2, [G, #g_planend]
	add	x3, x10, x11, lsl #2
	add	x3, x3, #64
	cmp	x3, x2
	b.hs	err_plans
	str	w0, [x10, x11, lsl #2]
	add	w11, w11, #1
9:	ret

// ------------------------------------------------------------- matching
//
// w0 = pattern, w1 = term. Variables with stamp w13 get their value in N_M
// at their first free occurrence. w14 collects the outcome:
//   bit 0: the term is not the instance of the pattern
//   bit 1: a value mentions a bound variable
//   bit 2: a variable without value has no place in the term, or its type
//          differs
// If w14 is 0, the instance is exactly the term, also after renaming.
// x12 = N_BL of all variables, x15 = N_BL of the bound variables, x16 = list
// of bound variables, w17 = stamp of this list, x10 = array of stamps.
// Changes x0 to x9.
FUNC match
	NODE	x2, x0
	ldr	x3, [x2, #N_BL]
	tst	x3, x12
	b.ne	1f
	cmp	w0, w1
	b.ne	5f
	ret
5:	orr	w14, w14, #1
	ret
1:	ldrb	w4, [x2, #N_KF]
	NODE	x8, x1
	ands	w5, w4, #7
	b.ne	6f
	// A pair that was seen may be skipped if the outcome would be the same
	// here. If the pattern or the term mentions a bound variable, this holds
	// only below the same binders, and the mark is w17. Else it is w13.
	ldr	x9, [x8, #N_BL]
	orr	x9, x9, x3
	tst	x9, x15
	csel	w9, w13, w17, eq
	ldp	w6, w7, [x2, #N_ST]
	cmp	w6, w9
	ccmp	w7, w1, #0, eq
	b.eq	3f
	ldr	w9, [x8, #N_T]
	tst	w9, #(7 << KSH)
	b.ne	20f
	DEPTH
	stp	x30, x2, [sp, #-32]!
	ldp	w0, w3, [x2]
	mov	w9, w1
	ldp	w1, w4, [x8]
	stp	w9, w3, [sp, #16]
	str	w4, [sp, #24]
	bl	match
	ldp	w0, w1, [sp, #20]
	bl	match
	ldp	x30, x2, [sp]
	ldr	w1, [sp, #16]
	add	sp, sp, #32
	NODE	x8, x1
	ldr	x3, [x2, #N_BL]
	ldr	x9, [x8, #N_BL]
	orr	x9, x9, x3
	tst	x9, x15
	csel	w9, w13, w17, eq
	stp	w9, w1, [x2, #N_ST]
3:	ret
6:	cmp	w5, #VAR
	b.ne	12f
	tst	x3, x15
	b.eq	8f
	mov	x4, x16			// is it bound?
7:	cbz	x4, 8f
	ldr	w6, [x4, #8]
	ldr	x4, [x4]
	cmp	w6, w0
	b.ne	7b
	cmp	w0, w1
	b.ne	5b
	ret
8:	ldp	w6, w7, [x2, #N_ST]
	cmp	w6, w13
	b.eq	9f
	cmp	w0, w1			// no variable of the theorem
	b.ne	5b
	ret
9:	ldr	x6, [x8, #N_BL]
	tst	x6, x15
	b.eq	10f
	orr	w14, w14, #2
10:	cbz	w7, 11f
	cmp	w7, w1
	b.ne	5b
	ret
11:	ldr	w6, [x2, #N_T]
	ldr	w7, [x8, #N_T]
	eor	w6, w6, w7
	tst	w6, #0xffffff
	b.ne	13f
	str	w1, [x2, #N_M]
	ret
13:	orr	w14, w14, #1
	orr	w14, w14, #4
	ret
12:	// ABS
	ldrb	w9, [x8, #N_KF]
	and	w9, w9, #7
	cmp	w9, #ABS
	b.ne	20f
	ldp	w3, w0, [x2]
	ldp	w4, w1, [x8]
	cmp	w3, w4
	b.eq	14f
	orr	w14, w14, #1
14:	DEPTH
	stp	x16, x3, [sp, #-48]!	// list entry: next, variable
	stp	x30, x15, [sp, #16]
	str	x17, [sp, #32]
	NODE	x4, x4
	NODE	x3, x3
	ldr	x4, [x4, #N_BL]
	ldr	x3, [x3, #N_BL]
	orr	x15, x15, x4
	orr	x15, x15, x3
	mov	x16, sp
	FRESH	w17
	bl	match
	ldr	x16, [sp]
	ldp	x30, x15, [sp, #16]
	ldr	x17, [sp, #32]
	add	sp, sp, #48
	ret
20:	// the term has another form here
	orr	w14, w14, #1
	str	x30, [sp, #-16]!
	bl	unknown
	ldr	x30, [sp], #16
	orr	w14, w14, w0, lsl #2
	ret

// w0 = pattern: w0 = 1 if a variable without value is free in it, else 0.
// Changes x0 to x9.
FUNC unknown
	FRESH	w9
	stp	x30, x16, [sp, #-16]!
	bl	unknown1
	ldp	x30, x16, [sp], #16
	ret
unknown1:
	NODE	x1, x0
	ldr	x2, [x1, #N_BL]
	tst	x2, x12
	b.eq	8f
	ldrb	w3, [x1, #N_KF]
	and	w3, w3, #7
	cmp	w3, #VAR
	b.eq	3f
	ldr	w4, [x10, x0, lsl #2]
	cmp	w4, w9
	b.eq	8f
	str	w9, [x10, x0, lsl #2]
	ldp	w0, w1, [x1]
	cbnz	w3, 1f
	DEPTH
	stp	x30, x1, [sp, #-16]!
	bl	unknown1
	ldp	x30, x1, [sp], #16
	cbnz	w0, 9f
	mov	w0, w1
	b	unknown1
1:	cmp	w3, #ABS
	mov	w2, w0
	mov	w0, w1
	b.ne	unknown1
	DEPTH
	stp	x16, x2, [sp, #-32]!
	stp	x30, x9, [sp, #16]
	mov	x16, sp
	FRESH	w9
	bl	unknown1
	ldp	x30, x9, [sp, #16]
	ldr	x16, [sp], #32
	ret
3:	ldp	w2, w3, [x1, #N_ST]
	cmp	w2, w13
	ccmp	w3, #0, #0, eq
	b.ne	8f
	mov	x4, x16
4:	cbz	x4, 5f
	ldr	w2, [x4, #8]
	ldr	x4, [x4]
	cmp	w2, w0
	b.ne	4b
8:	mov	w0, #0
9:	ret
5:	mov	w0, #1
	ret

// ---------------------------------------------------------- use of a lemma

// Frame
#define U_LR   0
#define U_PL   8		// plan
#define U_GK   16		// goal
#define U_GA   20
#define U_GB   24
#define U_CL   28		// sides of the result if known from the goal
#define U_CR   32
#define U_H    36		// hypotheses of the result
#define U_OLD  40		// old sp
#define U_PS   48		// state of the premises
#define U_KN   56		// mask of the variables with values
#define U_QK   64		// goal of the present premise
#define U_QA   68
#define U_QB   72
#define U_J    76		// its number
#define U_LEFT 80		// number of premises left
#define U_STAY 96		// number of hypotheses that stay
#define U_T0   100
#define U_T1   104
#define U_SIZE 112		// values follow here
// State of a premise: theorem and a word
#define S_L    0
#define S_R    4
#define S_H    8
#define S_ST   12
#define S_PROOF 1		// has a proof
#define S_STAY  2		// u
#define S_AGREE 4		// the proof proves the statement

// Write the values at \vals to the nodes and set up the registers of match.
	.macro	MATCHREGS
	ldr	x3, [sp, #U_PL]
	add	x15, sp, #U_SIZE
	ldr	x16, [x3, #PL_VARS]
	ldr	w17, [x3, #PL_NV]
	bl	setpairs
	mov	w14, #0
	mov	x15, #0
	mov	x16, #0
	mov	w17, #0
	ldr	x10, [G, #g_fst]
	.endm

// x0 = plan, (w1, w2, w3) = goal. If the rule table found the plan, start at
// usematched: the first side of the goal is matched, with outcome w14, and
// the values are still in the nodes.
FUNC uselemma
	mov	w14, #-1
usematched:
	ldp	w4, w5, [x0, #PL_NV]
	add	w6, w4, #3
	and	w6, w6, #~3
	lsl	x6, x6, #2		// bytes for the values
	add	x8, x6, x5, lsl #4
	add	x9, x8, #U_SIZE
	sub	x9, sp, x9
	cmp	x9, SL
	b.lt	err_deep
	mov	x10, sp
	mov	sp, x9
	stp	x30, x0, [sp, #U_LR]
	stp	w1, w2, [sp, #U_GK]
	stp	w3, wzr, [sp, #U_GB]
	stp	wzr, wzr, [sp, #U_CR]
	add	x11, sp, #U_SIZE
	add	x12, x11, x6
	stp	x10, x12, [sp, #U_OLD]
	str	xzr, [sp, #U_KN]
	str	w5, [sp, #U_LEFT]
	str	wzr, [sp, #U_STAY]
	cbz	x8, 2f
1:	stp	xzr, xzr, [x11], #16
	subs	x8, x8, #16
	b.hi	1b
2:

	// 1. match the conclusion with the goal
	cbz	w1, 9f
	tbz	w14, #31, 8f
	ldp	w4, w5, [x0, #PL_CL]
	cmp	w1, #GEQ
	b.eq	3f
	b.hi	4f
	cbz	w5, 9f			// left or right, but no equation
	MATCHREGS
	ldr	x3, [sp, #U_PL]
	ldr	w4, [sp, #U_GK]
	sub	w5, w4, #GLEFT
	add	x3, x3, #PL_CL
	ldr	w0, [x3, x5, lsl #2]
	ldr	w1, [sp, #U_GA]
	bl	match
21:	tbnz	w14, #2, err_match
	cbnz	w14, 7f
	ldp	w1, w2, [sp, #U_GK]
	add	x3, sp, #(U_CL - 4)
	str	w2, [x3, x1, lsl #2]
	b	7f
3:	cbz	w5, 5f			// whole equation
	MATCHREGS
	ldr	x3, [sp, #U_PL]
	ldr	w0, [x3, #PL_CL]
	ldr	w1, [sp, #U_GA]
	bl	match
30:	cbnz	w14, 31f
	ldr	w1, [sp, #U_GA]
	str	w1, [sp, #U_CL]
31:	tbnz	w14, #2, err_match
	cbz	w14, 32f
	// The right side has its own outcome. A pair that failed on the left may
	// not be skipped here, so the marks need a new stamp.
	bl	storevals
	MATCHREGS
32:	ldr	x3, [sp, #U_PL]
	ldr	w0, [x3, #PL_CR]
	ldr	w1, [sp, #U_GB]
	bl	match
	tbnz	w14, #2, err_match
	cbnz	w14, 7f
	ldr	w1, [sp, #U_GB]
	str	w1, [sp, #U_CR]
	b	7f
4:	cmp	w1, #GFORM
	b.eq	9f			// as no goal
	ldr	w0, [sp, #U_GA]
	str	w0, [sp, #U_T0]
	mov	w0, w4
	mov	w1, w5
	bl	termof
	b	6f
5:	NODE	x5, x4			// equation as an instance of a statement
	ldr	x5, [x5, #N_BL]
	cbz	x5, 9f
	str	w4, [sp, #U_T1]
	mov	w0, w2
	mov	w1, w3
	bl	mkeq
	str	w0, [sp, #U_T0]
	ldr	w0, [sp, #U_T1]
6:	str	w0, [sp, #U_T1]
	MATCHREGS
	ldr	w0, [sp, #U_T1]
	ldr	w1, [sp, #U_T0]
	bl	match
61:	tbnz	w14, #2, err_match
	cbnz	w14, 7f
	ldp	w0, w1, [sp, #U_GA]
	ldr	w2, [sp, #U_GK]
	cmp	w2, #GEQ
	csel	w1, w1, wzr, eq
	stp	w0, w1, [sp, #U_CL]
	b	7f
8:	// Matched before. The right side of an equation is still to be matched.
	// x13, x15 and x16 are as match needs them, the others are not.
	ldr	x12, [x0, #PL_BL]
	ldr	x10, [G, #g_fst]
	mov	w17, #0
	cmp	w1, #GEQ
	b.eq	30b
	b.lo	21b
	b	61b
7:	bl	storevals
9:	// 2. written terms
	ldr	x3, [sp, #U_PL]
	ldr	w4, [x3, #PL_KEY]
	tbz	w4, #LO_FIRST, premises
	bl	written

	// 3. premises
premises:
	ldr	w5, [sp, #U_LEFT]
	cbz	w5, final
	sub	w5, w5, #1
	str	w5, [sp, #U_LEFT]
	ldr	x3, [sp, #U_PL]
	ldr	w4, [x3, #PL_NV]
	cmp	w4, #64
	b.hi	bigscan
scan:	ldr	x4, [sp, #U_KN]
	ldr	x5, [sp, #U_PS]
	ldr	w6, [x3, #PL_NP]
	add	x7, x3, #PL_PR
	mov	w8, #-1			// first one without a proof
	mov	w9, #0
1:	ldr	w10, [x5, #S_ST]
	cbnz	w10, 3f
	cmn	w8, #1
	csel	w8, w9, w8, eq
	ldr	x11, [x7, #PR_MP]
	ldp	w12, w13, [x7, #PR_R]	// right side, flags
	bics	xzr, x11, x4
	b.ne	2f
	ubfx	w0, w13, #PF_ABS, #1	// all variables are known
	add	w0, w0, #4		// 4 whole, 5 shape
	b	5f
2:	cbz	w12, 3f
	ldp	x11, x12, [x7, #PR_ML]
	bics	xzr, x11, x4
	b.ne	21f
	mov	w0, #GLEFT
	tbz	w13, #PF_LABS, 5f
21:	bics	xzr, x12, x4
	b.ne	3f
	mov	w0, #GRIGHT
	tbz	w13, #PF_RABS, 5f
3:	add	x5, x5, #16
	add	x7, x7, #PR_SIZE
	add	w9, w9, #1
	cmp	w9, w6
	b.lo	1b
	mov	w0, #GANY		// nothing is known of any premise
	mov	w9, w8
	mov	w10, #PR_SIZE
	add	x7, x3, #PL_PR
	umaddl	x7, w9, w10, x7
	ldr	w13, [x7, #PR_FL]
5:	// w9 = premise, x7 = its place in the plan, w0 = kind of its goal
	str	w9, [sp, #U_J]
	str	w0, [sp, #U_QK]
	stp	wzr, wzr, [sp, #U_QA]
	str	x7, [sp, #U_T0]
	cbz	w0, 8f
	add	x15, sp, #U_SIZE
	ldr	x16, [x3, #PL_VARS]
	ldr	w17, [x3, #PL_NV]
	bl	setpairs
	ldr	x7, [sp, #U_T0]
	ldr	w0, [sp, #U_QK]
	cmp	w0, #GST
	b.eq	6f
	b.hi	7f
	ldr	w0, [x7, x0, lsl #2]	// PR_L or PR_R
	bl	vs
	str	w0, [sp, #U_QA]
	b	8f
6:	ldp	w0, w1, [x7, #PR_P]
	cbnz	w1, 61f
	bl	vs
	bl	norm
	stp	w0, w1, [sp, #U_QA]
	cbz	w1, 8f
	mov	w0, #GEQ
	str	w0, [sp, #U_QK]
	b	8f
61:	mov	w0, w1
	bl	vs
	str	w0, [sp, #U_QA]
	ldr	x7, [sp, #U_T0]
	ldr	w0, [x7, #PR_R]
	bl	vs
	str	w0, [sp, #U_QB]
	mov	w0, #GEQ
	str	w0, [sp, #U_QK]
	b	8f
7:	ldr	w0, [x7, #PR_P]
	bl	vs
	str	w0, [sp, #U_QA]
8:	ldr	x7, [sp, #U_T0]
	ldr	w3, [x7, #PR_FL]
	and	w3, w3, #(1 << PF_HYP)
	ldp	w0, w1, [sp, #U_QK]
	ldr	w2, [sp, #U_QB]
	bl	evp

	// store the result and match the statement with it
	ldr	x5, [sp, #U_PS]
	ldr	w9, [sp, #U_J]
	add	x5, x5, x9, lsl #4
	stp	w0, w1, [x5]
	mov	w10, #S_PROOF
	cmn	w2, #1
	b.ne	9f
	ldr	w10, [sp, #U_STAY]
	add	w10, w10, #1
	str	w10, [sp, #U_STAY]
	mov	w10, #S_STAY
	mov	w2, #0
9:	stp	w2, w10, [x5, #S_H]
	ldr	w4, [sp, #U_QK]
	cmp	w4, #GEQ
	b.hs	20f
	ldr	x7, [sp, #U_T0]		// something is unknown
	ldr	w2, [x7, #PR_R]
	cbz	w1, 10f
	cbz	w2, 10f
	MATCHREGS
	ldr	x5, [sp, #U_PS]
	ldr	w9, [sp, #U_J]
	add	x5, x5, x9, lsl #4
	ldr	w1, [x5, #S_L]
	ldp	w4, w2, [sp, #U_QK]
	cmp	w4, #GLEFT
	b.ne	91f
	cmp	w1, w2			// the left side is the goal
	cset	w14, ne
	b	92f
91:	ldr	x7, [sp, #U_T0]
	ldr	w0, [x7, #PR_L]
	bl	match
92:	ldr	x5, [sp, #U_PS]
	ldr	w9, [sp, #U_J]
	add	x5, x5, x9, lsl #4
	ldr	w1, [x5, #S_R]
	ldp	w4, w2, [sp, #U_QK]
	cmp	w4, #GRIGHT
	b.ne	93f
	cmp	w1, w2
	cset	w0, ne
	orr	w14, w14, w0
	b	11f
93:	ldr	x7, [sp, #U_T0]
	ldr	w0, [x7, #PR_R]
	bl	match
	b	11f
10:	bl	termof
	str	w0, [sp, #U_QB]
	MATCHREGS
	ldr	x7, [sp, #U_T0]
	ldr	w0, [x7, #PR_P]
	ldr	w1, [sp, #U_QB]
	bl	match
11:	tbnz	w14, #2, err_match
	cbnz	w14, 12f
	bl	setagree
12:	bl	storevals
	b	premises
20:	// the goal was complete: compare with it
	tbnz	w10, #1, premises
	ldp	w2, w3, [sp, #U_QA]
	cmp	w0, w2
	ccmp	w1, w3, #0, eq
	b.eq	23f
	cmp	w4, #GFORM
	b.ne	22f
	mov	w0, w2
	bl	norm
	ldr	x5, [sp, #U_PS]
	ldr	w9, [sp, #U_J]
	add	x5, x5, x9, lsl #4
	ldp	w2, w3, [x5]
22:	bl	aeq2
	cbz	w0, premises
23:	bl	setagree
	b	premises

setagree:
	ldr	x5, [sp, #U_PS]
	ldr	w9, [sp, #U_J]
	add	x5, x5, x9, lsl #4
	ldr	w0, [x5, #S_ST]
	and	w1, w0, #S_PROOF	// not for a hypothesis that stays
	orr	w0, w0, w1, lsl #2	// S_AGREE
	str	w0, [x5, #S_ST]
	ret

// More than 64 variables: the masks of the premises are 0 if all variables
// are known, else 1. They are valid only until the next evaluation.
bigscan:
	MATCHREGS
	str	xzr, [sp, #U_KN]
	ldr	x3, [sp, #U_PL]
	add	x7, x3, #PL_PR
	ldr	w8, [x3, #PL_NP]
1:	ldr	w0, [x7, #PR_P]
	stp	x7, x8, [sp, #-16]!
	bl	unknown
	ldr	x7, [sp]
	str	x0, [x7, #PR_MP]
	ldr	w0, [x7, #PR_L]
	bl	unknown
	ldr	x7, [sp]
	str	x0, [x7, #PR_ML]
	ldr	w0, [x7, #PR_R]
	bl	unknown
	ldp	x7, x8, [sp], #16
	str	x0, [x7, #PR_MR]
	add	x7, x7, #PR_SIZE
	subs	w8, w8, #1
	b.ne	1b
	ldr	x3, [sp, #U_PL]
	b	scan

	// 4. written terms for the variables that are left
final:	bl	written

	// 5. the result. First find out which proofs prove their statement.
	ldr	x3, [sp, #U_PL]
	ldr	x4, [x3, #PL_INF]
	add	INF, INF, x4
	ldr	w4, [x3, #PL_NP]
	str	w4, [sp, #U_J]
	cbz	w4, 5f
1:	ldr	w9, [sp, #U_J]
	subs	w9, w9, #1
	b.lo	5f
	str	w9, [sp, #U_J]
	ldr	x5, [sp, #U_PS]
	add	x5, x5, x9, lsl #4
	ldr	w4, [x5, #S_ST]
	tbz	w4, #0, 1b		// stays
	add	INF, INF, #2
	tbnz	w4, #2, 1b		// agrees
	bl	instance
	ldr	x5, [sp, #U_PS]
	ldr	w9, [sp, #U_J]
	add	x5, x5, x9, lsl #4
	ldp	w2, w3, [x5]
	cmp	w0, w2
	ccmp	w1, w3, #0, eq
	b.eq	2f
	bl	aeq2
	cbnz	w0, 2f
	ldr	w4, [sp, #U_STAY]
	add	w4, w4, #1
	str	w4, [sp, #U_STAY]
	b	1b
2:	bl	setagree
	b	1b

5:	// hypotheses that are no premises
	ldr	x3, [sp, #U_PL]
	ldr	w0, [x3, #PL_BH]
	str	w0, [sp, #U_H]
	cbz	w0, 6f
	add	x1, HS, x0, lsl #4
	ldr	x1, [x1, #H_BL]
	cbz	x1, 6f
	ldr	x3, [sp, #U_PL]
	add	x15, sp, #U_SIZE
	ldr	x16, [x3, #PL_VARS]
	ldr	w17, [x3, #PL_NV]
	bl	setpairs
	ldr	w0, [sp, #U_H]
	adr	x10, vs
	bl	hmap
	str	w0, [sp, #U_H]
6:	// the cuts, in the order of the premises
	str	wzr, [sp, #U_J]
7:	ldr	w9, [sp, #U_J]
	ldr	x3, [sp, #U_PL]
	ldr	w4, [x3, #PL_NP]
	cmp	w9, w4
	b.hs	12f
	add	w5, w9, #1
	str	w5, [sp, #U_J]
	ldr	x5, [sp, #U_PS]
	add	x5, x5, x9, lsl #4
	ldp	w1, w2, [x5]
	ldp	w6, w7, [x5, #S_H]
	tbz	w7, #0, 7b
	ldr	w8, [x3, #PL_KEY]
	tbz	w8, #LO_EQ, 8f
	add	w9, w9, #1
	cmp	w9, w4
	b.ne	8f
	sub	INF, INF, #1		// the last one is an argument of EQ_MP
	tbz	w7, #2, err_eqmp
	b	9f
8:	ldr	w0, [sp, #U_H]
	str	w6, [sp, #U_T0]
	cbz	w0, 10f
	bl	remove
	ldr	w1, [sp, #U_T0]
	UNION
	str	w0, [sp, #U_H]
	b	7b
9:	str	w6, [sp, #U_T0]
	ldr	w0, [sp, #U_H]
	mov	w1, w6
	ldr	w2, [sp, #U_STAY]
	cbnz	w2, 12f			// its hypotheses are added last
	UNION
	str	w0, [sp, #U_H]
	b	7b
10:	str	w6, [sp, #U_H]
	b	7b
12:	ldr	w0, [sp, #U_STAY]
	cbnz	w0, stays

result:	ldp	w0, w1, [sp, #U_CL]
	ldr	x3, [sp, #U_PL]
	ldr	w4, [x3, #PL_CR]
	cbz	w4, 14f
	cbz	w0, 13f
	cbnz	w1, 16f
13:	add	x15, sp, #U_SIZE
	ldr	x16, [x3, #PL_VARS]
	ldr	w17, [x3, #PL_NV]
	bl	setpairs
	ldr	w0, [sp, #U_CL]
	cbnz	w0, 131f
	ldr	x3, [sp, #U_PL]
	ldr	w0, [x3, #PL_CL]
	bl	vs
	str	w0, [sp, #U_CL]
131:	ldr	w0, [sp, #U_CR]
	cbnz	w0, 132f
	ldr	x3, [sp, #U_PL]
	ldr	w0, [x3, #PL_CR]
	bl	vs
	str	w0, [sp, #U_CR]
132:	ldp	w0, w1, [sp, #U_CL]
	b	16f
14:	cbnz	w0, 16f
	add	x15, sp, #U_SIZE
	ldr	x16, [x3, #PL_VARS]
	ldr	w17, [x3, #PL_NV]
	bl	setpairs
	ldr	x3, [sp, #U_PL]
	ldr	w0, [x3, #PL_CL]
	bl	vs
	bl	norm
16:	ldr	w2, [sp, #U_H]
	ldr	x30, [sp, #U_LR]
	ldr	x10, [sp, #U_OLD]
	mov	sp, x10
	b	rec

// Some statements stay hypotheses. A cut for another premise removes them
// if it proves the same statement.
stays:	str	wzr, [sp, #U_J]
1:	ldr	w9, [sp, #U_J]
	ldr	x3, [sp, #U_PL]
	ldr	w4, [x3, #PL_NP]
	cmp	w9, w4
	b.hs	8f
	ldr	x5, [sp, #U_PS]
	add	x5, x5, x9, lsl #4
	ldr	w4, [x5, #S_ST]
	tbnz	w4, #2, 7f		// agrees, so it is gone
	bl	instance
	stp	w0, w1, [sp, #U_QA]
	str	wzr, [sp, #U_LEFT]	// number of the other premise
2:	ldr	w9, [sp, #U_LEFT]
	ldr	x3, [sp, #U_PL]
	ldp	w10, w4, [x3, #PL_NV]
	ldr	w8, [x3, #PL_KEY]
	ubfx	w8, w8, #LO_EQ, #1
	sub	w4, w4, w8
	cmp	w9, w4
	b.hs	4f
	ldr	x5, [sp, #U_PS]
	add	x5, x5, x9, lsl #4
	add	w9, w9, #1
	str	w9, [sp, #U_LEFT]
	ldr	w4, [x5, #S_ST]
	tbz	w4, #0, 2b
	ldp	w2, w3, [x5]
	ldp	w0, w1, [sp, #U_QA]
	bl	aeq2
	cbz	w0, 2b
	b	7f
4:	ldp	w0, w1, [sp, #U_QA]
	bl	termof
	bl	single
	mov	w1, w0
	ldr	w0, [sp, #U_H]
	UNION
	str	w0, [sp, #U_H]
7:	ldr	w9, [sp, #U_J]
	add	w9, w9, #1
	str	w9, [sp, #U_J]
	b	1b
8:	ldr	x3, [sp, #U_PL]
	ldr	w8, [x3, #PL_KEY]
	tbz	w8, #LO_EQ, result
	ldr	w0, [sp, #U_H]
	ldr	w1, [sp, #U_T0]
	UNION
	str	w0, [sp, #U_H]
	b	result

// w0 .. = statement of premise U_J with the values, as two sides
instance:
	str	x30, [sp, #-16]!
	ldr	x3, [sp, #(16 + U_PL)]
	ldr	w9, [sp, #(16 + U_J)]
	mov	w10, #PR_SIZE
	add	x7, x3, #PL_PR
	umaddl	x7, w9, w10, x7
	str	x7, [sp, #8]
	add	x15, sp, #(16 + U_SIZE)
	ldr	x16, [x3, #PL_VARS]
	ldr	w17, [x3, #PL_NV]
	bl	setpairs
	ldr	x7, [sp, #8]
	ldr	w0, [x7]
	bl	vs
	ldr	x30, [sp], #16
	b	norm

// Copy the values from the nodes to the frame and compute the mask
storevals:
	ldr	x3, [sp, #U_PL]
	add	x5, sp, #U_SIZE
	ldr	x4, [x3, #PL_VARS]
	ldr	w6, [x3, #PL_NV]
	mov	x7, #0
	mov	x8, #0
1:	cmp	w8, w6
	b.hs	2f
	ldr	w0, [x4, x8, lsl #2]
	NODE	x1, x0
	ldr	w0, [x1, #N_M]
	str	w0, [x5, x8, lsl #2]
	cmp	w0, #0
	cset	x1, ne
	lsl	x1, x1, x8
	orr	x7, x7, x1
	add	w8, w8, #1
	b	1b
2:	str	x7, [sp, #U_KN]
	ret

// Read a term for every variable without a value
written:
	stp	x30, xzr, [sp, #-16]!
1:	ldr	x8, [sp, #8]
	ldr	x3, [sp, #(16 + U_PL)]
	ldr	w4, [x3, #PL_NV]
	add	x5, sp, #(16 + U_SIZE)
2:	cmp	w8, w4
	b.hs	3f
	ldr	w0, [x5, x8, lsl #2]
	add	w8, w8, #1
	cbnz	w0, 2b
	str	x8, [sp, #8]
	bl	tm
	ldr	x8, [sp, #8]
	sub	w8, w8, #1
	ldr	x3, [sp, #(16 + U_PL)]
	add	x5, sp, #(16 + U_SIZE)
	str	w0, [x5, x8, lsl #2]
	ldr	x4, [x3, #PL_VARS]
	ldr	w1, [x4, x8, lsl #2]
	NODE	x0, x0
	NODE	x1, x1
	ldr	w0, [x0, #N_T]
	ldr	w1, [x1, #N_T]
	eor	w0, w0, w1
	tst	w0, #0xffffff
	b.ne	err_written
	ldr	x7, [sp, #(16 + U_KN)]
	mov	x1, #1
	lsl	x1, x1, x8
	orr	x7, x7, x1
	str	x7, [sp, #(16 + U_KN)]
	b	1b
3:	ldr	x30, [sp], #16
	ret

// --------------------------------------------------------------- symbols

	.macro	LEMMA c, op
E\c:	NUM	w4
	mov	w5, #\op
	b	lemma
S\c:	NUM	w4
	mov	w5, #(\op + (1 << LO_ENTER))
	b	lemma
	.endm
	LEMMA	105, 1			// i
	LEMMA	106, 0			// j
	LEMMA	107, 5			// k
	LEMMA	108, 4			// l
	LEMMA	123, 3			// {
	LEMMA	125, 2			// }
	LEMMA	91, 7			// [
	LEMMA	93, 6			// ]

// Frame: 8 goal, 20 number and symbol
lemma:	str	x30, [sp, #-32]!
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	lsr	w6, w4, #24
	cbnz	w6, err_premises
	orr	w4, w5, w4, lsl #4
	str	w4, [sp, #20]
	mov	w0, #GANY
	bl	ev
	ldr	w3, [sp, #20]
	and	w3, w3, #~(1 << LO_ENTER)
	bl	getplan
	ldr	w3, [sp, #20]
	tbnz	w3, #LO_ENTER, 1f
	ldp	w1, w2, [sp, #8]
	ldr	w3, [sp, #16]
	ldr	x30, [sp], #32
	b	uselemma
1:	str	x0, [sp, #24]
	ldr	w1, [sp, #8]
	bl	enter
	ldr	x0, [sp, #24]
	ldp	w1, w2, [sp, #8]
	ldr	w3, [sp, #16]
	ldr	x30, [sp], #32
	b	uselemma

E59:	// ;
FUNC evs
	DISPATCH jt_lemma
	CURSOR	evs, S

// ------------------------------------------------------------ rule table
//
// The patterns form a tree: a path from the root spells a pattern, read
// from left to right. Node: child for a free variable, plan of the pattern
// that ends here (offset / 8), symbol and child of the first edge. Bit 31 of
// this child is set if there are more; they are in a hash table with the key
// node * 2^32 + symbol. Nodes 1 to 3 are the roots for left sides, right
// sides and statements.
#define SY_COMB  0x40000000
#define SY_ABS   0x60000000
#define SY_BOUND 0x80000000	// + index; a constant is its term

// w10 = node, w1 = symbol: w10 = child, made if it does not exist.
// Changes x0 to x9.
FUNC step
	ldr	x9, [G, #g_trie]
	add	x9, x9, x10, lsl #4
	ldp	w2, w3, [x9, #8]
	cbz	w2, 4f			// the first edge
	cmp	w2, w1
	b.eq	5f
	orr	w3, w3, #0x80000000
	str	w3, [x9, #12]
	orr	x2, x1, x10, lsl #32
	ldp	x3, x4, [G, #g_edges]	// and the mask
	crc32cx	w5, wzr, x2
1:	and	x5, x5, x4
	add	x6, x3, x5, lsl #4
	ldp	x7, x8, [x6]
	cbz	x7, 2f
	add	x5, x5, #1
	cmp	x7, x2
	b.ne	1b
	mov	w10, w8
	ret
2:	ldr	w0, [G, #g_ntrie]
	tbnz	w0, #24, err_plans
	add	w7, w0, #1
	str	w7, [G, #g_ntrie]
	ldr	x9, [G, #g_trie]
	add	x9, x9, x0, lsl #4
	stp	xzr, xzr, [x9]
	stp	x2, x0, [x6]
	mov	w10, w0
	cmp	x0, x4, lsr #1
	b.hs	3f
	ret
4:	ldr	w10, [G, #g_ntrie]
	tbnz	w10, #24, err_plans
	add	w7, w10, #1
	str	w7, [G, #g_ntrie]
	stp	w1, w10, [x9, #8]
	ldr	x9, [G, #g_trie]
	add	x9, x9, x10, lsl #4
	stp	xzr, xzr, [x9]
	ret
5:	and	w10, w3, #0x7fffffff
	ret
3:	// double the table
	stp	x30, x10, [sp, #-32]!
	add	x1, x4, #1
	tbnz	x1, #24, err_plans
	add	x0, x3, x1, lsl #4	// the place for the next size
	mov	x4, x0
	lsl	x5, x1, #5
	bl	zero
	ldp	x3, x4, [G, #g_edges]
	add	x9, x4, x4
	add	x9, x9, #1		// new mask
	add	x4, x3, x4, lsl #4	// last entry
41:	ldp	x7, x8, [x3], #16
	cbz	x7, 6f
	crc32cx	w5, wzr, x7
51:	and	x5, x5, x9
	add	x6, x0, x5, lsl #4
	add	x5, x5, #1
	ldr	x2, [x6]
	cbnz	x2, 51b
	stp	x7, x8, [x6]
6:	cmp	x3, x4
	b.ls	41b
	stp	x0, x9, [G, #g_edges]
	ldp	x30, x10, [sp], #32
	ret

// w0 = pattern: follow its path from node w10. x11 = list of bound variables
FUNC path
	NODE	x1, x0
	ldrb	w2, [x1, #N_KF]
	ands	w2, w2, #7
	b.ne	1f
	DEPTH
	stp	x30, x1, [sp, #-16]!
	mov	w1, #SY_COMB
	bl	step
	ldr	x1, [sp, #8]
	ldr	w0, [x1]
	bl	path
	ldp	x30, x1, [sp], #16
	ldr	w0, [x1, #N_B]
	b	path
1:	cmp	w2, #VAR
	b.eq	2f
	cmp	w2, #ABS
	mov	w1, w0
	b.ne	step			// constant
	NODE	x1, x0
	ldp	w2, w3, [x1]
	DEPTH
	stp	x11, x2, [sp, #-32]!
	stp	x30, x3, [sp, #16]
	mov	w1, #SY_ABS
	bl	step
	mov	x11, sp
	ldr	w0, [sp, #24]
	bl	path
	ldp	x30, x3, [sp, #16]
	ldr	x11, [sp], #32
	ret
2:	mov	x3, x11
	mov	w1, #SY_BOUND
3:	cbz	x3, 4f
	ldr	w4, [x3, #8]
	ldr	x3, [x3]
	cmp	w4, w0
	b.eq	step
	add	w1, w1, #1
	b	3b
4:	ldr	x3, [G, #g_trie]	// free variable
	add	x3, x3, x10, lsl #4
	ldr	w10, [x3]
	cbz	w10, 5f
	ret
5:	ldr	w10, [G, #g_ntrie]
	tbnz	w10, #24, err_plans
	add	w4, w10, #1
	str	w4, [G, #g_ntrie]
	str	w10, [x3]
	ldr	x4, [G, #g_trie]
	add	x4, x4, x10, lsl #4
	stp	xzr, xzr, [x4]
	ret

// x0 = plan, w1 = kind of the goal: enter the pattern if there is one
FUNC enter
	stp	x30, x0, [sp, #-16]!
	ldp	w2, w3, [x0, #PL_CL]
	mov	w0, w2
	mov	w10, #1
	cmp	w1, #GFORM
	b.eq	3f
	cbz	w1, 3f
	cbz	w3, 1f
	cmp	w1, #GRIGHT
	b.ne	2f
	mov	w0, w3
	mov	w10, #2
	b	2f
1:	cmp	w1, #GRIGHT
	b.ls	3f
	mov	w10, #3
2:	mov	x11, #0
	bl	path
	ldr	x0, [sp, #8]
	ldr	x1, [G, #g_plans]
	sub	x0, x0, x1
	lsr	x0, x0, #3
	ldr	x1, [G, #g_trie]
	add	x1, x1, x10, lsl #4
	str	w0, [x1, #4]
3:	ldr	x30, [sp], #16
	ret

// Lists for the search, 16 bytes each: { next (offset / 16), term, bound
// variables (offset / 16) } and { next, variable }. Offset 0 ends a list.

// , : a use from the table. Frame: 8 goal, 20 root, 24 term, 32 top of the
// lists, 40 number of choices left
E44:	str	x30, [sp, #-80]!
	stp	w0, w1, [sp, #8]
	str	w2, [sp, #16]
	cbz	w0, err_rule_goal
	cmp	w0, #GFORM
	b.eq	err_rule_goal
	mov	w10, #1
	cmp	w0, #GRIGHT
	cinc	w10, w10, eq
	cmp	w0, #GST
	mov	w2, #3
	csel	w10, w2, w10, eq
	stp	w10, w1, [sp, #20]
	mov	x17, sp			// choices are above this on the stack
	ldr	x11, [G, #g_cells]
	add	x12, x11, #32		// free place; entry 1 is the whole term
	stp	wzr, w1, [x11, #16]
	str	wzr, [x11, #24]
	mov	w13, #1			// what is left to read
	ldr	x14, [G, #g_trie]
	ldp	x15, x16, [G, #g_edges]
next:	add	x9, x14, x10, lsl #4
	ldp	w2, w3, [x9]		// child for a variable, plan
	cbz	w13, leaf
	add	x4, x11, x13, lsl #4
	ldp	w5, w6, [x4]		// rest, term
	ldr	w7, [x4, #8]		// bound variables
	cbz	w2, 1f
	DEPTH
	stp	x2, x5, [sp, #-16]!	// choice: node, rest
1:	NODE	x4, x6
	ldrb	w8, [x4, #N_KF]
	ands	w8, w8, #7
	b.ne	3f
	ldp	w0, w1, [x4]		// application: push both parts
	stp	w5, w1, [x12]
	str	w7, [x12, #8]
	sub	x2, x12, x11
	lsr	x2, x2, #4
	stp	w2, w0, [x12, #16]
	str	w7, [x12, #24]
	add	w13, w2, #1
	add	x12, x12, #32
	mov	w1, #SY_COMB
2:	ldp	w2, w3, [x9, #8]	// find the child for symbol w1
	cmp	w2, w1
	b.eq	23f
	tbz	w3, #31, back
	orr	x2, x1, x10, lsl #32
	crc32cx	w3, wzr, x2
21:	and	x3, x3, x16
	add	x4, x15, x3, lsl #4
	add	x3, x3, #1
	ldp	x4, x5, [x4]
	cbz	x4, back
	cmp	x4, x2
	b.ne	21b
	mov	w10, w5
22:	ldr	x2, [G, #g_cellend]
	cmp	x12, x2
	b.lo	next
	b	err_plans
23:	and	w10, w3, #0x7fffffff
	b	22b
3:	cmp	w8, #VAR
	b.eq	4f
	mov	w1, w6
	cmp	w8, #ABS
	b.eq	32f
	mov	w13, w5
	b	2b
32:	ldp	w0, w1, [x4]
	stp	w7, w0, [x12]		// new bound variable
	sub	x2, x12, x11
	lsr	x2, x2, #4
	stp	w5, w1, [x12, #16]
	str	w2, [x12, #24]
	add	w13, w2, #1
	add	x12, x12, #32
	mov	w1, #SY_ABS
	b	2b
4:	mov	w1, #SY_BOUND
	mov	w13, w5
5:	cbz	w7, back		// a free variable
	add	x4, x11, x7, lsl #4
	ldp	w7, w5, [x4]
	cmp	w5, w6
	b.eq	2b
	add	w1, w1, #1
	b	5b
back:	mov	x1, sp
	cmp	x1, x17
	b.eq	err_rule
	ldp	x10, x13, [sp], #16
	b	22b			// the failed choice may have added to the lists
leaf:	// does the pattern fit? Use the matching of lemmas for this.
	cbz	w3, back
	ldr	x4, [G, #g_plans]
	add	x4, x4, x3, lsl #3
	sub	sp, sp, #48
	stp	x4, x11, [sp]
	stp	x12, x17, [sp, #16]
	ldr	w17, [x4, #PL_NV]
	ldr	x16, [x4, #PL_VARS]
	FRESH	w13
	ldr	x12, [x4, #PL_BL]
	mov	w3, #0
1:	cmp	w3, w17
	b.hs	2f
	ldr	w0, [x16, x3, lsl #2]
	NODE	x0, x0
	stp	w13, wzr, [x0, #N_ST]
	add	w3, w3, #1
	b	1b
2:	mov	w14, #0
	mov	x15, #0
	mov	x16, #0
	ldr	x2, [sp, #24]
	ldp	w5, w1, [x2, #20]	// root, term
	mov	w17, #0
	ldr	x10, [G, #g_fst]
	cmp	w5, #2
	ldp	w0, w2, [x4, #PL_CL]
	csel	w0, w2, w0, eq
	bl	match
	ldp	x4, x11, [sp]
	ldp	x12, x17, [sp, #16]
	add	sp, sp, #48
	tst	w14, #~2
	b.eq	3f
	ldr	x14, [G, #g_trie]
	ldp	x15, x16, [G, #g_edges]
	b	back
3:	mov	sp, x17
	mov	x0, x4
	ldp	w1, w2, [sp, #8]
	ldr	w3, [sp, #16]
	ldr	x30, [sp], #80
	b	usematched
