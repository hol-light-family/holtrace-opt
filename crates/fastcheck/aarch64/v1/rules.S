// The rules of inference and claims.
//
// A theorem is in w0 (left side), w1 (right side) and w2 (hypotheses). If its
// conclusion is no equation, w0 is the conclusion and w1 is 0.

// (w0, w1, w2) = theorem of an inference: write it behind the others. In a
// file with claims it gets a number only from a claim.
	.balign	64
addthm:	ldr	x5, [G, #g_ninf]
	ldp	x3, x4, [G, #g_thstep]	// and the limit
	add	x5, x5, #1
	stp	w0, w1, [HE]
	str	w2, [HE, #TH_H]
	str	x5, [G, #g_ninf]
	add	HE, HE, x3
	cmp	HE, x4
	b.lo	line
	b	err_theorems

// t: the hypotheses and the conclusion of the last inference
L116:	ldr	x3, [G, #g_thstep]
	cbnz	x3, err_kind
	ldr	x3, [G, #g_ninf]
	cbz	x3, err_noinf
	ldr	w10, [HE, #TH_H]
	add	x2, HS, x10, lsl #4
	ldp	w11, w12, [x2]		// all 0 for the empty set
	and	w12, w12, #0xffffff
	ldr	x3, [G, #g_hel]
	add	x11, x3, x11, lsl #2
	add	x12, x11, x12, lsl #2	// end of the hypotheses
1:	TERM	x0
	ldrb	w1, [P]
	ldr	w0, [x0]
	cmp	w1, #10
	b.eq	2f
	cmp	x11, x12
	b.hs	err_claim
	ldr	w1, [x11], #4
	cmp	w0, w1
	b.eq	1b
	b	err_claim
2:	add	P, P, #1
	cmp	x11, x12
	b.ne	err_claim
	bl	norm
	ldp	w2, w3, [HE]
	cmp	w0, w2
	ccmp	w1, w3, #0, eq
	b.ne	err_claim
	ldr	x4, [G, #g_thlim]
	add	HE, HE, #16
	cmp	HE, x4
	b.hs	err_theorems
	stp	w2, w3, [HE]		// it can be claimed again
	str	w10, [HE, #TH_H]
	b	line

L82:	TERM	x0			// R: REFL
	EOL
	ldr	w0, [x0]
	mov	w1, w0
	mov	w2, #0
	b	addthm

L85:	TERM	x0			// U: ASSUME
	EOL
	ldr	w0, [x0]
	NODE	x1, x0
	ldr	w1, [x1, #N_T]
	and	w1, w1, #0xffffff
	cmp	w1, #TYPE_BOOL
	b.ne	err_assume
	mov	w10, w0
	bl	single
	mov	w5, w0
	mov	w0, w10
	bl	norm
	mov	w2, w5
	b	addthm

L66:	TERM	x0			// B: BETA
	EOL
	ldr	w0, [x0]
	NODE	x1, x0
	ldr	w2, [x1, #N_T]
	tst	w2, #(7 << KSH)
	b.ne	err_beta
	ldp	w3, w4, [x1]		// f, x
	NODE	x3, x3
	ldrb	w5, [x3, #N_KF]
	ldp	w2, w1, [x3]		// v, s
	and	w5, w5, #7
	cmp	w5, #ABS
	ccmp	w2, w4, #0, eq
	b.ne	err_beta
	mov	w2, #0
	b	addthm

L69:	THEOREM	x10, x1			// E: MK_COMB
	THEOREM	x11, x1
	EOL
	ldp	w12, w13, [x10]		// f = g
	ldp	w14, w15, [x11]		// x = y
	ldr	w16, [x10, #TH_H]
	ldr	w17, [x11, #TH_H]
	cbz	w13, err_noeq
	cbz	w15, err_noeq
	NODE	x2, x13
	NODE	x3, x15
	ldr	w2, [x2, #N_T]
	ldr	w3, [x3, #N_T]
	and	w2, w2, #0xffffff
	and	w3, w3, #0xffffff
	add	x2, TY, x2, lsl #5
	ldp	w4, w5, [x2, #Y_META]
	tbz	w4, #YF_FUN, err_app
	cmp	w5, w3
	b.ne	err_app
	mov	w0, w12
	mov	w1, w14
	bl	mkcomb
	cmp	w12, w13
	ccmp	w14, w15, #0, eq
	mov	w12, w0			// f x
	b.eq	1f
	mov	w0, w13
	mov	w1, w15
	bl	mkcomb
1:	mov	w1, w17			// g y
	mov	w17, w0
	mov	w0, w16
	mov	w16, w12
	UNION
	mov	w2, w0
	mov	w0, w16
	mov	w1, w17
	b	addthm

L70:	TERM	x12			// F: ABS
	THEOREM	x11, x1
	EOL
	ldr	w12, [x12]
	ldp	w13, w14, [x11]
	ldr	w15, [x11, #TH_H]
	cbz	w14, err_noeq
	NODE	x3, x12
	ldr	w0, [x3, #N_T]
	ldr	x4, [x3, #N_BL]
	ubfx	w5, w0, #KSH, #3
	cmp	w5, #VAR
	b.ne	err_abs
	add	x5, HS, x15, lsl #4
	ldr	x6, [x5, #H_BL]
	tst	x4, x6
	b.eq	2f
	ldp	w10, w11, [x5]		// is it free in a hypothesis?
	and	w11, w11, #0xffffff
	ldr	x3, [G, #g_hel]
	add	x10, x3, x10, lsl #2
1:	mov	w0, w12
	ldr	w1, [x10], #4
	bl	free
	cbnz	w0, err_absfree
	subs	w11, w11, #1
	b.ne	1b
	NODE	x3, x12
	ldr	w0, [x3, #N_T]
2:	NODE	x1, x13
	ldr	w1, [x1, #N_T]
	and	w0, w0, #0xffffff
	and	w1, w1, #0xffffff
	bl	mkfun
	mov	w11, w0
	mov	w2, w0
	mov	w0, w12
	mov	w1, w13
	bl	mkabs
	mov	w10, w0
	cmp	w13, w14
	b.eq	3f
	mov	w0, w12
	mov	w1, w14
	mov	w2, w11
	bl	mkabs
3:	mov	w1, w0
	mov	w0, w10
	mov	w2, w15
	b	addthm

L86:	THEOREM	x10, x1			// V: TRANS
	THEOREM	x11, x1
	EOL
	ldp	w16, w0, [x10]		// s = m
	ldp	w1, w17, [x11]		// m' = t
	ldr	w12, [x10, #TH_H]
	ldr	w13, [x11, #TH_H]
	cbz	w0, err_noeq
	cbz	w17, err_noeq
	cmp	w0, w1
	b.eq	1f
	bl	aeq
	cbz	w0, err_trans
1:	mov	w0, w12
	mov	w1, w13
	UNION
	mov	w2, w0
	mov	w0, w16
	mov	w1, w17
	b	addthm

L80:	THEOREM	x10, x1			// P: EQ_MP
	THEOREM	x11, x1
	EOL
	ldp	w0, w16, [x10]		// p = q
	ldr	w12, [x10, #TH_H]
	ldr	w13, [x11, #TH_H]
	cbz	w16, err_noeq
	bl	norm
	ldp	w2, w3, [x11]
	cmp	w0, w2
	ccmp	w1, w3, #0, eq
	b.eq	1f
	bl	aeq2
	cbz	w0, err_eqmp
1:	mov	w0, w12
	mov	w1, w13
	UNION
	mov	w5, w0
	mov	w0, w16
	bl	norm
	mov	w2, w5
	b	addthm

L90:	THEOREM	x10, x1			// Z: DEDUCT_ANTISYM_RULE
	THEOREM	x11, x1
	EOL
	ldr	w14, [x10, #TH_H]
	ldr	w15, [x11, #TH_H]
	ldp	w0, w1, [x10]
	bl	termof
	mov	w16, w0
	ldp	w0, w1, [x11]
	bl	termof
	mov	w17, w0
	mov	w1, w0
	mov	w0, w14
	bl	remove
	mov	w14, w0
	mov	w0, w15
	mov	w1, w16
	bl	remove
	mov	w1, w0
	mov	w0, w14
	UNION
	mov	w2, w0
	mov	w0, w16
	mov	w1, w17
	b	addthm

L83:	THEOREM	x10, x1			// S: INST
	ldp	w0, w1, [x10]
	ldr	w2, [x10, #TH_H]
	NODE	x3, x0			// needed after the pairs
	NODE	x4, x1
	add	x5, HS, x2, lsl #4
	prfm	pldl1keep, [x3]
	prfm	pldl1keep, [x4]
	prfm	pldl1keep, [x5]
	stp	w0, w1, [sp, #-16]!
	str	w2, [sp, #8]
	ldp	x12, x13, [G, #g_vals]	// and the variables
	mov	x11, #0
1:	ldrb	w0, [P]
	cmp	w0, #10
	b.eq	2f
	mov	w0, #MAXPAIRS
	cmp	w11, w0
	b.hs	err_pairs
	TERM	x1			// variable
	TERM	x0			// value
	ldr	w1, [x1]
	ldr	w0, [x0]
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
	str	w0, [x12, x11, lsl #2]
	str	w1, [x13, x11, lsl #2]
	add	x11, x11, #1
	b	1b
2:	add	P, P, #1
	mov	x15, x12
	mov	x16, x13
	mov	w17, w11
	bl	setpairs
	ldr	w0, [sp]
	bl	vs
	ldr	w1, [sp, #4]
	str	w0, [sp]
	cbz	w1, 3f
	mov	w0, w1
	bl	vs
	str	w0, [sp, #4]
	b	4f
3:	bl	norm
	stp	w0, w1, [sp]
4:	ldr	w0, [sp, #8]
	add	x3, HS, x0, lsl #4
	ldr	x3, [x3, #H_BL]
	tst	x3, x12
	b.eq	5f
	adr	x10, vs
	bl	hmap
5:	mov	w2, w0
	ldp	w0, w1, [sp], #16
	b	addthm

L84:	THEOREM	x10, x1			// T: INST_TYPE
	ldp	w0, w1, [x10]
	ldr	w2, [x10, #TH_H]
	stp	w0, w1, [sp, #-16]!
	str	w2, [sp, #8]
	FRESH	w12
	FRESH	w13
1:	ldrb	w0, [P]
	cmp	w0, #10
	b.eq	2f
	TYPE	x3, x1, x2		// type variable
	TYPE	x0, x1, x2		// type
	ldr	w3, [x3]
	ldr	w0, [x0]
	add	x3, TY, x3, lsl #5
	ldr	w1, [x3, #Y_NAME]
	ldr	w2, [x3, #Y_ST]
	tbz	w1, #0, err_insttype
	cmp	w2, w12
	b.eq	1b			// the first pair counts
	stp	w12, w0, [x3, #Y_ST]
	b	1b
2:	add	P, P, #1
	mov	w14, w12
	ldr	w0, [sp]
	bl	inst
	ldr	w1, [sp, #4]
	str	w0, [sp]
	cbz	w1, 3f
	mov	w0, w1
	bl	inst
	str	w0, [sp, #4]
	b	4f
3:	bl	norm
	stp	w0, w1, [sp]
4:	ldr	w0, [sp, #8]
	adr	x10, inst
	bl	hmap
	mov	w2, w0
	ldp	w0, w1, [sp], #16
	b	addthm
