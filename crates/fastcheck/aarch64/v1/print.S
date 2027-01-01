// Output and errors. Nothing here needs to be fast.

// Write w0 = character
FUNC putc
	ldp	x1, x2, [G, #g_out]	// next byte and end
	cmp	x1, x2
	b.hs	err_output
	strb	w0, [x1], #1
	str	x1, [G, #g_out]
	ret

// Write x0 = string that ends with 0
FUNC puts
	stp	x30, x0, [sp, #-16]!
1:	ldr	x1, [sp, #8]
	ldrb	w0, [x1], #1
	str	x1, [sp, #8]
	cbz	w0, 2f
	bl	putc
	b	1b
2:	ldr	x30, [sp], #16
	ret

// Write x0 as a decimal number
FUNC putn
	str	x30, [sp, #-48]!
	add	x1, sp, #47
	strb	wzr, [x1]
	mov	x3, #10
1:	udiv	x2, x0, x3
	msub	x4, x2, x3, x0
	add	w4, w4, #'0'
	strb	w4, [x1, #-1]!
	mov	x0, x2
	cbnz	x0, 1b
	mov	x0, x1
	bl	puts
	ldr	x30, [sp], #48
	ret

// Write w0 = name
FUNC putname
	stp	x30, x20, [sp, #-32]!
	str	x21, [sp, #16]
	ldr	x1, [G, #g_names]
	add	x1, x1, x0, lsl #5
	ldr	x20, [x1]
	ldr	w21, [x1, #A_LEN]
1:	cbz	w21, 2f
	sub	w21, w21, #1
	ldrb	w0, [x20], #1
	bl	putc
	b	1b
2:	ldr	x21, [sp, #16]
	ldp	x30, x20, [sp], #32
	ret

	.macro	PUTS text
	adr	x0, 881f
	bl	puts
	b	882f
881:	.asciz	"\text"
	.balign	4
882:
	.endm

// The result of a valid file
report:
	ldr	w0, [G, #g_print]
	cbz	w0, 1f
	bl	dump
1:	mov	w10, #0
	str	w10, [sp, #-16]!
2:	ldr	w10, [sp]
	ldr	w1, [G, #g_nnamed]
	cmp	w10, w1
	b.hs	3f
	add	w1, w10, #1
	str	w1, [sp]
	PUTS	"theorem "
	ldr	w10, [sp]
	ldr	x1, [G, #g_thnames]
	add	x1, x1, x10, lsl #4
	ldr	w0, [x1, #(12 - 16)]
	bl	putname
	mov	w0, #10
	bl	putc
	b	2b
3:	PUTS	"valid: "
	ldr	w0, [G, #g_nnamed]
	adr	x1, s_thm
	bl	count
	ldr	x0, [G, #g_ninf]
	adr	x1, s_inf
	bl	count
	ldr	w0, [G, #g_naxioms]
	adr	x1, s_ax
	bl	count
	ldr	w0, [G, #g_ndefs]
	adr	x1, s_def
	bl	count
	ldr	w0, [G, #g_ntds]
	adr	x1, s_type
	bl	count
	mov	x0, #0
	b	exit

// Write x0 = number and x1 = noun: plural, 0, and what follows it, 0
count:	stp	x30, x1, [sp, #-32]!
	str	x0, [sp, #16]
	bl	putn
	ldr	x0, [sp, #8]
	bl	puts
	ldr	x0, [sp, #16]
	cmp	x0, #1
	b.eq	1f
	mov	w0, #'s'
	bl	putc
1:	ldr	x1, [sp, #8]
2:	ldrb	w0, [x1], #1
	cbnz	w0, 2b
	mov	x0, x1
	bl	puts
	ldp	x30, x1, [sp], #32
	ret
s_thm:	.asciz	" theorem"
	.asciz	", "
s_inf:	.asciz	" inference"
	.asciz	", "
s_ax:	.asciz	" axiom"
	.asciz	", "
s_def:	.asciz	" definition"
	.asciz	", "
s_type:	.asciz	" type"
	.asciz	"\n"
	.balign	4

// ------------------------------------------------------- terms, --print
//
// Types and terms get numbers in the order in which they are first
// complete.
//   yN a NAME            type variable
//   yN b yI .. NAME      type operator applied to types
//   tN c yI NAME         constant
//   tN d yI NAME         variable
//   tN @ tI tJ           application
//   tN \ tI tJ           abstraction
//   axiom tN
//   def |- tN NAME
//   type |- tN |- tM TYPE]ABS]REP
//   thm tH .. |- tN NAME

// w0 = number, w1 = letter: write " " letter number
putref:
	stp	x30, x0, [sp, #-32]!
	str	w1, [sp, #16]
	mov	w0, #' '
	bl	putc
	ldr	w0, [sp, #16]
	bl	putc
	ldr	w0, [sp, #8]
	bl	putn
	ldr	x30, [sp], #32
	ret
// w0 = number, w1 = letter, w2 = letter: write "y" number " " letter
putdef:	stp	x30, x0, [sp, #-32]!
	str	w2, [sp, #16]
	mov	w0, w1
	bl	putc
	ldr	w0, [sp, #8]
	bl	putn
	mov	w0, #' '
	bl	putc
	ldr	w0, [sp, #16]
	bl	putc
	ldr	x30, [sp], #32
	ret
putsp:	mov	w0, #' '
	b	putc
putnl:	mov	w0, #10
	b	putc

// w0 = type: w0 = its number; writes it the first time
FUNC dumptype
	ldr	x1, [G, #g_yout]
	ldr	w2, [x1, x0, lsl #2]
	cbz	w2, 1f
	sub	w0, w2, #1
	ret
1:	DEPTH
	stp	x30, x0, [sp, #-48]!
	add	x1, TY, x0, lsl #5
	ldp	w2, w3, [x1]
	bic	w3, w3, #(3 << YF_FUN)
	add	x4, x1, #Y_A0
	cmp	w3, #2
	b.ls	2f
	ldr	w4, [x4]
	ldr	x5, [G, #g_args]
	add	x4, x5, x4, lsl #2
2:	stp	x3, x4, [sp, #16]
	stp	xzr, xzr, [sp, #32]
3:	ldp	x3, x4, [sp, #16]
	ldr	w5, [sp, #32]
	cmp	w5, w3
	b.hs	4f
	add	w6, w5, #1
	str	w6, [sp, #32]
	ldr	w0, [x4, x5, lsl #2]
	bl	dumptype
	b	3b
4:	ldr	w0, [G, #g_nyout]
	add	w1, w0, #1
	str	w1, [G, #g_nyout]
	ldr	x2, [sp, #8]
	ldr	x3, [G, #g_yout]
	str	w1, [x3, x2, lsl #2]
	add	x2, TY, x2, lsl #5
	ldr	w2, [x2]
	tst	w2, #1
	mov	w2, #'b'
	mov	w3, #'a'
	csel	w2, w3, w2, ne
	mov	w1, #'y'
	bl	putdef
	str	wzr, [sp, #32]
5:	ldp	x3, x4, [sp, #16]
	ldr	w5, [sp, #32]
	cmp	w5, w3
	b.hs	6f
	add	w6, w5, #1
	str	w6, [sp, #32]
	ldr	w0, [x4, x5, lsl #2]
	bl	dumptype
	mov	w1, #'y'
	bl	putref
	b	5b
6:	bl	putsp
	ldr	x2, [sp, #8]
	add	x2, TY, x2, lsl #5
	ldr	w0, [x2]
	lsr	w0, w0, #1
	bl	putname
	bl	putnl
	ldp	x30, x0, [sp], #48
	b	dumptype

// w0 = term: w0 = its number; writes it the first time
FUNC dumpterm
	ldr	x1, [G, #g_tout]
	ldr	w2, [x1, x0, lsl #2]
	cbz	w2, 1f
	sub	w0, w2, #1
	ret
1:	DEPTH
	stp	x30, x0, [sp, #-48]!
	NODE	x1, x0
	ldp	w2, w3, [x1]
	stp	w2, w3, [sp, #16]
	ldrb	w4, [x1, #N_KF]
	and	w4, w4, #7
	str	w4, [sp, #32]
	cmp	w4, #VAR
	b.hs	2f
	mov	w0, w2
	bl	dumpterm
	b	4f
2:	mov	w0, w3
	bl	dumptype
4:	str	w0, [sp, #24]
	ldr	w4, [sp, #32]
	cmp	w4, #VAR
	b.hs	5f
	ldr	w0, [sp, #20]
	bl	dumpterm
	str	w0, [sp, #28]
5:	ldr	w0, [G, #g_ntout]
	add	w1, w0, #1
	str	w1, [G, #g_ntout]
	ldr	x2, [sp, #8]
	ldr	x3, [G, #g_tout]
	str	w1, [x3, x2, lsl #2]
	ldr	w4, [sp, #32]
	adr	x2, s_kinds
	ldrb	w2, [x2, x4]
	mov	w1, #'t'
	bl	putdef
	ldr	w4, [sp, #32]
	mov	w1, #'t'
	mov	w2, #'y'
	cmp	w4, #ABS
	csel	w1, w1, w2, ls
	ldr	w0, [sp, #24]
	bl	putref
	ldr	w4, [sp, #32]
	cmp	w4, #VAR
	b.hs	6f
	ldr	w0, [sp, #28]
	mov	w1, #'t'
	bl	putref
	b	8f
6:	bl	putsp
	ldr	w4, [sp, #32]
	ldr	w0, [sp, #16]
	bl	putname
8:	bl	putnl
	ldp	x30, x0, [sp], #48
	b	dumpterm
s_kinds: .ascii	"@\\-d-c"
	.balign	4

// w0, w1 = conclusion, w2 = hypotheses: write the terms that are missing.
// Then, with w3 = 1, write the theorem itself.
dumpthm:
	stp	x30, xzr, [sp, #-48]!
	stp	w0, w1, [sp, #16]
	stp	w2, w3, [sp, #24]
	add	x2, HS, x2, lsl #4
	ldp	w4, w5, [x2]
	and	w5, w5, #0xffffff
	ldr	x6, [G, #g_hel]
	add	x4, x6, x4, lsl #2
	stp	x4, x5, [sp, #32]
1:	ldp	x4, x5, [sp, #32]
	cbz	x5, 2f
	ldr	w0, [x4], #4
	sub	x5, x5, #1
	stp	x4, x5, [sp, #32]
	bl	dumpterm
	ldr	w3, [sp, #28]
	cbz	w3, 1b
	mov	w1, #'t'
	bl	putref
	b	1b
2:	ldp	w0, w1, [sp, #16]
	bl	termof
	bl	dumpterm
	ldr	w3, [sp, #28]
	cbz	w3, 3f
	str	w0, [sp, #8]
	PUTS	" |-"
	ldr	w0, [sp, #8]
	mov	w1, #'t'
	bl	putref
3:	ldr	x30, [sp], #48
	ret

FUNC dump
	str	x30, [sp, #-32]!
	str	wzr, [sp, #8]
1:	ldr	w10, [sp, #8]
	ldr	w1, [G, #g_naxioms]
	cmp	w10, w1
	b.hs	2f
	add	w1, w10, #1
	str	w1, [sp, #8]
	ldr	x1, [G, #g_axioms]
	ldr	w0, [x1, x10, lsl #2]
	bl	dumpterm
	str	w0, [sp, #12]
	PUTS	"axiom"
	ldr	w0, [sp, #12]
	mov	w1, #'t'
	bl	putref
	bl	putnl
	b	1b
2:	str	wzr, [sp, #8]
3:	ldr	w10, [sp, #8]
	ldr	w1, [G, #g_ndefs]
	cmp	w10, w1
	b.hs	4f
	add	w1, w10, #1
	str	w1, [sp, #8]
	ldr	x1, [G, #g_defs]
	add	x1, x1, x10, lsl #4
	str	x1, [sp, #16]
	ldp	w0, w1, [x1]
	mov	w2, #0
	mov	w3, #0
	bl	dumpthm
	PUTS	"def"
	ldr	x1, [sp, #16]
	ldp	w0, w1, [x1]
	mov	w2, #0
	mov	w3, #1
	bl	dumpthm
	bl	putsp
	ldr	x1, [sp, #16]
	ldr	w0, [x1, #12]
	bl	putname
	bl	putnl
	b	3b
4:	str	wzr, [sp, #8]
5:	ldr	w10, [sp, #8]
	ldr	w1, [G, #g_ntds]
	cmp	w10, w1
	b.hs	6f
	add	w1, w10, #1
	str	w1, [sp, #8]
	ldr	x1, [G, #g_tds]
	add	x1, x1, x10, lsl #5
	str	x1, [sp, #16]
	ldp	w0, w1, [x1, #16]
	mov	w2, #0
	mov	w3, #0
	bl	dumpthm
	ldr	x1, [sp, #16]
	ldp	w0, w1, [x1, #24]
	mov	w2, #0
	mov	w3, #0
	bl	dumpthm
	PUTS	"type"
	ldr	x1, [sp, #16]
	ldp	w0, w1, [x1, #16]
	mov	w2, #0
	mov	w3, #1
	bl	dumpthm
	ldr	x1, [sp, #16]
	ldp	w0, w1, [x1, #24]
	mov	w2, #0
	mov	w3, #1
	bl	dumpthm
	bl	putsp
	ldr	x1, [sp, #16]
	ldr	w0, [x1]
	bl	putname
	mov	w0, #']'
	bl	putc
	ldr	x1, [sp, #16]
	ldr	w0, [x1, #4]
	bl	putname
	mov	w0, #']'
	bl	putc
	ldr	x1, [sp, #16]
	ldr	w0, [x1, #8]
	bl	putname
	bl	putnl
	b	5b
6:	str	wzr, [sp, #8]
7:	ldr	w10, [sp, #8]
	ldr	w1, [G, #g_nnamed]
	cmp	w10, w1
	b.hs	8f
	add	w1, w10, #1
	str	w1, [sp, #8]
	ldr	x1, [G, #g_thnames]
	add	x1, x1, x10, lsl #4
	str	x1, [sp, #16]
	ldr	w2, [x1, #8]
	ldp	w0, w1, [x1]
	mov	w3, #0
	bl	dumpthm
	PUTS	"thm"
	ldr	x1, [sp, #16]
	ldr	w2, [x1, #8]
	ldp	w0, w1, [x1]
	mov	w3, #1
	bl	dumpthm
	bl	putsp
	ldr	x1, [sp, #16]
	ldr	w0, [x1, #12]
	bl	putname
	bl	putnl
	b	7b
8:	ldr	x30, [sp], #32
	ret

// ---------------------------------------------------------------- errors

// Refuse the file: x0 = reason. The message replaces the output so far. It has
// less than MINOUT bytes, so that it always fits. The stack is not used.
fail:	mov	x5, x0
	ldr	x4, [G, #g_outbuf]
	mov	x6, x4
	adr	x1, s_refused
	bl	1f
	ldr	x1, [G, #g_file]	// count the lines before this one
	ldr	x2, [G, #g_lstart]
	mov	x0, #1
5:	cmp	x1, x2
	b.hs	6f
	ldrb	w3, [x1], #1
	cmp	w3, #10
	cinc	x0, x0, eq
	b	5b
6:	mov	x3, #10
	mov	x7, #1
2:	udiv	x2, x0, x7		// the largest power of 10 up to the number
	cmp	x2, #10
	b.lo	3f
	mul	x7, x7, x3
	b	2b
3:	udiv	x2, x0, x7
	msub	x0, x2, x7, x0
	add	w2, w2, #'0'
	strb	w2, [x4], #1
	udiv	x7, x7, x3
	cbnz	x7, 3b
	adr	x1, s_colon
	bl	1f
	mov	x1, x5
	bl	1f
	mov	w2, #10
	strb	w2, [x4], #1
	mov	x0, #1
	sub	x1, x4, x6
	b	leave
1:	ldrb	w2, [x1], #1
	cbz	w2, 4f
	strb	w2, [x4], #1
	b	1b
4:	ret
s_refused: .asciz "refused: line "
s_colon: .asciz ": "
	.balign	4

	DEFERR	err_deep, "limit reached: nested too deeply"
	DEFERR	err_stamps, "limit reached: too many steps"
	DEFERR	err_table, "limit reached: a table is full"
	DEFERR	err_terms, "limit reached: too many terms"
	DEFERR	err_types, "limit reached: too many types"
	DEFERR	err_names, "limit reached: too many names"
	DEFERR	err_hyps, "limit reached: too many hypotheses"
	DEFERR	err_theorems, "limit reached: too many theorems"
	DEFERR	err_pairs, "limit reached: too many pairs"
	DEFERR	err_output, "limit reached: too much output"
	DEFERR	err_header, "the first line is not that of a HOLTrace 1 file"
	DEFERR	err_lastline, "the last line does not end"
	DEFERR	err_noname, "no theorem has a name"
	DEFERR	err_kind, "unknown kind of line"
	DEFERR	err_number, "number expected"
	DEFERR	err_big, "number too large"
	DEFERR	err_char, "character that is not printable"
	DEFERR	err_name, "name expected"
	DEFERR	err_reference, "reference to nothing"
	DEFERR	err_left, "text after the end"
	DEFERR	err_arity, "wrong number of type arguments"
	DEFERR	err_const, "constant does not exist or has another type"
	DEFERR	err_axiom, "axiom is no proposition"
	DEFERR	err_def, "not a definition"
	DEFERR	err_defname, "name is in use"
	DEFERR	err_deftype, "type variable is not in the type of the constant"
	DEFERR	err_tydef, "not a type definition"
	DEFERR	err_thmname, "theorem name is in use"
	DEFERR	err_noinf, "claim without an inference"
	DEFERR	err_claim, "claim differs from the result"
	DEFERR	err_app, "types do not fit"
	DEFERR	err_abs, "abstraction over a term that is no variable"
	DEFERR	err_noeq, "premise is no equation"
	DEFERR	err_assume, "ASSUME of a term that is no proposition"
	DEFERR	err_beta, "no beta redex"
	DEFERR	err_absfree, "ABS: variable is free in a hypothesis"
	DEFERR	err_trans, "TRANS: middle terms differ"
	DEFERR	err_eqmp, "EQ_MP: statements differ"
	DEFERR	err_inst, "INST: not a variable and a term of its type"
	DEFERR	err_insttype, "INST_TYPE: not a type variable"
