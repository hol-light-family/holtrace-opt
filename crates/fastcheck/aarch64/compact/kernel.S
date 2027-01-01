// Terms, types, substitution and sets of hypotheses.
//
// Unless stated otherwise, functions in this file change only x0 to x9
// and the flags.

// ---------------------------------------------------------------- memory

// The checker does not rely on the contents of the work area at the start:
// everything is written before it is read. For tables that are not filled in
// order, this means to clear them. Clearing also avoids a cost: if a new page
// is read first, Linux maps a shared page of zeros and has to replace it at
// the first write, which can take several hundred microseconds on a machine
// with many cores.

// Clear memory.
//   In:      x4 = address, x5 = size, a multiple of 64 and not 0
//   Changes: x4, x5, v0, flags
//   Stack:   none
FUNC zero
	movi	v0.2d, #0
1:	stp	q0, q0, [x4], #32
	stp	q0, q0, [x4], #32
	subs	x5, x5, #64
	b.ne	1b
	ret

// Make the tables with an entry per term ready for READYSTEP more terms.
//
// Let r be the value of g_ready, a multiple of READYSTEP. Before the call,
// the entries of the terms below r have been cleared or written in g_fst,
// g_ah, g_rk and g_rs (if g_dot is not 0) and g_tout (if g_print is not 0),
// and so have the first 16 r + 4096 bytes of the main hash table. Afterwards this holds for
// r + READYSTEP. A term below r has its line in the main table at most
// 16 r + 512 bytes from the start.
//
//   In:      g_ready <= 2^30, HT, G. No entry from g_ready on is in use.
//            If g_ready is 2^30, the file is refused.
//   Changes: x4 to x6, v0, flags
//   Stack:   16 bytes
#define READYSTEP 4096
	.macro	READY where, size
	ldr	x4, [G, #\where]
	add	x4, x4, x6, lsl #\size
	mov	x5, #(READYSTEP << \size)
	bl	zero
	.endm
FUNC more
	str	x30, [sp, #-16]!
	ldr	x6, [G, #g_ready]
	tbnz	x6, #30, err_terms
	add	x4, HT, x6, lsl #4
	add	x4, x4, #4096
	mov	x5, #(READYSTEP << 4)
	bl	zero
	READY	g_fst, 2
	READY	g_ah, 2
	ldr	w5, [G, #g_dot]
	cbz	w5, 1f
	READY	g_rk, 4
	READY	g_rs, 3
1:	ldr	w5, [G, #g_print]
	cbz	w5, 2f
	READY	g_tout, 2
2:	add	x6, x6, #READYSTEP
	str	x6, [G, #g_ready]
	ldr	x30, [sp], #16
	ret

// Terms are found by hashing. The place in the main table is near twice the
// larger of the two operands, so that terms made at about the same time are
// close together. The table has lines of 64 bytes: 8 hashes, then the numbers
// of the 8 terms. A line is filled from the start, and hash 0 is free. The
// hash chooses one of 8 lines. If the line is full, or the term is no COMB or
// ABS, it is in the second table, an ordinary hash table with slots { term,
// hash }.

// x4 = line for operands \a and \b with hash w3, which gets bit 31.
	.macro	PLACE a, b
	cmp	\a, \b
	csel	w4, \a, \b, hi
	and	w5, w3, #7
	orr	w3, w3, #0x80000000
	add	w4, w5, w4, lsr #2
	add	x4, HT, x4, lsl #6
	.endm

// x6 = mask of the hashes at x4 that are equal to those in v2: bits 8 i to
// 8 i + 7 for hash i.
	.macro	SAME
	ldp	q0, q1, [x4]
	cmeq	v0.4s, v0.4s, v2.4s
	cmeq	v1.4s, v1.4s, v2.4s
	uzp1	v0.8h, v0.8h, v1.8h
	xtn	v0.8b, v0.8h
	fmov	x6, d0
	.endm

// The same for free slots
	.macro	FREE
	ldp	q0, q1, [x4]
	cmeq	v0.4s, v0.4s, #0
	cmeq	v1.4s, v1.4s, #0
	uzp1	v0.8h, v0.8h, v1.8h
	xtn	v0.8b, v0.8h
	fmov	x6, d0
	.endm

// Double a growing hash table with slots { index, hash } of 8 bytes. The slot
// of an entry is the first free one from its hash on, modulo the number of
// slots. A free slot is 0.
//
//   In:      x0 = address of W_TAB, W_MASK, W_NUM and W_LIM of the table.
//            W_MASK + 1 is a power of 2, at least 2^4, and at most half of
//            the slots are in use. A table of S bytes is at offset S of its
//            part of the work area, see layout.h. Its successor of 2 S bytes
//            is behind it. If the table has 2^31 slots, the file is refused.
//   Out:     W_TAB and W_MASK of the new table with the same entries. W_LIM
//            is half the number of slots. W_NUM is unchanged.
//   Changes: v0, flags
//   Stack:   160 bytes
FUNC grow
	stp	x30, x0, [sp, #-160]!
	stp	x1, x2, [sp, #16]
	stp	x3, x4, [sp, #32]
	stp	x5, x6, [sp, #48]
	stp	x7, x8, [sp, #64]
	stp	x9, x10, [sp, #80]
	stp	x11, x12, [sp, #96]
	stp	x13, x14, [sp, #112]
	stp	x15, x16, [sp, #128]
	str	x17, [sp, #144]
	ldp	x12, x13, [x0, #W_TAB]
	tbnz	x13, #30, err_table
	add	x5, x13, #1
	add	x0, x12, x5, lsl #3	// the place for the next size
	mov	x4, x0
	lsl	x5, x5, #4
	bl	zero
	lsl	x10, x13, #1
	add	x10, x10, #1		// new mask
	mov	x1, x12
	add	x2, x12, x13, lsl #3
1:	ldr	x3, [x1], #8
	cbz	x3, 3f
	lsr	x4, x3, #32
2:	and	x4, x4, x10
	ldr	x5, [x0, x4, lsl #3]
	add	x6, x4, #1
	cbnz	x5, 4f
	str	x3, [x0, x4, lsl #3]
3:	cmp	x1, x2
	b.ls	1b
	b	5f
4:	mov	x4, x6
	b	2b
5:	ldr	x3, [sp, #8]
	stp	x0, x10, [x3, #W_TAB]
	add	x0, x10, #1
	lsr	x0, x0, #1
	str	x0, [x3, #W_LIM]
	ldp	x1, x2, [sp, #16]
	ldp	x3, x4, [sp, #32]
	ldp	x5, x6, [sp, #48]
	ldp	x7, x8, [sp, #64]
	ldp	x9, x10, [sp, #80]
	ldp	x11, x12, [sp, #96]
	ldp	x13, x14, [sp, #112]
	ldp	x15, x16, [sp, #128]
	ldr	x17, [sp, #144]
	ldp	x30, x0, [sp], #160
	ret

// Look for a term in the second table.
//
//   In:      x2 = N_A and N_B of the term, w3 = its hash, x3 < 2^32,
//            w5 = its kind. ND, G. x4 may have any value.
//   Out:     w0 = the term. Or w0 = 0 if the table lacks it. Then x4 is the
//            address of the slot for it and W_NUM is one larger, so that the
//            caller has to write term + 2^32 * hash there.
//   Changes: x0, x4, x6 to x8, v0, flags. Keeps x1, x2, x3, x5, x9 to x17.
//   Stack:   176 bytes with its calls: 16, and 160 in grow
FUNC find2
	ldp	x6, x7, [G, #(g_table2 + W_NUM)]
	cmp	x6, x7
	b.hs	4f
	ldp	x6, x7, [G, #g_table2]
	mov	w4, w3
1:	and	x4, x4, x7
	ldr	x0, [x6, x4, lsl #3]
	cbz	x0, 3f
	add	x4, x4, #1
	lsr	x8, x0, #32
	cmp	w8, w3
	b.ne	1b
	mov	w0, w0
	NODE	x8, x0
	ldr	x8, [x8]
	cmp	x8, x2
	b.ne	1b
	NODE	x8, x0
	ldrb	w8, [x8, #N_KF]
	and	w8, w8, #7
	cmp	w8, w5
	b.ne	1b
	ret
3:	add	x4, x6, x4, lsl #3
	ldr	x6, [G, #(g_table2 + W_NUM)]
	add	x6, x6, #1
	str	x6, [G, #(g_table2 + W_NUM)]
	ret
4:	str	x30, [sp, #-16]!
	add	x0, G, #g_table2
	bl	grow
	ldr	x30, [sp], #16
	b	find2

// x0 = table: double it. Keeps x10 to x17.
FUNC regrow
	stp	x30, x0, [sp, #-96]!
	stp	x10, x11, [sp, #16]
	stp	x12, x13, [sp, #32]
	stp	x14, x15, [sp, #48]
	stp	x16, x17, [sp, #64]
	ldp	x4, x5, [x0, #T_TAB]
	tbnz	x5, #26, err_table
	add	x5, x5, #1
	add	x4, x4, x5, lsl #2	// the place for the next size
	mov	x0, x4
	lsl	x5, x5, #3
	bl	zero
	ldr	x10, [sp, #8]
	ldp	x11, x12, [x10, #T_TAB]	// old table and mask
	ldp	x13, x14, [x10, #T_HASH]
	lsl	x15, x12, #1
	add	x15, x15, #1
	mov	x1, #0
1:	ldr	w2, [x11, x1, lsl #2]
	cbz	w2, 3f
	lsl	x3, x2, x14
	ldr	w4, [x13, x3]
2:	and	x4, x4, x15
	ldr	w5, [x0, x4, lsl #2]
	add	x6, x4, #1
	cbz	w5, 4f
	mov	x4, x6
	b	2b
4:	str	w2, [x0, x4, lsl #2]
3:	add	x1, x1, #1
	cmp	x1, x12
	b.ls	1b
	stp	x0, x15, [x10, #T_TAB]
	add	x1, x15, #1
	lsr	x1, x1, #1
	str	x1, [x10, #T_LIM]
	ldp	x10, x11, [sp, #16]
	ldp	x12, x13, [sp, #32]
	ldp	x14, x15, [sp, #48]
	ldp	x16, x17, [sp, #64]
	ldr	x30, [sp], #96
	ret

// ----------------------------------------------------------------- names

// x0 = address, w1 = length: number of the name. The bytes must remain.
FUNC intern
	mov	w3, #0
	mov	x4, x0
	mov	w5, w1
	cbz	w5, 2f
1:	ldrb	w6, [x4], #1
	crc32cb	w3, w3, w6
	subs	w5, w5, #1
	b.ne	1b
2:	ldp	x4, x5, [G, #g_tname]
	and	x6, x3, x5
3:	ldr	w2, [x4, x6, lsl #2]
	cbz	w2, 6f
	ldr	x7, [G, #g_names]
	add	x7, x7, x2, lsl #5
	ldp	w8, w9, [x7, #A_LEN]
	cmp	w9, w3
	ccmp	w8, w1, #0, eq
	b.ne	5f
	ldr	x7, [x7, #A_PTR]
	mov	w8, w1
4:	cbz	w8, 7f
	sub	w8, w8, #1
	ldrb	w9, [x7, w8, uxtw]
	ldrb	w5, [x0, w8, uxtw]
	cmp	w9, w5
	b.eq	4b
	ldr	x5, [G, #g_tname + T_MASK]
5:	add	x6, x6, #1
	and	x6, x6, x5
	b	3b
7:	mov	w0, w2
	ret
6:	ldr	w2, [G, #g_nnames]
	mov	w7, #MAXNAMES
	cmp	w2, w7
	b.hs	err_names
	add	w7, w2, #1
	str	w7, [G, #g_nnames]
	str	w2, [x4, x6, lsl #2]
	ldr	x5, [G, #g_names]
	add	x5, x5, x2, lsl #5
	str	x0, [x5, #A_PTR]
	stp	w1, w3, [x5, #A_LEN]
	stp	xzr, xzr, [x5, #A_AR]	// and the fields behind it
	mov	w0, w2
	ldr	x5, [G, #g_tname + T_LIM]
	cmp	x2, x5
	b.hs	8f
	ret
8:	stp	x30, x0, [sp, #-16]!
	add	x0, G, #g_tname
	bl	regrow
	ldp	x30, x0, [sp], #16
	ret

// w0, w1 = names: compare them by bytes. w0 = -1, 0 or 1.
FUNC cname
	cmp	w0, w1
	b.eq	3f
	ldr	x2, [G, #g_names]
	add	x0, x2, x0, lsl #5
	add	x1, x2, x1, lsl #5
	ldr	w2, [x0, #A_LEN]
	ldr	w3, [x1, #A_LEN]
	ldr	x0, [x0]
	ldr	x1, [x1]
	cmp	w2, w3
	csel	w4, w2, w3, lo
1:	cbz	w4, 2f
	ldrb	w5, [x0], #1
	ldrb	w6, [x1], #1
	sub	w4, w4, #1
	cmp	w5, w6
	b.eq	1b
	b	4f
2:	cmp	w2, w3
4:	mov	w0, #1
	cneg	w0, w0, lo
	csel	w0, wzr, w0, eq
	ret
3:	mov	w0, #0
	ret

// ----------------------------------------------------------------- types

// w0 = 2 * name + is type variable, w1 = number of arguments, x2 = address
// of the arguments (u32): the type.
FUNC mktype
	crc32cw	w3, wzr, w0
	mov	x4, #0
1:	cmp	x4, x1
	b.hs	2f
	ldr	w5, [x2, x4, lsl #2]
	crc32cw	w3, w3, w5
	add	x4, x4, #1
	b	1b
2:	ldp	x4, x5, [G, #g_ttype]
	and	x6, x3, x5
3:	ldr	w7, [x4, x6, lsl #2]
	cbz	w7, 7f
	add	x8, TY, x7, lsl #5
	ldr	w9, [x8, #Y_H]
	cmp	w9, w3
	b.ne	6f
	ldp	w9, w5, [x8, #Y_NAME]
	bic	w5, w5, #(3 << YF_FUN)
	cmp	w9, w0
	ccmp	w5, w1, #0, eq
	b.ne	5f
	cbz	w1, 8f
	cmp	w1, #2
	b.hi	10f
	ldr	w9, [x8, #Y_A0]
	ldr	w5, [x2]
	cmp	w9, w5
	b.ne	5f
	cmp	w1, #1
	b.eq	8f
	ldr	w9, [x8, #Y_A1]
	ldr	w5, [x2, #4]
	cmp	w9, w5
	b.eq	8f
5:	ldr	x5, [G, #g_ttype + T_MASK]
6:	add	x6, x6, #1
	and	x6, x6, x5
	b	3b
8:	mov	w0, w7
	ret
10:	ldr	w9, [x8, #Y_A0]
	ldr	x5, [G, #g_args]
	add	x9, x5, x9, lsl #2
	mov	w5, w1
11:	sub	w5, w5, #1
	ldr	w8, [x9, w5, uxtw #2]
	str	x6, [sp, #-16]!
	ldr	w6, [x2, w5, uxtw #2]
	cmp	w6, w8
	ldr	x6, [sp], #16
	b.ne	5b
	cbnz	w5, 11b
	b	8b
	// new type
7:	ldr	w7, [G, #g_ntypes]
	mov	w8, #MAXTYPES
	cmp	w7, w8
	b.hs	err_types
	add	w8, w7, #1
	str	w8, [G, #g_ntypes]
	str	w7, [x4, x6, lsl #2]
	add	x8, TY, x7, lsl #5
	str	xzr, [x8, #Y_EQ]	// and Y_ST
	stp	wzr, w3, [x8, #Y_M]	// and Y_H
	ldr	x9, [G, #(g_out + 16)]
	str	wzr, [x9, x7, lsl #2]	// no number in the output
	// flags
	and	w9, w0, #1
	mov	x4, #0
12:	cmp	x4, x1
	b.hs	13f
	ldr	w5, [x2, x4, lsl #2]
	add	x5, TY, x5, lsl #5
	ldr	w5, [x5, #Y_META]
	orr	w9, w9, w5, lsr #31
	add	x4, x4, #1
	b	12b
13:	orr	w9, w1, w9, lsl #31
	cmp	w0, #(2 * NAME_FUN)
	ccmp	w1, #2, #0, eq
	b.ne	14f
	orr	w9, w9, #(1 << YF_FUN)
14:	stp	w0, w9, [x8, #Y_NAME]
	mov	w0, w7
	cmp	w1, #2
	b.hi	16f
	cbz	w1, 15f
	ldr	w5, [x2]
	str	w5, [x8, #Y_A0]
	cmp	w1, #1
	b.eq	15f
	ldr	w5, [x2, #4]
	str	w5, [x8, #Y_A1]
	b	15f
16:	ldr	x9, [G, #g_nargs]
	str	w9, [x8, #Y_A0]
	add	x5, x9, x1
	mov	x3, #MAXARGS
	cmp	x5, x3
	b.hs	err_types
	str	x5, [G, #g_nargs]
	ldr	x5, [G, #g_args]
	add	x5, x5, x9, lsl #2
17:	ldr	w3, [x2], #4
	str	w3, [x5], #4
	subs	w1, w1, #1
	b.ne	17b
15:	ldr	x5, [G, #g_ttype + T_LIM]
	cmp	x7, x5
	b.hs	18f
	ret
18:	stp	x30, x0, [sp, #-16]!
	add	x0, G, #g_ttype
	bl	regrow
	ldp	x30, x0, [sp], #16
	ret

// w0, w1: the type w0 -> w1
FUNC mkfun
	mov	w3, #(2 * NAME_FUN)
	crc32cw	w2, wzr, w3
	crc32cw	w2, w2, w0
	crc32cw	w2, w2, w1
	orr	x4, x0, x1, lsl #32
	ldp	x5, x6, [G, #g_ttype]
1:	and	x2, x2, x6
	ldr	w7, [x5, x2, lsl #2]
	cbz	w7, 2f
	add	x8, TY, x7, lsl #5
	ldr	x9, [x8, #Y_A0]
	ldr	w8, [x8, #Y_NAME]
	add	x2, x2, #1
	cmp	x9, x4
	ccmp	w8, w3, #0, eq
	b.ne	1b
	// the arity of fun is always 2
	mov	w0, w7
	ret
2:	stp	x30, x4, [sp, #-16]!
	mov	w0, w3
	mov	w1, #2
	add	x2, sp, #8
	bl	mktype
	ldr	x30, [sp], #16
	ret

// w0 = type: replace the type variables that have stamp w14 by Y_M.
// Keeps x10 to x17.
FUNC tysub
	add	x1, TY, x0, lsl #5
	ldr	w2, [x1, #Y_META]
	tbz	w2, #YF_TV, 9f
	ldp	w3, w4, [x1, #Y_ST]
	cmp	w3, w14
	b.eq	8f
	ldp	w3, w2, [x1, #Y_NAME]
	tbnz	w3, #0, 9f
	bic	w2, w2, #(3 << YF_FUN)
	cmp	w2, #2
	b.hi	5f
	DEPTH
	str	x30, [sp, #-32]!
	str	w0, [sp, #8]
	ldp	w0, w4, [x1, #Y_A0]
	str	w4, [sp, #20]
	str	w2, [sp, #12]
	bl	tysub
	str	w0, [sp, #16]
	ldr	w2, [sp, #12]
	cmp	w2, #1
	b.eq	1f
	ldr	w0, [sp, #20]
	bl	tysub
	str	w0, [sp, #20]
1:	ldp	w0, w1, [sp, #8]
	add	x0, TY, x0, lsl #5
	ldr	w2, [x0, #Y_META]
	tbnz	w2, #YF_FUN, 2f
	ldr	w0, [x0, #Y_NAME]
	add	x2, sp, #16
	bl	mktype
	b	3f
2:	ldp	w0, w1, [sp, #16]
	bl	mkfun
3:	ldr	w1, [sp, #8]
	add	x1, TY, x1, lsl #5
	stp	w14, w0, [x1, #Y_ST]
	ldr	x30, [sp], #32
	ret
8:	mov	w0, w4
9:	ret
5:	// more than two arguments: collect them on the stack
	add	x3, x2, #3
	and	x3, x3, #~3
	lsl	x3, x3, #2
	add	x3, x3, #48
	sub	x4, sp, x3
	cmp	x4, SL
	b.lt	err_deep
	mov	sp, x4
	stp	x30, x3, [sp]
	stp	w0, w2, [sp, #16]
	ldr	w4, [x1, #Y_A0]
	ldr	x5, [G, #g_args]
	add	x4, x5, x4, lsl #2
	stp	x4, xzr, [sp, #24]
6:	ldr	x4, [sp, #24]
	ldr	x5, [sp, #32]
	ldr	w0, [x4, x5, lsl #2]
	bl	tysub
	ldr	x5, [sp, #32]
	add	x4, sp, #48
	str	w0, [x4, x5, lsl #2]
	add	x5, x5, #1
	str	x5, [sp, #32]
	ldr	w2, [sp, #20]
	cmp	x5, x2
	b.lo	6b
	ldp	w0, w1, [sp, #16]
	add	x0, TY, x0, lsl #5
	ldr	w0, [x0, #Y_NAME]
	add	x2, sp, #48
	bl	mktype
	ldr	w1, [sp, #16]
	add	x1, TY, x1, lsl #5
	stp	w14, w0, [x1, #Y_ST]
	ldp	x30, x3, [sp]
	add	sp, sp, x3
	ret

// w0, w1 = types: compare in the order of hypotheses. w0 = -1, 0 or 1.
FUNC ctype
	cmp	w0, w1
	b.eq	8f
	add	x2, TY, x0, lsl #5
	add	x3, TY, x1, lsl #5
	ldr	w4, [x2, #Y_NAME]
	ldr	w5, [x3, #Y_NAME]
	and	w6, w4, #1
	and	w7, w5, #1
	cmp	w6, w7
	b.ne	7f
	DEPTH
	stp	x30, x2, [sp, #-48]!
	str	x3, [sp, #16]
	lsr	w0, w4, #1
	lsr	w1, w5, #1
	bl	cname
	cbnz	w0, 9f
	// same operator, so the same number of arguments
	ldp	x2, x3, [sp, #8]
	ldr	w4, [x2, #Y_META]
	bic	w4, w4, #(3 << YF_FUN)
	add	x5, x2, #Y_A0
	add	x6, x3, #Y_A0
	cmp	w4, #2
	b.ls	1f
	ldr	x7, [G, #g_args]
	ldr	w5, [x5]
	ldr	w6, [x6]
	add	x5, x7, x5, lsl #2
	add	x6, x7, x6, lsl #2
1:	cbz	w4, 9f			// w0 = 0
	stp	x5, x6, [sp, #8]
	str	w4, [sp, #24]
2:	ldp	x5, x6, [sp, #8]
	ldr	w0, [x5], #4
	ldr	w1, [x6], #4
	stp	x5, x6, [sp, #8]
	bl	ctype
	cbnz	w0, 9f
	ldr	w4, [sp, #24]
	subs	w4, w4, #1
	str	w4, [sp, #24]
	b.ne	2b
9:	ldr	x30, [sp], #48
	ret
7:	// a type variable comes first
	mov	w0, #1
	cneg	w0, w0, hi
	ret
8:	mov	w0, #0
	ret

// ----------------------------------------------------------------- terms

// The application f x: finds the term or makes it.
//
//   In:      w0 = f and w1 = x, terms below NN, with x0, x1 < 2^32. The type
//            of f is A -> B, where A is the type of x. ND, HT, NN, TY, G.
//            NN <= g_ready, and the main table is ready up to g_ready, see
//            more.
//   Out:     w0 = the term. If it is new, it is the old NN, and NN is one
//            larger. If there are 2^30 terms, the file is refused.
//   Changes: x0 to x9, NN, v0 to v2, flags. Keeps x10 to x17.
//   Stack:   192 bytes with its calls: 16, and 176 in find2
FUNC mkcomb
	orr	x2, x0, x1, lsl #32
	crc32cx	w3, wzr, x2
	PLACE	w0, w1
	dup	v2.4s, w3
	SAME
	cbz	x6, 3f
1:	rbit	x7, x6
	clz	x7, x7
	add	x5, x4, x7, lsr #1
	ldr	w5, [x5, #32]
	NODE	x8, x5
	ldr	x9, [x8]
	ldr	w8, [x8, #N_T]
	cmp	x9, x2
	b.ne	2f
	tst	w8, #(7 << KSH)
	b.ne	2f
	mov	w0, w5
	ret
2:	mov	x5, #0xff		// other operands: the next with this hash
	lsl	x5, x5, x7
	bics	x6, x6, x5
	b.ne	1b
3:	FREE
	cbz	x6, 5f
	rbit	x6, x6
	clz	x6, x6
	add	x4, x4, x6, lsr #1
	str	w3, [x4]
	str	NNw, [x4, #32]
	b	4f
5:	stp	x30, x0, [sp, #-16]!	// the line is full
	mov	w5, #COMB
	bl	find2
	mov	w6, w0
	ldp	x30, x0, [sp], #16
	cbnz	w6, 6f
	orr	x6, NN, x3, lsl #32
	str	x6, [x4]
	b	4f
6:	mov	w0, w6
	ret
4:	ldr	x9, [G, #g_ready]
	cmp	NN, x9
	b.hs	8f
7:	NODE	x5, x0
	NODE	x6, x1
	ldr	w7, [x5, #N_T]
	ldr	w8, [x6, #N_T]
	and	x9, x7, #0xffffff
	add	x9, TY, x9, lsl #5
	ldr	w9, [x9, #Y_A1]
	orr	w7, w7, w8
	and	w7, w7, #((F_ABS | F_TV) << KSH)
	orr	w9, w9, w7
	ldr	x7, [x5, #N_BL]
	ldr	x8, [x6, #N_BL]
	orr	x7, x7, x8
	NODE	x4, NN
	str	x2, [x4]
	stp	w9, wzr, [x4, #N_T]
	stp	x7, xzr, [x4, #N_BL]
	mov	w0, NNw
	add	NN, NN, #1
	ret
8:	str	x30, [sp, #-16]!
	bl	more
	ldr	x30, [sp], #16
	b	7b

// w0, w1 = operands, w5 = kind, of a term that is a COMB or ABS:
// w0 = the term, or w0 = 0, x2 = the operands, w3 = the hash and x4 = place
// for the term: the address of a line of the main table if bit 0 is clear,
// else that of a slot in the second table + 1. Changes x4 to x9.
FUNC find
	orr	x2, x0, x1, lsl #32
	crc32cx	w3, w5, x2
	mov	w8, w5
	PLACE	w0, w1
	dup	v2.4s, w3
	SAME
	cbz	x6, 3f
1:	rbit	x7, x6
	clz	x7, x7
	add	x5, x4, x7, lsr #1
	ldr	w0, [x5, #32]
	NODE	x5, x0
	ldr	x9, [x5]
	ldrb	w5, [x5, #N_KF]
	and	w5, w5, #7
	cmp	x9, x2
	ccmp	w5, w8, #0, eq
	b.eq	4f
	mov	x5, #0xff
	lsl	x5, x5, x7
	bics	x6, x6, x5
	b.ne	1b
3:	mov	w0, #0
	FREE
	cbnz	x6, 4f
	mov	w5, w8
	str	x30, [sp, #-16]!
	bl	find2
	add	x4, x4, #1
	ldr	x30, [sp], #16
4:	ret

// w0 = N_A, w1 = N_B, w2 = N_T, x3 = N_BL: a term of any kind.
FUNC mkgen
	stp	x30, x3, [sp, #-32]!
	str	w2, [sp, #16]
	ubfx	w5, w2, #KSH, #3
	cmp	w5, #VAR
	b.hs	1f
	bl	find
	b	2f
1:	orr	x2, x0, x1, lsl #32
	crc32cx	w3, w5, x2
	orr	w3, w3, #0x80000000
	bl	find2
	add	x4, x4, #1
2:	cbz	w0, 3f
	ldr	x30, [sp], #32
	ret
3:	ldr	x9, [G, #g_ready]
	cmp	NN, x9
	b.hs	6f
7:
	orr	x6, NN, x3, lsl #32
	tbz	x4, #0, 4f
	str	x6, [x4, #-1]
	b	5f
4:	FREE				// a slot is free
	rbit	x6, x6
	clz	x6, x6
	add	x4, x4, x6, lsr #1
	str	w3, [x4]
	str	NNw, [x4, #32]
5:
	ldr	w6, [sp, #16]
	ldp	x30, x3, [sp], #32
	NODE	x4, NN
	str	x2, [x4]
	stp	w6, wzr, [x4, #N_T]
	stp	x3, xzr, [x4, #N_BL]
	mov	w0, NNw
	add	NN, NN, #1
	ret
6:	str	x4, [sp, #24]
	bl	more
	ldr	x4, [sp, #24]
	b	7b

// w0 = name, w1 = type: a variable
FUNC mkvar
	add	x2, TY, x1, lsl #5
	ldr	w2, [x2, #Y_META]
	lsr	w2, w2, #31
	lsl	w2, w2, #(KSH + 4)	// F_TV
	orr	w2, w2, w1
	orr	w2, w2, #(VAR << KSH)
	ldr	x4, [G, #g_names]	// variables with the same name share a bit
	add	x4, x4, x0, lsl #5
	ldr	w5, [x4, #A_VARS]
	ldrh	w6, [x4, #A_BIT]
	cbnz	w5, 2f
	ldr	w6, [G, #g_nvars]
	add	w7, w6, #1
	str	w7, [G, #g_nvars]
	strh	w6, [x4, #A_BIT]
	mov	w5, #1
	str	w5, [x4, #A_VARS]
2:	mov	x3, #1
	lsl	x3, x3, x6
	b	mkgen

// w0 = name, w1 = type, w2 = CONST
FUNC mkleaf
	add	x3, TY, x1, lsl #5
	ldr	w3, [x3, #Y_META]
	lsr	w3, w3, #31
	orr	w2, w2, w3, lsl #4	// F_TV
	orr	w2, w1, w2, lsl #KSH
	mov	x3, #0
	b	mkgen

// Search for a free variable other than w8 whose bit is x9.
// w0 = term, w7 = stamp, x6 = array of stamps, x5 = list of bound
// variables with this bit. w0 = 1 if there is one.
FUNC other
	NODE	x1, x0
	ldr	x2, [x1, #N_BL]
	tst	x2, x9
	b.eq	8f
	ldrb	w3, [x1, #N_KF]
	and	w3, w3, #7
	cmp	w3, #VAR
	b.eq	4f
	ldr	w4, [x6, x0, lsl #2]
	cmp	w4, w7
	b.eq	8f
	str	w7, [x6, x0, lsl #2]
	cbnz	w3, 2f
	ldp	w0, w1, [x1]
	DEPTH
	stp	x30, x1, [sp, #-16]!
	bl	other
	ldp	x30, x1, [sp], #16
	cbnz	w0, 9f
	mov	w0, w1
	b	other
2:	ldp	w2, w0, [x1]
	NODE	x4, x2
	ldr	x4, [x4, #N_BL]
	cmp	x4, x9
	b.ne	other
	DEPTH
	stp	x5, x2, [sp, #-32]!	// list entry: next, variable
	stp	x30, x7, [sp, #16]
	mov	x5, sp
	FRESH	w7
	bl	other
	ldp	x30, x7, [sp, #16]
	ldr	x5, [sp], #32
	ret
4:	cmp	w0, w8
	b.eq	8f
	mov	x4, x5
5:	cbz	x4, 7f
	ldr	w2, [x4, #8]
	ldr	x4, [x4]
	cmp	w0, w2
	b.ne	5b
8:	mov	w0, #0
9:	ret
7:	mov	w0, #1
	ret

// w0 = variable v, w1 = body s: \v. s
FUNC mkabs
	stp	x30, x0, [sp, #-48]!
	str	w1, [sp, #16]
	mov	w5, #ABS
	bl	find
	cbz	w0, 1f
	ldr	x30, [sp], #48
	ret
1:	ldr	w0, [sp, #8]
	ldr	w1, [sp, #16]
	NODE	x0, x0
	NODE	x1, x1
	ldr	w0, [x0, #N_T]
	ldr	w1, [x1, #N_T]
	and	w0, w0, #0xffffff
	and	w1, w1, #0xffffff
	bl	mkfun
	mov	w2, w0
	mov	w6, #1
	b	2f

// The same if the type w2 of the abstraction is known. w6 = 1 if another
// free variable of s can have the same bit as v, else 0. If w6 = 2, x3 is
// the N_BL of the abstraction.
FUNC mkabst
	stp	x30, x0, [sp, #-48]!
	str	w1, [sp, #16]
	str	x3, [sp, #32]
2:	ldr	w0, [sp, #8]
	ldr	w1, [sp, #16]
	NODE	x3, x0
	NODE	x4, x1
	ldr	w5, [x3, #N_T]
	ldr	w8, [x4, #N_T]
	orr	w5, w5, w8
	and	w5, w5, #(F_TV << KSH)
	orr	w2, w2, w5
	mov	w5, #((ABS | F_ABS) << KSH)
	orr	w2, w2, w5
	tbnz	w6, #1, 5f
	ldr	x9, [x3, #N_BL]
	ldr	x3, [x4, #N_BL]
	cbz	w6, 3f
	tst	x3, x9
	b.eq	4f
	stp	w2, w6, [sp, #20]
	mov	w8, w0
	mov	w0, w1
	ldr	x6, [G, #g_fst]
	mov	x5, #0
	FRESH	w7
	bl	other
	ldr	w1, [sp, #16]
	NODE	x4, x1
	ldr	x3, [x4, #N_BL]
	bic	x9, x3, x9
	cmp	w0, #0
	csel	x3, x3, x9, ne
	ldr	w2, [sp, #20]
	ldp	x30, x0, [sp], #48
	b	mkgen
3:	bic	x3, x3, x9
4:	ldp	x30, x0, [sp], #48
	b	mkgen
5:	ldr	x3, [sp, #32]
	b	4b

// w0 = variable, w1 = term: w0 = 1 if the variable is free in it, else 0
FUNC free
	NODE	x2, x0
	NODE	x3, x1
	ldr	x9, [x2, #N_BL]
	ldr	x3, [x3, #N_BL]
	tst	x3, x9
	b.eq	1f
	mov	w8, w0
	mov	w0, w1
	ldr	x6, [G, #g_fst]
	FRESH	w7
	b	free1
1:	mov	w0, #0
	ret
FUNC free1
	cmp	w0, w8
	b.eq	7f
	NODE	x1, x0
	ldr	x2, [x1, #N_BL]
	tst	x2, x9
	b.eq	8f
	ldrb	w3, [x1, #N_KF]
	and	w3, w3, #7
	cmp	w3, #VAR
	b.eq	8f
	ldr	w4, [x6, x0, lsl #2]
	cmp	w4, w7
	b.eq	8f
	str	w7, [x6, x0, lsl #2]
	ldp	w0, w1, [x1]
	cbnz	w3, 2f
	DEPTH
	stp	x30, x1, [sp, #-16]!
	bl	free1
	ldp	x30, x1, [sp], #16
	cbnz	w0, 9f
	mov	w0, w1
	b	free1
2:	cmp	w3, #ABS
	ccmp	w0, w8, #0, eq
	b.eq	8f
	mov	w0, w1
	b	free1
7:	mov	w0, #1
9:	ret
8:	mov	w0, #0
	ret

// w0 = l, w1 = r: the term l = r
FUNC mkeq
	stp	x30, x1, [sp, #-32]!
	NODE	x2, x0
	ldr	w2, [x2, #N_T]
	and	w2, w2, #0xffffff
	add	x3, TY, x2, lsl #5
	ldr	w4, [x3, #Y_EQ]
	cbz	w4, 2f
1:	mov	w1, w0
	mov	w0, w4
	bl	mkcomb
	ldp	x30, x1, [sp], #32
	b	mkcomb
2:	bl	eqconst
	b	1b

// w0 = term, w2 = its type: w4 = the constant = for this type, which is also
// stored in Y_EQ. Keeps w0 and w1.
FUNC eqconst
	stp	x30, x0, [sp, #-32]!
	stp	w1, w2, [sp, #16]
	mov	w0, w2
	mov	w1, #TYPE_BOOL
	bl	mkfun
	mov	w1, w0
	ldr	w0, [sp, #20]
	bl	mkfun
	mov	w1, w0
	mov	w0, #NAME_EQ
	mov	w2, #CONST
	bl	mkleaf
	mov	w4, w0
	ldp	w1, w2, [sp, #16]
	add	x3, TY, x2, lsl #5
	str	w4, [x3, #Y_EQ]
	ldp	x30, x0, [sp], #32
	ret

// w0 = term: its two sides in w0 and w1 if it is an equation, else w1 = 0.
// Changes x0 to x4.
FUNC norm
	NODE	x2, x0
	ldr	w3, [x2, #N_T]
	tst	w3, #(7 << KSH)
	b.ne	1f
	ldp	w2, w1, [x2]
	NODE	x2, x2
	ldr	w3, [x2, #N_T]
	tst	w3, #(7 << KSH)
	b.ne	1f
	ldp	w4, w2, [x2]
	NODE	x4, x4
	ldrb	w3, [x4, #N_KF]
	and	w3, w3, #7
	ldr	w4, [x4]
	cmp	w3, #CONST
	ccmp	w4, #NAME_EQ, #0, eq
	b.ne	1f
	mov	w0, w2
	ret
1:	mov	w1, #0
	ret

// w0, w1: a conclusion as one term
FUNC termof
	cbnz	w1, mkeq
	ret

// w0 = f, w1 = x: the application, after a check of the types
FUNC app
	NODE	x2, x0
	NODE	x3, x1
	ldr	w2, [x2, #N_T]
	ldr	w3, [x3, #N_T]
	and	w2, w2, #0xffffff
	and	w3, w3, #0xffffff
	add	x2, TY, x2, lsl #5
	ldp	w4, w5, [x2, #Y_META]
	tbz	w4, #YF_FUN, err_app
	cmp	w5, w3
	b.eq	mkcomb
	b	err_app

// ------------------------------------------- terms up to bound names
//
// Hypotheses are the same if they differ only in names of bound variables.
// Every such class of terms has a representative, the first term for which
// it was needed. A term without ABS is its own.

	.macro	CRCNZ d, a, b, c	// hash of three words, never 0
	crc32cw	\d, \a, \b
	crc32cw	\d, \d, \c
	cmp	\d, #0
	cinc	\d, \d, eq
	.endm

// w0 = term: a hash that does not depend on names of variables.
// Changes x0 to x5.
FUNC ahash
	ldr	x2, [G, #g_ah]
	ldr	w3, [x2, x0, lsl #2]
	cbnz	w3, 9f
	NODE	x1, x0
	ldr	w3, [x1, #N_T]
	ubfx	w4, w3, #KSH, #3
	and	w5, w3, #0xffffff
	cmp	w4, #VAR
	b.hs	3f
	DEPTH
	stp	x30, x0, [sp, #-32]!
	ldp	w0, w1, [x1]
	stp	w4, w1, [sp, #20]
	cbnz	w4, 1f
	bl	ahash
	b	2f
1:	NODE	x0, x0
	ldr	w0, [x0, #N_T]
	and	w0, w0, #0xffffff
2:	str	w0, [sp, #16]
	ldr	w0, [sp, #24]
	bl	ahash
	ldp	w1, w4, [sp, #16]
	CRCNZ	w3, w4, w1, w0
	ldp	x30, x0, [sp], #32
	b	4f
3:	csel	w5, w0, w5, ne		// CONST: itself, VAR: the type
	CRCNZ	w3, w4, w5, wzr
4:	ldr	x2, [G, #g_ah]
	str	w3, [x2, x0, lsl #2]
9:	mov	w0, w3
	ret

// w0 = term: its representative. Keeps x10 to x17.
FUNC rep
	NODE	x1, x0
	ldrb	w2, [x1, #N_KF]
	tbz	w2, #3, 9f
	ldr	w3, [x1, #N_REP]
	cbnz	w3, 8f
	stp	x30, x0, [sp, #-48]!
	bl	ahash
	ldr	x5, [sp, #8]
	NODE	x1, x5
	ldr	x2, [x1, #N_BL]
	crc32cx	w3, w0, x2
	ldp	x6, x7, [G, #(g_reps + W_NUM)]
	cmp	x6, x7
	b.hs	7f
1:	ldp	x6, x7, [G, #g_reps]
	mov	w4, w3
2:	and	x4, x4, x7
	ldr	x0, [x6, x4, lsl #3]
	cbz	x0, 4f
	add	x4, x4, #1
	lsr	x8, x0, #32
	cmp	w8, w3
	b.ne	2b
	mov	w0, w0
	stp	x4, x3, [sp, #16]
	str	x0, [sp, #32]
	mov	w1, w5
	bl	order
	ldp	x4, x3, [sp, #16]
	ldr	x5, [sp, #8]
	cbz	w0, 3f
	ldp	x6, x7, [G, #g_reps]
	b	2b
3:	ldr	x0, [sp, #32]
	b	5f
4:	orr	x0, x5, x3, lsl #32	// the first of its class
	str	x0, [x6, x4, lsl #3]
	ldr	x6, [G, #(g_reps + W_NUM)]
	add	x6, x6, #1
	str	x6, [G, #(g_reps + W_NUM)]
	mov	w0, w5
5:	NODE	x1, x5
	str	w0, [x1, #N_REP]
	ldr	x30, [sp], #48
	ret
7:	add	x0, G, #g_reps
	bl	grow
	b	1b
8:	mov	w0, w3
9:	ret

// w0 = l, w1 = r: the representative of l = r if there is one, else 0. The
// term l = r itself need not exist. Changes x0 to x9.
FUNC repeq
	NODE	x2, x0
	NODE	x3, x1
	ldr	w4, [x2, #N_T]
	ldr	w5, [x3, #N_T]
	orr	w5, w5, w4
	tbz	w5, #(KSH + 3), findeq
	stp	x30, x0, [sp, #-64]!
	str	x1, [sp, #16]
	and	w2, w4, #0xffffff
	add	x3, TY, x2, lsl #5
	ldr	w4, [x3, #Y_EQ]
	cbnz	w4, 1f
	bl	eqconst
1:	str	w4, [sp, #24]
	mov	w0, w4
	bl	ahash
	str	w0, [sp, #28]
	ldr	x0, [sp, #8]
	bl	ahash
	ldr	w1, [sp, #28]
	CRCNZ	w3, wzr, w1, w0
	str	w3, [sp, #28]
	ldr	x0, [sp, #16]
	bl	ahash
	ldr	w1, [sp, #28]
	CRCNZ	w3, wzr, w1, w0
	ldp	x0, x1, [sp, #8]
	NODE	x0, x0
	NODE	x1, x1
	ldr	x0, [x0, #N_BL]
	ldr	x1, [x1, #N_BL]
	orr	x0, x0, x1
	crc32cx	w3, w3, x0
	mov	w4, w3
2:	ldp	x6, x7, [G, #g_reps]
	and	x4, x4, x7
	ldr	x0, [x6, x4, lsl #3]
	cbz	x0, 9f
	add	x4, x4, #1
	lsr	x8, x0, #32
	cmp	w8, w3
	b.ne	2b
	mov	w0, w0
	NODE	x1, x0
	ldrb	w5, [x1, #N_KF]
	tst	w5, #7
	b.ne	2b
	ldp	w6, w7, [x1]		// (= l'), r'
	NODE	x1, x6
	ldrb	w5, [x1, #N_KF]
	tst	w5, #7
	b.ne	2b
	ldp	w5, w1, [x1]
	ldr	w6, [sp, #24]
	cmp	w5, w6
	b.ne	2b
	stp	x4, x3, [sp, #32]
	stp	w0, w7, [sp, #48]
	ldr	w0, [sp, #8]
	bl	order
	cbnz	w0, 3f
	ldr	w0, [sp, #16]
	ldr	w1, [sp, #52]
	bl	order
	cbnz	w0, 3f
	ldr	w0, [sp, #48]
9:	ldr	x30, [sp], #64
	ret
3:	ldp	x4, x3, [sp, #32]
	b	2b

// w0, w1 = terms: w0 = 1 if they are the same up to bound names, else 0.
// Changes x0 to x9.
FUNC aeq
	cmp	w0, w1
	b.eq	7f
	NODE	x2, x0
	NODE	x3, x1
	ldp	w4, w6, [x2, #N_T]	// and N_REP
	ldp	w5, w7, [x3, #N_T]
	and	w8, w4, w5
	tbz	w8, #(KSH + 3), 8f	// F_ABS
	eor	w8, w4, w5
	tst	w8, #0xffffff
	b.ne	8f
	ldr	x4, [x2, #N_BL]
	ldr	x5, [x3, #N_BL]
	cmp	x4, x5
	b.ne	8f
	cmp	w6, #0
	ccmp	w7, #0, #4, ne
	b.eq	1f
	cmp	w6, w7
	cset	w0, eq
	ret
1:	str	x30, [sp, #-16]!
	bl	order
	ldr	x30, [sp], #16
	cmp	w0, #0
	cset	w0, eq
	ret
7:	mov	w0, #1
	ret
8:	mov	w0, #0
	ret

// The same for two conclusions (w0, w1) and (w2, w3).
FUNC aeq2
	cbz	w1, 2f
	cbz	w3, 8b
	stp	x30, x1, [sp, #-32]!
	str	w3, [sp, #16]
	mov	w1, w2
	bl	aeq
	ldp	x30, x1, [sp]
	ldr	w2, [sp, #16]
	add	sp, sp, #32
	cbz	w0, 8b
	mov	w0, w2
	b	aeq
2:	cbnz	w3, 8b
	mov	w1, w2
	b	aeq

// w0, w1 = terms: compare in the order of hypotheses. w0 = -1, 0 or 1; it
// is 0 if they are the same up to bound names. Changes x0 to x9.
FUNC order
	cmp	w0, w1
	b.eq	8f
1:	NODE	x2, x0
	NODE	x3, x1
	ldrb	w4, [x2, #N_KF]
	ldrb	w5, [x3, #N_KF]
	orr	w6, w4, w5
	tst	w6, #(7 | F_ABS)
	b.ne	2f
	ldp	w0, w6, [x2]		// two applications without ABS
	ldp	w1, w7, [x3]
	cmp	w0, w1
	b.ne	1b
	mov	w0, w6
	mov	w1, w7
	b	1b
2:	tbnz	w6, #3, 5f
	and	w4, w4, #7
	and	w5, w5, #7
	adr	x6, ranks
	ldrb	w8, [x6, x4]
	ldrb	w9, [x6, x5]
	cmp	w8, w9
	b.ne	7f
leaves:	ldp	w0, w6, [x2]		// names, then types
	ldp	w1, w7, [x3]
	cmp	w0, w1
	b.eq	6f
	stp	x30, x6, [sp, #-32]!
	str	x7, [sp, #16]
	bl	cname
	ldp	x30, x6, [sp]
	ldr	x7, [sp, #16]
	add	sp, sp, #32
	cbnz	w0, 10f
6:	mov	w0, w6
	mov	w1, w7
	b	ctype
7:	mov	w0, #1
	cneg	w0, w0, lo
10:	ret
8:	mov	w0, #0
	ret
5:	stp	x30, x16, [sp, #-32]!
	str	x17, [sp, #16]
	mov	x16, #0
	mov	x17, #0
	FRESH	w9
	bl	order1
	ldr	x17, [sp, #16]
	ldp	x30, x16, [sp], #32
	ret

// x16 = list of the binders passed, 32 bytes each: next, two variables,
// old x17, old w9. x17 = N_BL of all of them whose two variables differ.
// w9 = stamp: marks an application with the term in N_M that it equals.
// If the result is not 0, it is final, so that x2 to x9 may be lost.
order1:
	NODE	x2, x0
	NODE	x3, x1
	cmp	w0, w1
	b.ne	1f
	ldr	x4, [x2, #N_BL]
	tst	x4, x17
	b.eq	8b
1:	ldrb	w4, [x2, #N_KF]
	ldrb	w5, [x3, #N_KF]
	orr	w6, w4, w5
	tst	w6, #7
	b.ne	2f
	ldp	w6, w7, [x2, #N_ST]
	cmp	w6, w9
	ccmp	w7, w1, #0, eq
	b.eq	8b
	DEPTH
	stp	x30, x2, [sp, #-32]!
	ldp	w0, w6, [x2]
	ldp	w4, w7, [x3]
	stp	w1, w6, [sp, #16]
	str	w7, [sp, #24]
	mov	w1, w4
	bl	order1
	cbnz	w0, 3f
	ldp	w0, w1, [sp, #20]
	bl	order1
	cbnz	w0, 3f
	ldr	x2, [sp, #8]
	ldr	w1, [sp, #16]
	stp	w9, w1, [x2, #N_ST]
3:	ldr	x30, [sp], #32
	ret
2:	and	w4, w4, #7
	and	w5, w5, #7
	adr	x6, ranks
	ldrb	w7, [x6, x4]
	ldrb	w8, [x6, x5]
	cmp	w7, w8
	b.ne	7b
	cmp	w4, #ABS
	b.ne	5f
	ldp	w4, w0, [x2]
	ldp	w5, w1, [x3]
	NODE	x6, x4
	NODE	x7, x5
	ldr	w2, [x6, #N_T]
	ldr	w3, [x7, #N_T]
	eor	w8, w2, w3
	tst	w8, #0xffffff
	b.ne	4f
	DEPTH
	stp	x16, x30, [sp, #-48]!
	stp	w4, w5, [sp, #16]
	stp	x17, x9, [sp, #24]
	mov	x16, sp
	cmp	w4, w5
	b.eq	31f
	ldr	x6, [x6, #N_BL]
	ldr	x7, [x7, #N_BL]
	orr	x17, x17, x6
	orr	x17, x17, x7
31:	FRESH	w9
	bl	order1
	ldp	x17, x9, [sp, #24]
	ldp	x16, x30, [sp], #48
	ret
4:	and	w0, w2, #0xffffff
	and	w1, w3, #0xffffff
	b	ctype
5:	cmp	w4, #VAR		// two variables or two constants
	b.ne	leaves
	mov	x6, x16
51:	cbz	x6, 53f
	ldp	w7, w8, [x6, #16]
	ldr	x6, [x6]
	cmp	w0, w7
	b.eq	52f
	cmp	w1, w8
	b.ne	51b
	mov	w0, #1			// bound variables come first
	ret
52:	cmp	w1, w8
	b.eq	8b
	mov	w0, #-1
	ret
53:	cmp	w0, w1
	b.eq	8b
	b	leaves
ranks:	.byte	2, 3, 0, 1, 0, 0, 0, 0	// of the kinds
	.balign	4

// --------------------------------------------------------- substitution
//
// The arrays x15 (values) and x16 (variables) with w17 entries hold the
// pairs. Entries with value 0 do not count. x12 is the union of the N_BL of
// the variables, and x14 that of the values. Variables have stamp w13 and
// their value in N_M; the stamp also marks terms whose result is in N_M.

// Set x12 to x14 and the stamps for the pairs x15 to x17. The first pair of
// a variable counts.
FUNC setpairs
	FRESH	w13
	mov	x12, #0
	mov	x14, #0
	mov	w3, w17
1:	cbz	w3, 2f
	sub	w3, w3, #1
	ldr	w0, [x15, x3, lsl #2]
	ldr	w1, [x16, x3, lsl #2]
	NODE	x1, x1
	NODE	x2, x0
	ldr	x4, [x1, #N_BL]
	ldr	x5, [x2, #N_BL]
	orr	x12, x12, x4
	orr	x14, x14, x5
	stp	w13, w0, [x1, #N_ST]
	b	1b
2:	ret

// w0 = term: replace the variables. Keeps x10 to x17.
FUNC vs
	NODE	x1, x0
	ldr	x2, [x1, #N_BL]
	tst	x2, x12
	b.eq	9f
	ldp	w3, w4, [x1, #N_ST]
	cmp	w3, w13
	b.eq	8f
	ldrb	w3, [x1, #N_KF]
	ands	w3, w3, #7
	b.ne	4f
	ldp	w0, w3, [x1]
	NODE	x4, x3
	prfm	pldl1keep, [x4]
	NODE	x5, x0
	ldr	x5, [x5, #N_BL]
	DEPTH
	stp	x30, x1, [sp, #-32]!
	tst	x5, x12
	b.eq	3f			// nothing to do in the function
	str	w3, [sp, #20]
	bl	vs
	ldr	w3, [sp, #20]
	NODE	x4, x3
3:	ldr	x5, [x4, #N_BL]
	mov	w1, w3
	tst	x5, x12
	b.eq	2f
	str	w0, [sp, #16]
	mov	w0, w3
	bl	vs
	mov	w1, w0
	ldr	w0, [sp, #16]
2:	bl	mkcomb			// gives the same term if nothing changed
	ldp	x30, x1, [sp], #32
	stp	w13, w0, [x1, #N_ST]
	ret
8:	mov	w0, w4
9:	ret
4:	cmp	w3, #ABS
	b.ne	9b			// another variable with the same bit
5:	DEPTH
	stp	x30, x1, [sp, #-16]!
	ldp	w5, w0, [x1]
	NODE	x6, x5
	ldr	w7, [x6, #N_ST]
	ldr	x6, [x6, #N_BL]
	cmp	w7, w13
	b.eq	6f			// the bound variable is one of the pairs
	tst	x6, x14
	b.ne	6f			// a value may mention it
	bl	vs
	ldr	x1, [sp, #8]
	mov	w3, w0
	ldp	w0, w2, [x1, #N_A]
	mov	w4, w2
	ldr	w2, [x1, #N_T]
	and	w2, w2, #0xffffff
	cmp	w3, w4
	b.eq	7f
	NODE	x5, x0			// no value has the bit of v, so it is in the
	ldr	x5, [x5, #N_BL]		// new term only if it is in the old one
	ldr	x4, [x1, #N_BL]
	tst	x4, x5
	cset	w6, ne
	mov	w1, w3
	bl	mkabst
	ldp	x30, x1, [sp], #16
	stp	w13, w0, [x1, #N_ST]
	ret
7:	ldr	x1, [sp, #8]
	sub	x0, x1, ND
	lsr	x0, x0, #5
	stp	w13, w0, [x1, #N_ST]
	ldr	x30, [sp], #16
	ret
6:	bl	vs_abs
	ldp	x30, x1, [sp], #16
	stp	w13, w0, [x1, #N_ST]
	ret

// x1 = address of an ABS node: the general case, as vsubst in fusion.ml
FUNC vs_abs
	sub	sp, sp, #112
	stp	x30, x1, [sp]
	stp	x10, x11, [sp, #16]
	stp	x12, x13, [sp, #32]
	stp	x14, x15, [sp, #48]
	stp	x16, x17, [sp, #64]
	ldp	w2, w3, [x1]
	stp	w2, w3, [sp, #80]	// v, s
	mov	x11, sp			// frame
	add	x4, x17, #2
	and	x4, x4, #~1
	lsl	x4, x4, #2		// bytes for n + 1 entries
	add	x5, x4, #8
	lsl	x5, x5, #1
	sub	x5, sp, x5
	cmp	x5, SL
	b.lt	err_deep
	and	sp, x5, #~15
	mov	x5, sp
	add	x6, x5, x4
	add	x5, x5, #4		// the first entry is for a new name
	add	x6, x6, #4
	mov	w7, #0			// entries copied
	mov	w8, #0
1:	cmp	w8, w17
	b.hs	2f
	ldr	w9, [x15, x8, lsl #2]
	ldr	w10, [x16, x8, lsl #2]
	add	w8, w8, #1
	cbz	w9, 1b
	cmp	w10, w2
	b.eq	1b
	str	w9, [x5, x7, lsl #2]
	str	w10, [x6, x7, lsl #2]
	add	w7, w7, #1
	b	1b
2:	cbz	w7, 80f
	mov	x15, x5
	mov	x16, x6
	mov	w17, w7
	bl	setpairs
	ldr	w0, [x11, #84]
	bl	vs
	ldr	w1, [x11, #84]
	cmp	w0, w1
	b.eq	80f
	str	w0, [x11, #88]
	// does v occur in a value whose variable is free in s?
	mov	w10, #0
3:	cmp	w10, w17
	b.hs	5f
	ldr	w0, [x11, #80]
	ldr	w1, [x15, x10, lsl #2]
	bl	free
	cbz	w0, 4f
	ldr	w0, [x16, x10, lsl #2]
	ldr	w1, [x11, #84]
	bl	free
	cbnz	w0, 6f
4:	add	w10, w10, #1
	b	3b
5:	ldr	w0, [x11, #80]
	ldr	w1, [x11, #88]
7:	ldr	x2, [x11, #8]
	ldr	w2, [x2, #N_T]
	and	w2, w2, #0xffffff
	mov	w6, #1
	bl	mkabst
	b	81f
6:	ldr	w10, [x11, #80]		// add primes until it is not free in s1
8:	mov	w0, w10
	ldr	w1, [x11, #88]
	bl	free
	cbz	w0, 9f
	mov	w0, w10
	bl	primed
	mov	w10, w0
	b	8b
9:	sub	x15, x15, #4
	sub	x16, x16, #4
	add	w17, w17, #1
	str	w10, [x15]
	ldr	w0, [x11, #80]
	str	w0, [x16]
	bl	setpairs
	ldr	w0, [x11, #84]
	bl	vs
	mov	w1, w0
	mov	w0, w10
	b	7b
80:	ldr	x0, [x11, #8]
	sub	x0, x0, ND
	lsr	x0, x0, #5
81:	mov	sp, x11
	ldp	x10, x11, [sp, #16]
	ldp	x12, x13, [sp, #32]
	ldp	x14, x15, [sp, #48]
	ldp	x16, x17, [sp, #64]
	mov	w3, w17			// variables get their old stamp again
82:	cbz	w3, 83f
	sub	w3, w3, #1
	ldr	w1, [x15, x3, lsl #2]
	ldr	w2, [x16, x3, lsl #2]
	cbz	w1, 82b
	NODE	x2, x2
	stp	w13, w1, [x2, #N_ST]
	b	82b
83:	ldr	x30, [sp], #112
	ret

// w0 = variable: the variable with a prime added to its name.
// Keeps x10 to x17.
FUNC primed
	NODE	x1, x0
	ldp	w2, w3, [x1]
	stp	x30, x3, [sp, #-16]!
	ldr	x4, [G, #g_names]
	add	x2, x4, x2, lsl #5
	ldr	w1, [x2, #A_LEN]
	ldr	x3, [x2]
	ldr	x0, [G, #g_chars]
	ldr	x5, [G, #g_charend]
	add	x6, x0, x1
	add	x6, x6, #1
	cmp	x6, x5
	b.hs	err_names
	mov	w4, #0
1:	cmp	w4, w1
	b.hs	2f
	ldrb	w5, [x3, x4]
	strb	w5, [x0, x4]
	add	w4, w4, #1
	b	1b
2:	mov	w5, #39
	strb	w5, [x0, x4]
	add	w1, w1, #1
	str	x6, [G, #g_chars]
	bl	intern
	ldp	x30, x1, [sp], #16
	b	mkvar

// w0 = value, w1 = variable, w2 = term: substitution with one pair.
// Changes x0 to x17.
FUNC vsubst1
	stp	x30, x2, [sp, #-32]!
	stp	w0, w1, [sp, #16]
	add	x15, sp, #16
	add	x16, sp, #20
	mov	w17, #1
	bl	setpairs
	ldr	w0, [sp, #8]
	bl	vs
	ldr	x30, [sp], #32
	ret

// ------------------------------------------------- instances of types
//
// Type variables have stamp w14 and their value in Y_M. w13 is the stamp
// for terms.

// w0 = variable w, w1 = term s, w2 = variable to skip or 0:
// w0 = 1 if the instance of a free variable of s other than w2 is w.
// Keeps x10 to x17.
FUNC clash
	stp	x10, x11, [sp, #-32]!
	stp	x30, x12, [sp, #16]
	NODE	x3, x0
	ldp	w10, w11, [x3]		// name and type of w
	mov	w8, w2
	mov	w0, w1
	ldr	x3, [G, #g_names]
	add	x3, x3, x10, lsl #5
	ldr	w4, [x3, #A_VARS]
	cbz	w4, 1f
	ldrh	w4, [x3, #A_BIT]
	mov	x9, #1
	lsl	x9, x9, x4
	ldr	x6, [G, #g_fst]
	mov	x5, #0
	FRESH	w7
	bl	clash1
2:	ldp	x30, x12, [sp, #16]
	ldp	x10, x11, [sp], #32
	ret
1:	mov	w0, #0
	b	2b
// w0 = term; the other registers as in other
clash1:
	NODE	x1, x0
	ldr	x2, [x1, #N_BL]
	tst	x2, x9
	b.eq	8f
	ldrb	w3, [x1, #N_KF]
	and	w3, w3, #7
	cmp	w3, #VAR
	b.eq	4f
	ldr	w4, [x6, x0, lsl #2]
	cmp	w4, w7
	b.eq	8f
	str	w7, [x6, x0, lsl #2]
	cbnz	w3, 2f
	ldp	w0, w1, [x1]
	DEPTH
	stp	x30, x1, [sp, #-16]!
	bl	clash1
	ldp	x30, x1, [sp], #16
	cbnz	w0, 9f
	mov	w0, w1
	b	clash1
2:	ldp	w2, w0, [x1]
	NODE	x4, x2
	ldr	x4, [x4, #N_BL]
	cmp	x4, x9
	b.ne	clash1
	DEPTH
	stp	x5, x2, [sp, #-32]!	// list entry: next, variable
	stp	x30, x7, [sp, #16]
	mov	x5, sp
	FRESH	w7
	bl	clash1
	ldp	x30, x7, [sp, #16]
	ldr	x5, [sp], #32
	ret
4:	cmp	w0, w8
	b.eq	8f
	ldp	w3, w4, [x1]
	cmp	w3, w10
	b.ne	8f			// another name
	mov	x3, x5
5:	cbz	x3, 6f
	ldr	w2, [x3, #8]
	ldr	x3, [x3]
	cmp	w0, w2
	b.ne	5b
8:	mov	w0, #0
9:	ret
6:	stp	x30, x5, [sp, #-48]!
	stp	x6, x7, [sp, #16]
	stp	x8, x9, [sp, #32]
	mov	w0, w4
	bl	tysub
	ldp	x6, x7, [sp, #16]
	ldp	x8, x9, [sp, #32]
	ldp	x30, x5, [sp], #48
	cmp	w0, w11
	cset	w0, eq
	ret

// The instance of a term: every type variable a with Y_ST = w14 is replaced
// by the type in Y_M of a. Bound variables get another name where needed.
//
//   In:      w0 = term below NN, x0 < 2^32. w13 = stamp such that every term
//            with N_ST = w13 has its instance in N_M, and w14 = stamp such
//            that every type with Y_ST = w14 has its instance in Y_M.
//            SL and what mkcomb needs.
//   Out:     w0 = the instance
//   Changes: x0 to x9, NN, ST, v0 to v2, flags. Keeps x10 to x17.
//   Stack:   Before each frame of 48 bytes, sp is compared with SL, and the
//            file is refused if it is lower. With its calls, sp stays at or
//            above SL - 272.
FUNC inst
	NODE	x1, x0
	ldr	w2, [x1, #N_T]
	tbz	w2, #(KSH + 4), 9f	// F_TV
	ldp	w3, w4, [x1, #N_ST]
	cmp	w3, w13
	b.eq	8f
	DEPTH
	stp	x30, x1, [sp, #-48]!
	ubfx	w3, w2, #KSH, #3
	cbnz	w3, 1f
	ldp	w0, w3, [x1]
	str	w3, [sp, #20]
	bl	inst
	str	w0, [sp, #16]
	ldr	w0, [sp, #20]
	bl	inst
	mov	w1, w0
	ldr	w0, [sp, #16]
	bl	mkcomb
7:	ldp	x30, x1, [sp], #48
	stp	w13, w0, [x1, #N_ST]
	ret
8:	mov	w0, w4
9:	ret
1:	cmp	w3, #ABS
	b.eq	3f
	ldr	w0, [x1, #N_B]
	bl	tysub
	mov	w1, w0
	ldr	x3, [sp, #8]
	ldrb	w4, [x3, #N_KF]
	ldr	w0, [x3]
	and	w2, w4, #7
	cmp	w2, #VAR
	b.eq	4f
	mov	w2, #CONST
	bl	mkleaf
	b	7b
4:	bl	mkvar
	b	7b
3:	ldp	w0, w3, [x1]		// ABS
	stp	w0, w3, [sp, #16]	// v, s
	bl	inst
	str	w0, [sp, #24]
	// Another free variable of s with the name of v has the same bit, so
	// the bit is in N_BL of the abstraction. This is rare.
	ldp	x1, x2, [sp, #8]
	mov	w2, w2			// v
	NODE	x3, x2
	ldr	x3, [x3, #N_BL]
	ldr	x4, [x1, #N_BL]
	tst	x3, x4
	b.eq	61f
	ldr	w1, [sp, #20]
	ldr	w2, [sp, #16]
	bl	clash
	cbnz	w0, 5f
61:	ldr	w0, [sp, #20]
	mov	w6, #2			// the free variables keep their names
6:	str	w6, [sp, #32]
	bl	inst
	str	w0, [sp, #28]
	ldr	x1, [sp, #8]
	ldr	w0, [x1, #N_T]
	and	w0, w0, #0xffffff
	bl	tysub
	mov	w2, w0
	ldp	w0, w1, [sp, #24]
	ldr	w6, [sp, #32]
	ldr	x3, [sp, #8]
	ldr	x3, [x3, #N_BL]
	bl	mkabst
	b	7b
5:	// the instance of another free variable is that of v: new name
	ldr	w0, [sp, #24]
	bl	primed
	str	w0, [sp, #24]
	ldr	w1, [sp, #20]
	mov	w2, #0
	bl	clash
	cbnz	w0, 5b
	ldr	w0, [sp, #24]
	NODE	x0, x0
	ldr	w0, [x0, #N_A]
	ldr	w1, [sp, #16]
	NODE	x1, x1
	ldr	w1, [x1, #N_B]
	bl	mkvar
	stp	x10, x11, [sp, #-64]!
	stp	x12, x13, [sp, #16]
	stp	x14, x15, [sp, #32]
	stp	x16, x17, [sp, #48]
	ldp	w1, w2, [sp, #(64 + 16)]
	bl	vsubst1
	ldp	x12, x13, [sp, #16]
	ldp	x14, x15, [sp, #32]
	ldp	x16, x17, [sp, #48]
	ldp	x10, x11, [sp], #64
	mov	w6, #1
	b	6b

// ------------------------------------------------------------ hypotheses

// x0 = address of representatives in their order, w1 = number: the set
FUNC hset
	cbz	w1, 9f
	mov	w3, #0
	mov	x4, #0
1:	ldr	w5, [x0, x4, lsl #2]
	crc32cw	w3, w3, w5
	add	x4, x4, #1
	cmp	x4, x1
	b.lo	1b
	ldp	x4, x5, [G, #(g_sets + W_NUM)]
	cmp	x4, x5
	b.hs	8f
	ldp	x4, x5, [G, #g_sets]
	and	x6, x3, x5
2:	ldr	x2, [x4, x6, lsl #3]
	cbz	x2, 5f
	lsr	x7, x2, #32
	cmp	w7, w3
	b.ne	4f
	mov	w2, w2
	add	x7, HS, x2, lsl #4
	ldp	w8, w7, [x7]
	and	w7, w7, #0xffffff
	cmp	w7, w1
	b.ne	4f
	ldr	x9, [G, #g_hel]
	add	x8, x9, x8, lsl #2
3:	sub	w7, w7, #1
	ldr	w9, [x8, x7, lsl #2]
	ldr	w5, [x0, x7, lsl #2]
	cmp	w9, w5
	b.ne	6f
	cbnz	w7, 3b
	mov	w0, w2
	ret
6:	ldr	x5, [G, #(g_sets + W_MASK)]
4:	add	x6, x6, #1
	and	x6, x6, x5
	b	2b
9:	mov	w0, #0
	ret
5:	ldr	w2, [G, #g_nhsets]
	mov	w7, #MAXHSETS
	cmp	w2, w7
	b.hs	err_hyps
	lsr	w7, w1, #24
	cbnz	w7, err_hyps
	orr	x7, x2, x3, lsl #32
	str	x7, [x4, x6, lsl #3]
	add	w7, w2, #1
	str	w7, [G, #g_nhsets]
	ldr	x7, [G, #(g_sets + W_NUM)]
	add	x7, x7, #1
	str	x7, [G, #(g_sets + W_NUM)]
	ldr	x6, [G, #g_nhel]
	add	x7, x6, x1
	mov	x8, #MAXHEL
	cmp	x7, x8
	b.hs	err_hyps
	str	x7, [G, #g_nhel]
	ldr	x9, [G, #g_hel]
	add	x9, x9, x6, lsl #2
	add	x7, HS, x2, lsl #4
	stp	x30, x2, [sp, #-32]!
	str	x7, [sp, #16]
	str	w6, [x7, #H_OFF]
	mov	w5, w1			// length and flags
	mov	x6, #0			// N_BL
	mov	x8, x0
7:	ldr	w0, [x8], #4
	str	w0, [x9], #4
	NODE	x2, x0
	ldr	x3, [x2, #N_BL]
	ldrb	w4, [x2, #N_KF]
	orr	x6, x6, x3
	ubfx	w4, w4, #3, #1
	orr	w5, w5, w4, lsl #HF_ABS
	mov	w7, w1
	bl	norm
	cmp	w1, #0
	cset	w2, ne
	orr	w5, w5, w2, lsl #HF_EQ
	sub	w1, w7, #1
	cbnz	w1, 7b
	ldp	x30, x2, [sp]
	ldr	x7, [sp, #16]
	add	sp, sp, #32
	str	w5, [x7, #H_LEN]
	str	x6, [x7, #H_BL]
	mov	w0, w2
	ret
8:	stp	x30, x0, [sp, #-16]!
	add	x0, G, #g_sets
	bl	grow
	ldp	x30, x0, [sp], #16
	b	hset

// w0 = term: the set with only this hypothesis. Changes x0 to x15.
FUNC single
	NODE	x1, x0
	ldrb	w2, [x1, #N_KF]
	tbz	w2, #3, 1f
	stp	x30, xzr, [sp, #-16]!
	bl	rep
	str	w0, [sp, #8]
	add	x0, sp, #8
	mov	w1, #1
	bl	hset
	ldr	x30, [sp], #16
	ret
1:	ldr	w2, [x1, #N_REP]	// a term without ABS remembers its set
	cbnz	w2, 3f
	stp	x30, x1, [sp, #-32]!
	str	w0, [sp, #16]
	add	x0, sp, #16
	mov	w1, #1
	bl	hset
	ldp	x30, x1, [sp], #32
	str	w0, [x1, #N_REP]
	ret
3:	mov	w0, w2
	ret

// w0, w1 = different nonempty sets: their union. Keeps x16 and x17.
FUNC union
	stp	x30, x0, [sp, #-32]!
	str	x1, [sp, #16]
	add	x2, HS, x0, lsl #4
	add	x3, HS, x1, lsl #4
	ldp	w10, w11, [x2]
	ldp	w12, w13, [x3]
	and	w11, w11, #0xffffff
	and	w13, w13, #0xffffff
	ldr	x4, [G, #g_hel]
	add	x10, x4, x10, lsl #2
	add	x12, x4, x12, lsl #2
	ldr	x14, [G, #g_nhel]
	add	x5, x14, x11
	add	x5, x5, x13
	mov	x6, #MAXHEL
	cmp	x5, x6
	b.hs	err_hyps
	add	x14, x4, x14, lsl #2
	add	x11, x10, x11, lsl #2
	add	x13, x12, x13, lsl #2
	mov	w15, #0			// 1: not the first set, 2: not the second
1:	ldr	w0, [x10]
	ldr	w1, [x12]
	cmp	w0, w1
	b.ne	3f
2:	str	w0, [x14], #4
	add	x10, x10, #4
	add	x12, x12, #4
	b	5f
3:	bl	order
	tbnz	w0, #31, 4f
	ldr	w0, [x12], #4
	str	w0, [x14], #4
	orr	w15, w15, #1
	b	5f
4:	ldr	w0, [x10], #4
	str	w0, [x14], #4
	orr	w15, w15, #2
5:	cmp	x10, x11
	ccmp	x12, x13, #2, lo
	b.lo	1b
	cmp	x10, x11
	b.hs	7f
	orr	w15, w15, #2
6:	ldr	w0, [x10], #4
	str	w0, [x14], #4
	cmp	x10, x11
	b.lo	6b
	b	9f
7:	cmp	x12, x13
	b.hs	9f
	orr	w15, w15, #1
8:	ldr	w0, [x12], #4
	str	w0, [x14], #4
	cmp	x12, x13
	b.lo	8b
9:	ldp	x30, x0, [sp]
	ldr	x1, [sp, #16]
	add	sp, sp, #32
	tbz	w15, #0, 10f
	tbz	w15, #1, 11f
	ldr	x4, [G, #g_hel]
	ldr	x5, [G, #g_nhel]
	add	x0, x4, x5, lsl #2
	sub	x1, x14, x0
	lsr	x1, x1, #2
	b	hset
11:	mov	w0, w1
10:	ret

// w0 = set, (w1, w2) = conclusion: the set without it. Changes x0 to x15.
FUNC remove
	cbz	w0, 9f
	NODE	x3, x1
	NODE	x4, x2
	ldr	x5, [x3, #N_BL]
	ldr	x6, [x4, #N_BL]
	orr	x5, x5, x6
	add	x7, HS, x0, lsl #4
	ldr	x6, [x7, #H_BL]
	bics	xzr, x5, x6
	b.ne	9f			// a free variable that the set lacks
	ldr	w6, [x7, #H_LEN]
	ldr	w5, [x3, #N_T]
	ldr	w4, [x4, #N_T]		// 0 for term 0
	orr	w5, w5, w4
	tbz	w5, #(KSH + 3), 1f
	tbz	w6, #HF_ABS, 9f
1:	cbz	w2, 2f
	tbz	w6, #HF_EQ, 9f
2:	stp	x30, x0, [sp, #-32]!
	stp	w1, w2, [sp, #16]
	mov	w0, w1
	cbz	w2, 21f
	mov	w1, w2
	bl	repeq
	cbz	w0, 8f
	b	3f
21:	bl	rep
3:	ldr	w1, [sp, #8]
	add	x7, HS, x1, lsl #4
	ldp	w2, w3, [x7]
	and	w3, w3, #0xffffff
	ldr	x4, [G, #g_hel]
	add	x2, x4, x2, lsl #2
	mov	x5, #0
4:	ldr	w6, [x2, x5, lsl #2]
	cmp	w6, w0
	b.eq	5f
	add	x5, x5, #1
	cmp	x5, x3
	b.lo	4b
8:	ldp	x30, x0, [sp], #32
9:	ret
5:	// copy the others behind the last set
	ldr	x6, [G, #g_nhel]
	add	x7, x6, x3
	mov	x8, #MAXHEL
	cmp	x7, x8
	b.hs	err_hyps
	add	x0, x4, x6, lsl #2
	mov	x6, x0
	mov	x7, #0
6:	ldr	w8, [x2, x7, lsl #2]
	cmp	x7, x5
	b.eq	7f
	str	w8, [x6], #4
7:	add	x7, x7, #1
	cmp	x7, x3
	b.lo	6b
	sub	w1, w3, #1
	ldp	x30, x7, [sp], #32
	b	hset

// w0 = l, w1 = r: the term l = r if it exists, else 0
FUNC findeq
	NODE	x2, x0
	ldr	w2, [x2, #N_T]
	and	w2, w2, #0xffffff
	add	x3, TY, x2, lsl #5
	ldr	w4, [x3, #Y_EQ]
	cbz	w4, 4f
5:	stp	x30, x1, [sp, #-16]!
	mov	w1, w0
	mov	w0, w4
	mov	w5, #COMB
	bl	find
	ldr	w1, [sp, #8]
	cbz	w0, 9f
	mov	w5, #COMB
	bl	find
9:	ldr	x30, [sp], #16
	ret
4:	str	x30, [sp, #-16]!
	bl	eqconst
	ldr	x30, [sp], #16
	b	5b

// w0 = set, x10 = function on terms (vs or inst, with its registers set):
// the set of the results. Changes x0 to x11.
FUNC hmap
	cbz	w0, 9f
	stp	x30, x0, [sp, #-64]!
	add	x1, HS, x0, lsl #4
	ldp	w2, w3, [x1]
	and	w3, w3, #0xffffff
	ldr	x4, [G, #g_hel]
	add	x2, x4, x2, lsl #2
	ldr	x5, [G, #g_nhel]
	add	x6, x5, x3
	mov	x7, #MAXHEL
	cmp	x6, x7
	b.hs	err_hyps
	add	x5, x4, x6, lsl #2	// results are written backwards from here
	stp	x2, x3, [sp, #16]	// elements, number left
	stp	x5, x5, [sp, #32]	// first result, end of the results
	str	wzr, [sp, #48]		// 1 if something changed
1:	ldp	x2, x3, [sp, #16]
	sub	x3, x3, #1
	str	x3, [sp, #24]
	ldr	w0, [x2, x3, lsl #2]
	str	w0, [sp, #52]
	blr	x10
	ldr	w1, [sp, #52]
	cmp	w0, w1
	b.eq	2f
	str	w0, [sp, #48]
	bl	rep
2:	// insert the result
	ldp	x11, x5, [sp, #32]
	str	w0, [sp, #52]
	sub	x4, x11, #4
	str	x4, [sp, #32]
3:	cmp	x11, x5
	b.hs	6f
	ldr	w1, [x11]
	ldr	w0, [sp, #52]
	bl	order
	cbz	w0, 7f
	tbnz	w0, #31, 6f
	ldr	w1, [x11]		// a larger element goes behind it
	str	w1, [x11, #-4]
	add	x11, x11, #4
	ldr	x5, [sp, #40]
	b	3b
6:	ldr	w0, [sp, #52]
	str	w0, [x11, #-4]
	b	8f
7:	// it is there already: move back what was moved
	ldr	x4, [sp, #32]
	add	x4, x4, #4
	str	x4, [sp, #32]
71:	cmp	x11, x4
	b.ls	8f
	ldr	w1, [x11, #-8]
	str	w1, [x11, #-4]
	sub	x11, x11, #4
	b	71b
8:	ldr	x3, [sp, #24]
	cbnz	x3, 1b
	ldr	w1, [sp, #48]
	cbz	w1, 10f
	ldp	x0, x5, [sp, #32]
	sub	x1, x5, x0
	lsr	x1, x1, #2
	ldr	x30, [sp], #64
	b	hset
10:	ldp	x30, x0, [sp], #64
9:	ret
