// holtrace_c_check: check a HOLTrace-c file. AArch64, one function without
// system calls or libraries.
//
//   struct { uint64_t status, length; }
//   holtrace_c_check(const uint8_t *file, uint64_t size,
//                    void *work, uint64_t worksize,
//                    uint8_t *out, uint64_t outsize, uint64_t flags);
//
// It follows the procedure call standard. x0 is the status and x1 the number
// of bytes written to out:
//
//   0  the file is valid; out has the names of the theorems and the counts
//   1  refused; out has the line and the reason
//   2  bad arguments; nothing was written
//
// work must have WORK_SIZE bytes and start at a multiple of 4096, see layout.h.
// Its contents do not matter. The three areas must not overlap. file must end
// below 2^56, and work below 2^63. out needs 256 bytes at least. If it is too
// small for the output, the file is refused. Bit 0 of flags also asks for all
// axioms, definitions and named theorems as terms.
//
// Every jump table is in .text: 256 signed 32-bit words, each the address of a
// handler minus the address of the table. See the macro JUMP in defs.h.
//
// kernel.S  terms, types, substitution, sets of hypotheses
// eval.S    expressions and the rules of inference
// lemma.S   theorems as rules, rule table
// print.S   output
// This file has the start of the function and the lines of the file.

#include "defs.h"
#include "layout.h"

// Limits. Reaching one is an error. layout.h has room for them.
#define MAXNODES  (1 << 30)
#define MAXTYPES  (1 << 24)
#define MAXARGS   (1 << 30)
#define MAXNAMES  (1 << 26)
#define MAXHSETS  (1 << 30)
#define MAXHEL    0xffffffff
#define MAXMACROS (1 << 30)
#define PLANBYTES (1 << 35)
#define CELLBYTES (1 << 34)
#define FRAMEBYTES (1 << 34)
#define SCOPEBYTES (1 << 32)
#define STACKBYTES (1 << 34)
#define STACKSLACK (1 << 16)	// frames that need no check fit in here
#define MINOUT    256
#define AKSLOTS   (1 << 16)

#define NAME_EQ   1
#define NAME_AT   2
#define NAME_BOOL 3
#define NAME_FUN  4
#define NAME_IND  5
#define NAME_A    6
#define TYPE_BOOL 1

	.arch	armv8-a+crc
	.text

	.globl	holtrace_c_check
	.type	holtrace_c_check, %function
holtrace_c_check:
	LI	x9, WORK_SIZE
	cmp	x3, x9
	b.lo	1f
	tst	x2, #4095
	b.ne	1f
	cmp	x5, #MINOUT
	b.hs	2f
1:	mov	x0, #2
	mov	x1, #0
	ret
2:	LI	x9, O_GLOBALS
	add	x9, x2, x9
	mov	x10, #GLOBALBYTES
1:	sub	x10, x10, #16
	add	x11, x9, x10
	stp	xzr, xzr, [x11]
	cbnz	x10, 1b
	stp	x19, x20, [x9, #g_save]
	stp	x21, x22, [x9, #(g_save + 16)]
	stp	x23, x24, [x9, #(g_save + 32)]
	stp	x25, x26, [x9, #(g_save + 48)]
	stp	x27, x28, [x9, #(g_save + 64)]
	stp	x29, x30, [x9, #(g_save + 80)]
	mov	x10, sp
	str	x10, [x9, #(g_save + 96)]
	mov	G, x9
	mov	x9, #STACKBYTES
	add	x9, x2, x9
	mov	sp, x9
	add	SL, x2, #STACKSLACK
	stp	x4, xzr, [G, #g_out]
	str	x5, [G, #g_outsize]
	and	w6, w6, #1
	str	w6, [G, #g_print]
	str	x0, [G, #g_file]
	add	x9, x0, x1
	str	x9, [G, #g_end]
	mov	x9, #1
	str	x9, [G, #g_line]
	cbz	x1, err_header

	// tables
	.macro	AREA d, offset
	LI	\d, (\offset - O_GLOBALS)
	add	\d, G, \d
	.endm
	.macro	ARRAY where, offset
	AREA	x0, \offset
	str	x0, [G, #\where]
	.endm
	AREA	ND, O_NODES
	ARRAY	g_fst, O_FST
	ARRAY	g_names, O_NAMES
	ARRAY	g_args, O_ARGS
	ARRAY	g_ah, O_AH
	ARRAY	g_hel, O_HEL
	ARRAY	g_terms, O_TERMS
	ARRAY	g_tyrefs, O_TYREFS
	ARRAY	g_thms, O_THMS	// 4 words: theorem, plan
	str	x0, [G, #g_latest]
	ARRAY	g_tds, O_TDS
	ARRAY	g_thnames, O_THNAMES
	ARRAY	g_defs, O_DEFS
	ARRAY	g_axioms, O_AXIOMS
	ARRAY	g_macros, O_MACROS
	ARRAY	g_colors, O_COLORS
	ARRAY	g_plans, O_PLANS
	stp	xzr, xzr, [x0]		// offset 0 means no plan; getplan reads its key
	add	x1, x0, #64
	str	x1, [G, #g_plantop]
	mov	x1, #PLANBYTES
	add	x1, x0, x1
	str	x1, [G, #g_planend]
	ARRAY	g_trie, O_TRIE
	ARRAY	(g_out + 16), O_YNUM
	ARRAY	g_tout, O_TNUM
	AREA	x0, (O_EDGES + (1 << 16))
	str	x0, [G, #g_edges]
	mov	x4, x0
	mov	x5, #(1 << 16)
	bl	zero
	mov	x1, #((1 << 12) - 1)
	str	x1, [G, #(g_edges + 8)]
	ARRAY	g_cells, O_CELLS
	mov	x1, #CELLBYTES
	add	x1, x0, x1
	sub	x1, x1, #4096
	str	x1, [G, #g_cellend]
	ARRAY	g_chars, O_CHARS
	mov	x1, #(1 << 34)
	add	x1, x0, x1
	str	x1, [G, #g_charend]
	AREA	TY, O_TYPES
	AREA	HS, O_HSETS
	AREA	x0, O_FRAMES
	mov	FS, x0
	mov	x1, #FRAMEBYTES
	add	x1, x0, x1
	stp	x0, x1, [G, #g_fsbase]
	AREA	SC, O_SCOPES
	str	SC, [G, #g_scbase]
	mov	w1, #4
	str	w1, [G, #g_ntrie]

	AREA	HT, O_HT
	.macro	GROWING where, offset
	AREA	x0, (\offset + (1 << 19))
	mov	x4, x0
	mov	x5, #(1 << 19)
	bl	zero
	mov	x1, #((1 << 16) - 1)
	stp	x0, x1, [G, #\where]
	mov	x1, #(1 << 15)
	str	x1, [G, #(\where + W_LIM)]
	.endm
	mov	x4, HT			// more starts behind this
	mov	x5, #4096
	bl	zero
	GROWING	g_table2, O_TABLE2
	GROWING	g_reps, O_REPS
	GROWING	g_sets, O_SETS
	GROWING	g_plantab, O_PLANTAB
	// entry 0 of these tables is read, but no term, type, name or theorem has
	// this number; the set of hypotheses 0 is empty
	stp	xzr, xzr, [ND]
	stp	xzr, xzr, [ND, #16]
	stp	xzr, xzr, [TY]
	stp	xzr, xzr, [TY, #16]
	stp	xzr, xzr, [HS]
	ldr	x4, [G, #g_names]
	stp	xzr, xzr, [x4]
	stp	xzr, xzr, [x4, #16]
	ldr	x4, [G, #g_thms]
	stp	xzr, xzr, [x4]
	ldr	x4, [G, #g_trie]	// and the roots of the rule table
	mov	x5, #64
	bl	zero
	mov	NN, #1
	mov	ST, #0
	mov	INF, #0

	.macro	TABLE where, offset, hashes, shift, slots
	AREA	x0, (\offset + \slots * 4)
	mov	x4, x0
	mov	x5, #(\slots * 4)
	bl	zero
	add	x1, G, #\where
	mov	x2, #(\slots - 1)
	stp	x0, x2, [x1]
	mov	x2, #(\slots / 2)
	str	x2, [x1, #T_LIM]
	mov	x3, \hashes
	mov	x4, #\shift
	stp	x3, x4, [x1, #T_HASH]
	.endm
	ldr	x20, [G, #g_names]
	add	x20, x20, #A_HASH
	TABLE	g_tname, O_NAMETAB, x20, 5, (1 << 14)
	add	x20, TY, #Y_H
	TABLE	g_ttype, O_TYPETAB, x20, 5, (1 << 14)
	ldr	FS, [G, #g_fsbase]
	mov	w1, #1
	str	w1, [G, #g_nnames]
	str	w1, [G, #g_ntypes]
	str	w1, [G, #g_nhsets]

	// the names, types and constants that exist at the start
	adr	x20, s_names
3:	ldrb	w1, [x20], #1
	cbz	w1, 4f
	mov	x0, x20
	add	x20, x20, x1
	bl	intern
	b	3b
4:	ldr	FS, [G, #g_fsbase]
	ldr	x4, [G, #g_names]
	mov	w1, #1
	str	w1, [x4, #(NAME_BOOL * 32 + A_AR)]
	str	w1, [x4, #(NAME_IND * 32 + A_AR)]
	mov	w1, #3
	str	w1, [x4, #(NAME_FUN * 32 + A_AR)]
	mov	w0, #(2 * NAME_BOOL)
	mov	w1, #0
	bl	mktype
	mov	w0, #(2 * NAME_A + 1)
	mov	w1, #0
	bl	mktype
	mov	w10, w0			// A
	mov	w1, #TYPE_BOOL
	bl	mkfun
	mov	w11, w0			// A->bool
	mov	w1, w0
	mov	w0, w10
	bl	mkfun
	ldr	x4, [G, #g_names]
	str	w0, [x4, #(NAME_EQ * 32 + A_CTY)]
	mov	w0, w11
	mov	w1, w10
	bl	mkfun
	ldr	x4, [G, #g_names]
	str	w0, [x4, #(NAME_AT * 32 + A_CTY)]

	// first line
	ldr	P, [G, #g_file]
	ldr	x1, [G, #g_end]
5:	ldrb	w2, [x1, #-1]!		// last LF
	cmp	w2, #10
	b.eq	6f
	cmp	x1, P
	b.hi	5b
	b	err_lastline
6:	add	x1, x1, #1
	str	x1, [G, #g_lastlf]
	adr	x2, s_header
7:	ldrb	w4, [x2], #1
	cbz	w4, 8f
	ldrb	w3, [P], #1
	cmp	w3, w4
	b.ne	err_header
	b	7b
8:	NUM	w0
	str	w0, [G, #g_width]
	ldrb	w1, [P], #1
	cmp	w1, #10
	b.ne	err_header

	// does the file use recall?
	mov	x1, P
	ldr	x2, [G, #g_lastlf]
9:	cmp	x1, x2
	b.hs	11f
	ldrb	w3, [x1], #1
	cmp	w3, #'.'
	b.ne	9b
	mov	w3, #1
	str	w3, [G, #g_dot]
	mov	x1, #16			// circular list of recent results
	ldr	w2, [G, #g_width]
10:	cmp	x1, x2
	b.hs	12f
	lsl	x1, x1, #1
	b	10b
12:	sub	x2, x1, #1
	str	w2, [G, #g_logmask]
	ARRAY	g_log, O_LOG
	ARRAY	g_rk, O_RK
	ARRAY	g_rs, O_RS
	ARRAY	g_akeys, O_AKEYS
	ARRAY	g_akhead, O_AKHEAD
	mov	x4, x0
	mov	x5, #(AKSLOTS * 4)
	bl	zero
11:	bl	lines
	ldr	w0, [G, #g_nnamed]
	cbz	w0, err_noname
	b	report

s_header: .asciz "HOLTrace-c "
s_names: .byte	1
	.ascii	"="
	.byte	1
	.ascii	"@"
	.byte	4
	.ascii	"bool"
	.byte	3
	.ascii	"fun"
	.byte	3
	.ascii	"ind"
	.byte	1
	.ascii	"A"
	.byte	0
	.balign	4

// ----------------------------------------------------------------- lines

	.macro	NUMSP d			// number and one blank after it
	NUM	\d
	ldrb	w15, [P]
	cmp	w15, #32
	cinc	P, P, eq
	.endm

FUNC lines
	str	x30, [sp, #-16]!
line:	ldr	x1, [G, #g_line]
	add	x1, x1, #1
	str	x1, [G, #g_line]
	ldr	x2, [G, #g_lastlf]
	cmp	P, x2
	b.hs	1f
	ldrb	w9, [P], #1
	JUMP	jt_line
1:	ldr	x2, [G, #g_end]
	cmp	P, x2
	b.ne	err_lastline
	ldr	x30, [sp], #16
	ret

// The expression has to end here
finish:	ldrb	w9, [P], #1
	cmp	w9, #10
	b.ne	err_left
	ldr	x9, [G, #g_fsbase]
	cmp	FS, x9
	b.eq	line
	ldr	P, [FS, #-8]!
	b	finish

endline:
	ldrb	w9, [P], #1
	cmp	w9, #10
	b.eq	line
	b	err_left

// Read the name from P to the end of the line: w0 = name
FUNC name
	mov	x0, P
1:	ldrb	w2, [P], #1
	sub	w3, w2, #32
	cmp	w3, #94
	b.ls	1b
	cmp	w2, #10
	b.ne	err_char
	sub	x1, P, x0
	subs	x1, x1, #1
	b.eq	err_name
	lsr	x2, x1, #32
	cbnz	x2, err_name
	b	intern

// Read a number of a type, term or theorem: w0 = object
	.macro	REF count, array
	NUMSP	w0
	ldr	w1, [G, #\count]
	cmp	w0, w1
	b.hs	err_reference
	ldr	x1, [G, #\array]
	.endm

// w0 = type: give it the next number
addtype:
	ldr	w1, [G, #g_ntyrefs]
	add	w2, w1, #1
	cbz	w2, err_types
	str	w2, [G, #g_ntyrefs]
	ldr	x2, [G, #g_tyrefs]
	str	w0, [x2, x1, lsl #2]
	b	line

L97:	bl	name			// a
	mov	w1, #1
	orr	w0, w1, w0, lsl #1
	mov	w1, #0
	bl	mktype
	b	addtype

L98:	NUMSP	w10			// b
	ldr	x11, [G, #g_nargs]
	add	x12, x11, x10
	mov	x13, #MAXARGS
	cmp	x12, x13
	b.hs	err_types
	ldr	x12, [G, #g_args]
	add	x12, x12, x11, lsl #2	// arguments behind those in use
	mov	x13, #0
1:	cmp	x13, x10
	b.hs	2f
	REF	g_ntyrefs, g_tyrefs
	ldr	w0, [x1, x0, lsl #2]
	str	w0, [x12, x13, lsl #2]
	add	x13, x13, #1
	b	1b
2:	bl	name
	ldr	x1, [G, #g_names]
	add	x1, x1, x0, lsl #5
	ldr	w1, [x1, #A_AR]
	add	x2, x10, #1
	cmp	x1, x2
	b.ne	err_arity
	lsl	w0, w0, #1
	mov	w1, w10
	mov	x2, x12
	bl	mktype
	b	addtype

L99:	REF	g_ntyrefs, g_tyrefs	// c
	ldr	w10, [x1, x0, lsl #2]
	bl	name
	mov	w11, w0
	ldr	x1, [G, #g_names]
	add	x1, x1, x0, lsl #5
	ldr	w0, [x1, #A_CTY]
	cbz	w0, err_const
	FRESH	w14
	mov	w1, w10
	bl	tymatch
	mov	w0, w11
	mov	w1, w10
	mov	w2, #CONST
	bl	mkleaf
	bl	addterm
	b	line

L100:	REF	g_ntyrefs, g_tyrefs	// d
	ldr	w10, [x1, x0, lsl #2]
	bl	name
	mov	w1, w10
	bl	mkvar
	bl	addterm
	b	line

// w0 = general type, w1 = type: the second has to be an instance. Type
// variables of w0 with stamp w14 have their value in Y_M.
FUNC tymatch
	add	x2, TY, x0, lsl #5
	add	x3, TY, x1, lsl #5
	ldp	w4, w6, [x2, #Y_NAME]
	ldp	w5, w7, [x3, #Y_NAME]
	tbnz	w4, #0, 1f
	cmp	w4, w5
	b.ne	err_const
	bic	w6, w6, #(3 << YF_FUN)
	bic	w7, w7, #(3 << YF_FUN)
	cmp	w6, w7
	b.ne	err_const
	cbz	w6, 3f
	add	x4, x2, #Y_A0
	add	x5, x3, #Y_A0
	cmp	w6, #2
	b.ls	2f
	ldr	x7, [G, #g_args]
	ldr	w4, [x4]
	ldr	w5, [x5]
	add	x4, x7, x4, lsl #2
	add	x5, x7, x5, lsl #2
2:	DEPTH
	stp	x30, x6, [sp, #-32]!
	stp	x4, x5, [sp, #16]
4:	ldp	x4, x5, [sp, #16]
	ldr	w0, [x4], #4
	ldr	w1, [x5], #4
	stp	x4, x5, [sp, #16]
	bl	tymatch
	ldr	w6, [sp, #8]
	subs	w6, w6, #1
	str	w6, [sp, #8]
	b.ne	4b
	ldr	x30, [sp], #32
3:	ret
1:	ldp	w5, w6, [x2, #Y_ST]
	cmp	w5, w14
	b.eq	5f
	stp	w14, w1, [x2, #Y_ST]
	ret
5:	cmp	w6, w1
	b.ne	err_const
	ret

// w0 = type: append its type variables to the list x10 with length w11.
// Types with stamp w14 are done.
FUNC typevars
	add	x1, TY, x0, lsl #5
	ldp	w2, w3, [x1, #Y_NAME]
	tbz	w3, #YF_TV, 9f
	ldr	w4, [x1, #Y_ST]
	cmp	w4, w14
	b.eq	9f
	str	w14, [x1, #Y_ST]
	tbz	w2, #0, 1f
	tbnz	w11, #24, err_types
	str	w0, [x10, x11, lsl #2]
	add	w11, w11, #1
9:	ret
1:	bic	w3, w3, #(3 << YF_FUN)
	add	x4, x1, #Y_A0
	cmp	w3, #2
	b.ls	2f
	ldr	w4, [x4]
	ldr	x5, [G, #g_args]
	add	x4, x5, x4, lsl #2
2:	DEPTH
	stp	x30, x4, [sp, #-32]!
	str	w3, [sp, #16]
3:	ldr	x4, [sp, #8]
	ldr	w0, [x4], #4
	str	x4, [sp, #8]
	bl	typevars
	ldr	w3, [sp, #16]
	subs	w3, w3, #1
	str	w3, [sp, #16]
	b.ne	3b
	ldr	x30, [sp], #32
	ret

// The same for all types in the term w0. Terms with stamp w13 are done.
FUNC termtypevars
	NODE	x1, x0
	ldr	w2, [x1, #N_T]
	tbz	w2, #(KSH + 4), 9b
	ldr	w3, [x1, #N_ST]
	cmp	w3, w13
	b.eq	9b
	str	w13, [x1, #N_ST]
	ubfx	w3, w2, #KSH, #3
	cmp	w3, #ABS
	b.ls	1f
	and	w0, w2, #0xffffff
	b	typevars
1:	ldp	w0, w3, [x1]
	DEPTH
	stp	x30, x3, [sp, #-16]!
	bl	termtypevars
	ldp	x30, x0, [sp], #16
	b	termtypevars

L88:	REF	g_nterms, g_terms	// X
	ldr	w0, [x1, x0, lsl #2]
	NODE	x1, x0
	ldr	w2, [x1, #N_T]
	and	w3, w2, #0xffffff
	cmp	w3, #TYPE_BOOL
	b.ne	err_axiom
	tbnz	w2, #31, 1f		// counted before
	orr	w2, w2, #(1 << 31)
	str	w2, [x1, #N_T]
	ldr	w2, [G, #g_naxioms]
	ldr	x3, [G, #g_axioms]
	str	w0, [x3, x2, lsl #2]
	adds	w2, w2, #1
	b.cs	err_lines
	str	w2, [G, #g_naxioms]
1:	bl	norm
	mov	w2, #0
2:	add	INF, INF, #1
	bl	addthm
	b	endline

L68:	NUMSP	w0			// D
	ldr	w1, [G, #g_ntds]
	cmp	w0, w1
	b.hs	err_reference
	ldr	x1, [G, #g_tds]
	add	x1, x1, x0, lsl #5
	ldp	w0, w1, [x1, #24]
	mov	w2, #0
	b	2b

L67:	REF	g_nterms, g_terms	// C
	ldr	w0, [x1, x0, lsl #2]
	bl	norm
	cbz	w1, err_def
	mov	w10, w0			// v
	mov	w11, w1			// t
	bl	name
	mov	w12, w0
	NODE	x1, x10
	ldp	w2, w3, [x1]		// name, type
	ldrb	w4, [x1, #N_KF]
	and	w4, w4, #7
	cmp	w4, #VAR
	ccmp	w2, w0, #0, eq
	b.ne	err_def
	ldr	x4, [G, #g_names]
	add	x4, x4, x0, lsl #5
	ldr	w5, [x4, #A_CTY]
	cbnz	w5, err_defname
	NODE	x5, x11
	ldr	x5, [x5, #N_BL]
	cbnz	x5, err_def
	stp	w11, w12, [sp, #-16]!
	str	w3, [sp, #8]
	bl	freshlist
	ldr	w0, [sp, #8]
	bl	typevars
	str	w11, [sp, #12]
	ldr	w0, [sp]
	bl	termtypevars
	ldr	w1, [sp, #12]
	cmp	w1, w11
	b.ne	err_deftype
	ldp	w10, w11, [sp]		// t, name
	ldr	w12, [sp, #8]
	add	sp, sp, #16
	ldr	x4, [G, #g_names]
	add	x4, x4, x11, lsl #5
	str	w12, [x4, #A_CTY]
	mov	w0, w11
	mov	w1, w12
	mov	w2, #CONST
	bl	mkleaf
	mov	w1, w10
	mov	w2, #0
	ldr	w3, [G, #g_ndefs]
	ldr	x4, [G, #g_defs]
	add	x4, x4, x3, lsl #4
	stp	w0, w1, [x4]
	str	w11, [x4, #12]
	adds	w3, w3, #1
	b.cs	err_lines
	str	w3, [G, #g_ndefs]
	add	INF, INF, #1
	bl	addthm
	b	line

// Start a list of type variables for typevars, in free space
freshlist:
	ldr	x10, [G, #g_args]
	ldr	x11, [G, #g_nargs]
	add	x10, x10, x11, lsl #2
	mov	w11, #0
	FRESH	w14
	FRESH	w13
	ret

L47:	REF	g_nthms, g_thms		// /
	add	x10, x1, x0, lsl #4
	bl	name
	ldr	x1, [G, #g_names]
	add	x1, x1, x0, lsl #5
	ldrb	w2, [x1, #A_THM]
	cbnz	w2, err_thmname
	mov	w2, #1
	strb	w2, [x1, #A_THM]
	ldp	w1, w2, [x10]
	ldr	w3, [x10, #8]
	ldr	w4, [G, #g_nnamed]
	ldr	x5, [G, #g_thnames]
	add	x5, x5, x4, lsl #4
	stp	w1, w2, [x5]
	stp	w3, w0, [x5, #8]
	adds	w4, w4, #1
	b.cs	err_lines
	str	w4, [G, #g_nnamed]
	b	line

// A. Frame: 8 type, 12 P, 16 theorem, 32 names, 44 their type variables,
// 48 type operator applied, 52 ABS, 56 REP, 60 variable a, 64 variable r,
// 68 theorem 1, 76 theorem 2
L65:	sub	sp, sp, #96
	REF	g_ntyrefs, g_tyrefs
	ldr	w10, [x1, x0, lsl #2]
	REF	g_nterms, g_terms
	ldr	w11, [x1, x0, lsl #2]
	stp	w10, w11, [sp, #8]
	REF	g_nthms, g_thms
	add	x1, x1, x0, lsl #4
	ldp	w0, w2, [x1]
	ldr	w3, [x1, #8]
	cbnz	w3, err_tydef		// no hypotheses
	mov	w1, w2
	bl	termof
	NODE	x1, x0			// P w
	ldr	w2, [x1, #N_T]
	tst	w2, #(7 << KSH)
	b.ne	err_tydef
	ldp	w2, w3, [x1]
	ldp	w10, w11, [sp, #8]
	cmp	w2, w11
	b.ne	err_tydef
	NODE	x3, x3
	ldr	w3, [x3, #N_T]
	and	w3, w3, #0xffffff
	cmp	w3, w10
	b.ne	err_tydef
	NODE	x3, x11
	ldr	x3, [x3, #N_BL]
	cbnz	x3, err_tydef
	ldrb	w1, [P], #1
	cmp	w1, #']'
	b.ne	err_tydef
	bl	subname
	str	w0, [sp, #32]
	bl	subname
	str	w0, [sp, #36]
	bl	subname
	str	w0, [sp, #40]
	// type variables of P, sorted by name
	bl	freshlist
	ldr	w0, [sp, #12]
	bl	termtypevars
	str	x10, [sp, #80]
	str	w11, [sp, #44]
	mov	w12, #0
1:	cmp	w12, w11
	b.hs	5f
	mov	w13, w12
	add	w14, w12, #1
2:	cmp	w14, w11		// smallest of the others
	b.hs	4f
	ldr	w0, [x10, x14, lsl #2]
	ldr	w1, [x10, x13, lsl #2]
	add	x0, TY, x0, lsl #5
	add	x1, TY, x1, lsl #5
	ldr	w0, [x0]
	ldr	w1, [x1]
	lsr	w0, w0, #1
	lsr	w1, w1, #1
	bl	cname
	tbz	w0, #31, 3f
	mov	w13, w14
3:	add	w14, w14, #1
	b	2b
4:	ldr	w0, [x10, x12, lsl #2]
	ldr	w1, [x10, x13, lsl #2]
	str	w1, [x10, x12, lsl #2]
	str	w0, [x10, x13, lsl #2]
	bl	subname
	ldr	w1, [x10, x12, lsl #2]
	add	x1, TY, x1, lsl #5
	ldr	w1, [x1]
	cmp	w0, w1, lsr #1
	b.ne	err_tydef
	add	w12, w12, #1
	b	1b
5:	ldrb	w1, [P], #1
	cmp	w1, #10
	b.ne	err_tydef
	ldp	w0, w1, [sp, #32]
	ldr	w2, [sp, #40]
	ldr	x4, [G, #g_names]
	add	x5, x4, x0, lsl #5
	add	x6, x4, x1, lsl #5
	add	x7, x4, x2, lsl #5
	ldr	w8, [x5, #A_AR]
	cbnz	w8, err_defname
	ldr	w8, [x6, #A_CTY]
	cbnz	w8, err_defname
	ldr	w8, [x7, #A_CTY]
	cbnz	w8, err_defname
	cmp	w1, w2
	b.eq	err_defname
	add	w8, w11, #1
	str	w8, [x5, #A_AR]
	lsl	w0, w0, #1
	mov	w1, w11
	mov	x2, x10
	bl	mktype
	str	w0, [sp, #48]
	mov	w1, w0
	ldr	w0, [sp, #8]
	bl	mkfun			// ty -> T
	mov	w1, w0
	ldr	w0, [sp, #36]
	ldr	x4, [G, #g_names]
	add	x4, x4, x0, lsl #5
	str	w1, [x4, #A_CTY]
	mov	w2, #CONST
	bl	mkleaf
	str	w0, [sp, #52]
	ldr	w0, [sp, #48]
	ldr	w1, [sp, #8]
	bl	mkfun			// T -> ty
	mov	w1, w0
	ldr	w0, [sp, #40]
	ldr	x4, [G, #g_names]
	add	x4, x4, x0, lsl #5
	str	w1, [x4, #A_CTY]
	mov	w2, #CONST
	bl	mkleaf
	str	w0, [sp, #56]
	adr	x0, s_a
	mov	w1, #1
	bl	intern
	ldr	w1, [sp, #48]
	bl	mkvar
	str	w0, [sp, #60]
	adr	x0, s_r
	mov	w1, #1
	bl	intern
	ldr	w1, [sp, #8]
	bl	mkvar
	str	w0, [sp, #64]
	ldr	w0, [sp, #56]		// ABS (REP a) = a
	ldr	w1, [sp, #60]
	bl	mkcomb
	mov	w1, w0
	ldr	w0, [sp, #52]
	bl	mkcomb
	ldr	w1, [sp, #60]
	stp	w0, w1, [sp, #68]
	ldr	w0, [sp, #52]		// P r = (REP (ABS r) = r)
	ldr	w1, [sp, #64]
	bl	mkcomb
	mov	w1, w0
	ldr	w0, [sp, #56]
	bl	mkcomb
	ldr	w1, [sp, #64]
	bl	mkeq
	str	w0, [sp, #80]
	ldr	w0, [sp, #12]
	ldr	w1, [sp, #64]
	bl	mkcomb
	ldr	w4, [sp, #80]
	ldr	w5, [G, #g_ntds]	// names, theorems
	tbnz	w5, #31, err_lines
	ldr	x6, [G, #g_tds]
	add	x6, x6, x5, lsl #5
	add	w5, w5, #1
	str	w5, [G, #g_ntds]
	stp	w0, w4, [x6, #24]
	ldp	w1, w2, [sp, #32]
	ldr	w3, [sp, #40]
	stp	w1, w2, [x6]
	str	w3, [x6, #8]
	ldp	w0, w1, [sp, #68]
	stp	w0, w1, [x6, #16]
	add	sp, sp, #96
	mov	w2, #0
	add	INF, INF, #1
	bl	addthm
	b	line
s_a:	.ascii	"a"
s_r:	.ascii	"r"
	.balign	4

// Read a name that ends with ]: w0 = name. Keeps x10 to x17.
FUNC subname
	mov	x0, P
1:	ldrb	w2, [P], #1
	cmp	w2, #']'
	b.eq	2f
	sub	w3, w2, #32
	cmp	w3, #94
	b.ls	1b
	b	err_tydef
2:	sub	x1, P, x0
	sub	x1, x1, #1
	lsr	x2, x1, #32
	cbnz	x2, err_name
	b	intern

L58:	bl	tm			// :
	bl	addterm
	b	finish

L61:	mov	w0, #GANY		// =
	bl	ev
	bl	addthm
	b	finish

L78:	ldr	w0, [G, #(g_digits + 8)]	// N
	cbnz	w0, err_twice
	bl	tm
	str	w0, [sp, #-16]!
	bl	tm
	str	w0, [sp, #4]
	bl	tm
	ldp	w1, w2, [sp], #16
	add	x3, G, #g_digits
	stp	w1, w2, [x3]
	str	w0, [x3, #8]
	b	finish

L77:	ldrb	w0, [P], #1		// M
	cmp	w0, #'#'
	b.ne	err_implication
	NUM	w0
	ldr	w1, [G, #g_nthms]
	cmp	w0, w1
	b.hs	err_reference
	ldr	w1, [G, #g_mp]
	cbnz	w1, err_twice
	bl	theorem			// [p] |- (p OP q) = q
	cbz	w1, err_implication
	NODE	x3, x0
	ldr	w4, [x3, #N_T]
	tst	w4, #(7 << KSH)
	b.ne	err_implication
	ldp	w5, w6, [x3]
	cmp	w6, w1
	b.ne	err_implication
	NODE	x5, x5
	ldr	w4, [x5, #N_T]
	tst	w4, #(7 << KSH)
	b.ne	err_implication
	ldp	w7, w8, [x5]		// OP, p
	cmp	w8, w1
	b.eq	err_implication
	NODE	x3, x7
	NODE	x4, x8
	NODE	x5, x1
	ldrb	w3, [x3, #N_KF]
	ldrb	w4, [x4, #N_KF]
	ldrb	w5, [x5, #N_KF]
	and	w3, w3, #7
	and	w4, w4, #7
	and	w5, w5, #7
	cmp	w3, #CONST
	ccmp	w4, #VAR, #0, eq
	ccmp	w5, #VAR, #0, eq
	b.ne	err_implication
	add	x2, HS, x2, lsl #4
	ldp	w3, w4, [x2]
	and	w4, w4, #0xffffff
	cmp	w4, #1
	b.ne	err_implication
	ldr	x5, [G, #g_hel]
	ldr	w3, [x5, x3, lsl #2]
	cmp	w3, w8
	b.ne	err_implication
	str	w7, [G, #g_mp]
	b	endline

// !: check the symbols and note a reference to this or a later macro
L33:	ldr	w10, [G, #g_nmacros]
	mov	w1, #MAXMACROS
	cmp	w10, w1
	b.hs	err_deep
	mov	x13, P
	add	w1, w10, #1
	str	w1, [G, #g_nmacros]
	adr	x11, classes
1:	ldrb	w12, [P], #1
	ldrb	w1, [x11, x12]
	cbz	w1, 2f
	cmp	w1, #1
	b.eq	1b
	NUM	w0
	cmp	w12, #'Y'
	b.eq	3f
	cmp	w12, #'!'
	b.ne	1b
	cmp	w0, w10
	b.lo	1b
	mov	w1, #1
	str	w1, [G, #g_forward]
	b	1b
3:	lsr	w1, w0, #30
	cbnz	w1, err_big
	b	1b
2:	cmp	w12, #10
	b.ne	err_symbol
	// A table entry is the text itself if it has at most 8 bytes, with the
	// end of the line. Else it is 256 * its address.
	ldr	x1, [G, #g_colors]
	str	wzr, [x1, x10, lsl #2]
	ldr	x1, [G, #g_macros]
	add	x1, x1, x10, lsl #3
	lsl	x2, x13, #8
	str	x2, [x1]
	sub	x2, P, x13
	cmp	x2, #8
	b.hi	line
4:	sub	x2, x2, #1
	ldrb	w3, [x13, x2]
	strb	w3, [x1, x2]
	cbnz	x2, 4b
	b	line

// Fail if a macro reaches itself. References to missing macros are no error
// here. Only needed if a body refers to its own or a later macro.
FUNC checkmacros
	ldr	w0, [G, #g_checked]
	ldr	w1, [G, #g_nmacros]
	cmp	w0, w1
	b.eq	9f
	str	w1, [G, #g_checked]
	stp	x30, xzr, [sp, #-16]!
	ldr	w10, [G, #g_color]	// w10: visited, w10 + 1: done
	add	w10, w10, #2
	cbz	w10, err_stamps
	str	w10, [G, #g_color]
	ldr	x11, [G, #g_colors]
	ldr	x12, [G, #g_macros]
	mov	w13, w1
	adr	x4, classes
1:	ldr	w0, [sp, #8]
	cmp	w0, w13
	b.hs	2f
	add	w1, w0, #1
	str	w1, [sp, #8]
	bl	visit
	b	1b
2:	ldr	x30, [sp], #16
9:	ret
visit:	ldr	w1, [x11, x0, lsl #2]
	add	w2, w10, #1
	cmp	w1, w2
	b.eq	9b
	cmp	w1, w10
	b.eq	err_cycle
	str	w10, [x11, x0, lsl #2]
	DEPTH
	stp	x30, x0, [sp, #-32]!
	mov	x5, x12
	BODY	x3, x0, x5, x1
3:	ldrb	w1, [x3], #1
	cmp	w1, #10
	b.eq	4f
	cmp	w1, #'!'
	b.ne	3b
	mov	x5, P
	mov	P, x3
	NUM	w0
	mov	x3, P
	mov	P, x5
	cmp	w0, w13
	b.hs	3b
	str	x3, [sp, #16]
	bl	visit
	ldr	x3, [sp, #16]
	b	3b
4:	ldp	x30, x0, [sp], #32
	add	w2, w10, #1
	str	w2, [x11, x0, lsl #2]
	ret

#include "kernel.S"
#include "eval.S"
#include "lemma.S"
#include "print.S"

// ---------------------------------------------------------------- tables

	.balign	64
digits:					// value of a digit, else 255
	.set	i, 0
	.rept	256
	.if	i >= '0' && i <= '9'
	.byte	i - '0'
	.elseif	i >= 'A' && i <= 'V'
	.byte	i - 'A' + 10
	.else
	.byte	255
	.endif
	.set	i, i + 1
	.endr
classes:				// 1: symbol, 2: symbol with a number
	.set	i, 0
	.rept	256
	.set	c, 0
	.if	i == '.' || i == '_' || i == 'r' || i == 'u' || i == 'b'
	.set	c, 1
	.endif
	.if	i == 'e' || i == 'f' || i == 'v' || i == 'w' || i == 'p'
	.set	c, 1
	.endif
	.if	i == 'q' || i == 'z' || i == 'y' || i == 'h' || i == 'g'
	.set	c, 1
	.endif
	.if	i == 'x' || i == 'm' || i == 'n' || i == '*' || i == 59
	.set	c, 1
	.endif
	.if	i == 44 || i == '@' || i == 92 || i == '?'
	.set	c, 1
	.endif
	.if	i == 35 || i == '-' || i == 's' || i == 'o' || i == 't'
	.set	c, 2
	.endif
	.if	i == 'a' || i == 'i' || i == 'j' || i == 'k' || i == 'l'
	.set	c, 2
	.endif
	.if	i == '{' || i == '}' || i == '[' || i == ']' || i == '%'
	.set	c, 2
	.endif
	.if	i == '~' || i == '$' || i == '&' || i == '!' || i == 'X'
	.set	c, 2
	.endif
	.if	i == 'Y'
	.set	c, 2
	.endif
	.byte	c
	.set	i, i + 1
	.endr

	// For each byte, the distance of the handler of this symbol from the start
	// of the table, as a signed word
	.altmacro
	.macro	ENTRY name, pre, n, else
	.ifdef	\pre\n
	.word	\pre\n - \name
	.else
	.word	\else - \name
	.endif
	.endm
	.macro	JUMPS name, pre, else
	.balign	64
\name:
	.set	i, 0
	.rept	256
	ENTRY	\name, \pre, %i, \else
	.set	i, i + 1
	.endr
	.endm
	JUMPS	jt_proof, E, err_symbol
	JUMPS	jt_term, T, err_symbol
	JUMPS	jt_lemma, S, err_symbol
	JUMPS	jt_line, L, err_kind
	.noaltmacro
	.size	holtrace_c_check, . - holtrace_c_check

	.section .note.GNU-stack, "", %progbits
