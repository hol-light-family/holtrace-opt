// holtrace_1_check: check a HOLTrace 1 file. AArch64, one function without
// system calls or libraries.
//
// kernel.S  terms, types, substitution, sets of hypotheses
// rules.S   the rules of inference and claims
// print.S   output
// This file has the entry, the lines of the file and the declarations.

#include "defs.h"
#include "layout.h"

#define NAME_EQ   1
#define NAME_AT   2
#define NAME_BOOL 3
#define NAME_FUN  4
#define NAME_IND  5
#define NAME_A    6
#define TYPE_BOOL 1

	.arch	armv8-a+crc
	.text

//   struct { uint64_t status, length; }
//   holtrace_1_check(const uint8_t *file, uint64_t size,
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
// The jump table jt_line is in .text: 256 signed 32-bit words, each the address
// of a handler minus the address of the table.
	.globl	holtrace_1_check
	.type	holtrace_1_check, %function
	.balign	64
holtrace_1_check:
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
	add	x5, x4, x5
	stp	x4, x5, [G, #g_out]
	str	x4, [G, #g_outbuf]
	and	w6, w6, #1
	str	w6, [G, #g_print]
	mov	P, x0
	add	x1, x0, x1
	str	x0, [G, #g_file]
	str	x0, [G, #g_lstart]
	str	x1, [G, #g_end]
	mov	x9, #STACKBYTES
	add	x9, x2, x9
	mov	sp, x9
	add	SL, x2, #STACKSLACK

	.macro	AREA d, offset
	LI	\d, (\offset - O_GLOBALS)
	add	\d, G, \d
	.endm
	.macro	ARRAY where, offset
	AREA	x0, \offset
	str	x0, [G, #\where]
	.endm
	AREA	ND, O_NODES
	AREA	HT, O_HT
	AREA	TY, O_TYPES
	AREA	HS, O_HSETS
	ARRAY	g_fst, O_FST
	ARRAY	g_names, O_NAMES
	ARRAY	g_args, O_ARGS
	ARRAY	g_hel, O_HEL
	ARRAY	g_vals, O_VALS
	ARRAY	g_vars, O_VARS
	ARRAY	g_tds, O_TDS
	ARRAY	g_thnames, O_THNAMES
	ARRAY	g_defs, O_DEFS
	ARRAY	g_axioms, O_AXIOMS
	ARRAY	g_yout, O_YNUM
	ARRAY	g_tout, O_TNUM
	ARRAY	g_chars, O_CHARS
	mov	x1, #CHARBYTES
	add	x1, x0, x1
	str	x1, [G, #g_charend]
	ARRAY	g_tyrefs, O_TYREFS
	str	x0, [G, #g_tyend]
	mov	x1, #(MAXTYREFS * 4)
	add	x1, x0, x1
	str	x1, [G, #g_tylim]
	AREA	TM, O_TERMS
	mov	TE, TM
	mov	x1, #(MAXTERMS * 4)
	add	x1, TM, x1
	str	x1, [G, #g_telim]
	ARRAY	g_thms, O_THMS
	mov	HE, x0
	mov	x1, #(MAXTHMS * 16)
	add	x1, x0, x1
	str	x1, [G, #g_thlim]

	// hash tables
	.macro	GROWING where, table
	AREA	x0, \table
	add	x0, x0, #GROWTAB
	mov	x4, x0
	mov	x5, #GROWTAB
	bl	zero
	mov	x1, #(GROWTAB / 8 - 1)
	stp	x0, x1, [G, #\where]
	mov	x1, #(GROWTAB / 16)
	str	x1, [G, #(\where + W_LIM)]
	.endm
	.macro	SMALL where, table, records, hash
	AREA	x0, \table
	add	x0, x0, #SMALLTAB
	mov	x4, x0
	mov	x5, #SMALLTAB
	bl	zero
	mov	x1, #(SMALLTAB / 4 - 1)
	stp	x0, x1, [G, #\where]
	mov	x1, #(SMALLTAB / 8)
	str	x1, [G, #(\where + T_LIM)]
	add	x0, \records, #\hash
	mov	x1, #5
	stp	x0, x1, [G, #(\where + T_HASH)]
	.endm
	mov	x4, HT			// more starts behind this
	mov	x5, #4096
	bl	zero
	// entry 0 of these tables is read, but no term, type or name has this
	// number; the set of hypotheses 0 is empty
	stp	xzr, xzr, [ND]
	stp	xzr, xzr, [ND, #16]
	stp	xzr, xzr, [TY]
	stp	xzr, xzr, [TY, #16]
	stp	xzr, xzr, [HS]
	ldr	x4, [G, #g_names]
	stp	xzr, xzr, [x4]
	stp	xzr, xzr, [x4, #16]
	GROWING	g_table2, O_TABLE2
	GROWING	g_sets, O_SETS
	ldr	x10, [G, #g_names]
	SMALL	g_tname, O_NAMETAB, x10, A_HASH
	SMALL	g_ttype, O_TYPETAB, TY, Y_H
	mov	NN, #1
	mov	ST, #0
	mov	w1, #1
	str	w1, [G, #g_nnames]
	str	w1, [G, #g_ntypes]
	str	w1, [G, #g_nhsets]

	// the names, types and constants that exist at the start
	adr	x10, s_names
3:	ldrb	w1, [x10], #1
	cbz	w1, 4f
	mov	x0, x10
	add	x10, x10, x1
	bl	intern
	b	3b
4:	ldr	x4, [G, #g_names]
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
	ldr	x1, [G, #g_end]
5:	cmp	x1, P			// last LF
	b.ls	err_header
	ldrb	w2, [x1, #-1]!
	cmp	w2, #10
	b.ne	5b
	add	x1, x1, #1
	str	x1, [G, #g_lastlf]
	adr	x2, s_header
6:	ldrb	w4, [x2], #1
	cbz	w4, 7f
	ldrb	w3, [P], #1		// ends at the LF at the latest
	cmp	w3, w4
	b.ne	err_header
	b	6b
7:	str	xzr, [G, #g_thstep]
	ldrb	w3, [P], #1
	cmp	w3, #10
	b.eq	line
	mov	x3, #16			// each inference is a theorem to refer to
	str	x3, [G, #g_thstep]
	sub	P, P, #1
	adr	x2, s_noclaims
8:	ldrb	w4, [x2], #1
	cbz	w4, line
	ldrb	w3, [P], #1
	cmp	w3, w4
	b.ne	err_header
	b	8b

s_header: .asciz "HOLTrace 1"
s_noclaims: .asciz " noclaims\n"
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

// Return to the caller: x0 = status, and x1 = length of the output
exit:	ldr	x1, [G, #g_out]
	ldr	x2, [G, #g_outbuf]
	sub	x1, x1, x2
leave:	mov	x9, G			// the same with x1 set
	ldr	x10, [x9, #(g_save + 96)]
	mov	sp, x10
	ldp	x29, x30, [x9, #(g_save + 80)]
	ldp	x27, x28, [x9, #(g_save + 64)]
	ldp	x25, x26, [x9, #(g_save + 48)]
	ldp	x23, x24, [x9, #(g_save + 32)]
	ldp	x21, x22, [x9, #(g_save + 16)]
	ldp	x19, x20, [x9, #g_save]
	ret

// ----------------------------------------------------------------- lines
//
// A handler for each kind of line is entered with P behind the first
// character. Its label is L and the code of this character. It reads the
// rest and continues at line. Nothing is on the stack between lines, so a
// handler need not save x30.

	.balign	64
line:	ldr	x2, [G, #g_lastlf]
	str	P, [G, #g_lstart]
	cmp	P, x2
	b.hs	1f
	ldrb	w9, [P], #1
	adr	x10, jt_line
	ldrsw	x9, [x10, x9, lsl #2]
	add	x10, x10, x9
	br	x10
1:	ldr	x2, [G, #g_end]
	cmp	P, x2
	b.ne	err_lastline
	ldr	w0, [G, #g_nnamed]
	cbz	w0, err_noname
	b	report

// Read the digits of a number: x16 has the value so far. Ends behind a
// blank after it. Changes x14 to x17; x17 = digits.
	.macro	DIGITS
	.rept	2			// with the first one, at most 15 bits
	ldrb	w15, [P], #1
	ldrb	w14, [x17, x15]
	cmp	w14, #32
	b.hs	772f
	add	x16, x14, x16, lsl #5
	.endr
771:	ldrb	w15, [P], #1
	ldrb	w14, [x17, x15]
	cmp	w14, #32
	b.hs	772f
	add	x16, x14, x16, lsl #5
	lsr	x14, x16, #32
	cbz	x14, 771b
	b	err_big
772:	cmp	w15, #' '
	b.eq	773f
	sub	P, P, #1
773:
	.endm

// Read a reference: \d = address of the entry. The table starts at \start
// and ends at \end, with entries of 2^\sh bytes. Changes x14 to x17.
	.macro	REF d, start, end, sh
	ldrb	w15, [P], #1
	adr	x17, digits
	ldrb	w16, [x17, x15]
	subs	w14, w16, #32
	b.hs	774f
776:	DIGITS
	add	\d, \start, x16, lsl #\sh
	cmp	\d, \end
	b.hs	err_reference
	b	777f
774:	cmp	w14, #10		// one of !@#$%^&*() for 1 to 10
	b.hi	775f
778:	sub	\d, \end, x14, lsl #\sh
	cmp	\d, \start		// signed: \d can be negative
	b.lt	err_reference
	b	777f
775:	mov	w16, #0
	cmp	w15, #' '
	b.eq	773b			// a blank alone is 0
	cmp	w15, #'-'
	b.ne	err_number
	bl	number			// - and a number, not 0
	mov	w14, w16
	cbnz	w14, 778b
	b	err_reference
777:
	.endm

// x16 = number at P; also skips a blank after it
FUNC number
	adr	x17, digits
	ldrb	w15, [P], #1
	ldrb	w16, [x17, x15]
	cmp	w16, #32
	b.hs	1f
	DIGITS
2:	ret
1:	mov	w16, #0
	cmp	w15, #' '
	b.eq	2b
	b	err_number

	.macro	TERM d			// \d = address of the entry of a term
	REF	\d, TM, TE, 2
	.endm
	.macro	THEOREM d, t		// \t is changed
	ldr	\t, [G, #g_thms]
	REF	\d, \t, HE, 4
	.endm
	.macro	TYPE d, t, u		// \t and \u are changed
	ldp	\t, \u, [G, #g_tyrefs]
	REF	\d, \t, \u, 2
	.endm
	.macro	EOL
	ldrb	w9, [P], #1
	cmp	w9, #10
	b.ne	err_left
	.endm

// w0 = term: give it the next number
	.macro	ADDTERM
	ldr	x1, [G, #g_telim]
	cmp	TE, x1
	b.hs	err_terms
	str	w0, [TE], #4
	b	line
	.endm

L59:					// ; and , start a comment
L44:	ldrb	w2, [P], #1
	sub	w3, w2, #32
	cmp	w3, #94
	b.ls	L44
	cmp	w2, #10
	b.eq	line
	b	err_char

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

// w0 = type: give it the next number
addtype:
	ldp	x1, x2, [G, #g_tyend]	// and the limit
	cmp	x1, x2
	b.hs	err_types
	str	w0, [x1], #4
	str	x1, [G, #g_tyend]
	b	line

L97:	bl	name			// a
	mov	w1, #1
	orr	w0, w1, w0, lsl #1
	mov	w1, #0
	bl	mktype
	b	addtype

L98:	bl	number			// b
	mov	w10, w16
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
	TYPE	x0, x1, x2
	ldr	w0, [x0]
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

L99:	TYPE	x10, x1, x2		// c
	ldr	w10, [x10]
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
	ADDTERM

L100:	TYPE	x10, x1, x2		// d
	ldr	w10, [x10]
	bl	name
	mov	w1, w10
	bl	mkvar
	ADDTERM

L101:	TYPE	x10, x1, x2		// e
	TERM	x0
	TERM	x1
	EOL
	ldr	w10, [x10]
	ldr	w0, [x0]
	ldr	w1, [x1]
	NODE	x2, x0
	NODE	x3, x1
	ldr	w2, [x2, #N_T]
	ldr	w3, [x3, #N_T]
	and	w2, w2, #0xffffff
	and	w3, w3, #0xffffff
	add	x2, TY, x2, lsl #5
	ldp	w4, w5, [x2, #Y_META]
	ldr	w6, [x2, #Y_A1]
	tbz	w4, #YF_FUN, err_app
	cmp	w5, w3
	ccmp	w6, w10, #0, eq
	b.ne	err_app
	bl	mkcomb
	ADDTERM

L102:	TYPE	x10, x1, x2		// f
	TERM	x0
	TERM	x1
	EOL
	ldr	w2, [x10]
	ldr	w0, [x0]
	ldr	w1, [x1]
	NODE	x3, x0
	NODE	x4, x1
	ldr	w3, [x3, #N_T]
	ldr	w4, [x4, #N_T]
	ubfx	w5, w3, #KSH, #3
	cmp	w5, #VAR
	b.ne	err_abs
	and	w3, w3, #0xffffff
	and	w4, w4, #0xffffff
	add	x5, TY, x2, lsl #5
	ldp	w6, w7, [x5, #Y_META]
	ldr	w8, [x5, #Y_A1]
	tbz	w6, #YF_FUN, err_app
	cmp	w7, w3
	ccmp	w8, w4, #0, eq
	b.ne	err_app
	bl	mkabs
	ADDTERM

// ---------------------------------------------------------- declarations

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

// Start a list of type variables for typevars, in free space. The arguments
// have room for MAXTYPES more.
freshlist:
	ldr	x10, [G, #g_args]
	ldr	x11, [G, #g_nargs]
	add	x10, x10, x11, lsl #2
	mov	w11, #0
	FRESH	w14
	FRESH	w13
	ret

L88:	TERM	x0			// X
	EOL
	ldr	w0, [x0]
	NODE	x1, x0
	ldr	w2, [x1, #N_T]
	and	w3, w2, #0xffffff
	cmp	w3, #TYPE_BOOL
	b.ne	err_axiom
	tbnz	w2, #31, 1f		// F_AX: counted before
	orr	w2, w2, #(F_AX << KSH)
	str	w2, [x1, #N_T]
	ldr	w2, [G, #g_naxioms]
	mov	w4, #MAXAXIOMS
	cmp	w2, w4
	b.hs	err_terms
	ldr	x3, [G, #g_axioms]
	str	w0, [x3, x2, lsl #2]
	add	w2, w2, #1
	str	w2, [G, #g_naxioms]
1:	bl	norm
	mov	w2, #0
	b	addthm

L68:	ldr	x1, [G, #g_tds]		// D
	ldr	w2, [G, #g_ntds]
	add	x2, x1, x2, lsl #5
	REF	x0, x1, x2, 5
	EOL
	ldp	w0, w1, [x0, #TD_TH2]
	mov	w2, #0
	b	addthm

L67:	TERM	x0			// C
	ldr	w0, [x0]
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
	mov	w4, #MAXDEFS
	cmp	w3, w4
	b.hs	err_names
	ldr	x4, [G, #g_defs]
	add	x4, x4, x3, lsl #4
	stp	w0, w1, [x4]
	str	w11, [x4, #12]
	add	w3, w3, #1
	str	w3, [G, #g_ndefs]
	b	addthm

L47:	THEOREM	x10, x1			// /
	bl	name
	ldr	x1, [G, #g_names]
	add	x1, x1, x0, lsl #5
	ldrb	w2, [x1, #A_THM]
	cbnz	w2, err_thmname
	mov	w2, #1
	strb	w2, [x1, #A_THM]
	ldp	w1, w2, [x10]
	ldr	w3, [x10, #TH_H]
	ldr	w4, [G, #g_nnamed]
	mov	w5, #MAXDEFS
	cmp	w4, w5
	b.hs	err_names
	ldr	x5, [G, #g_thnames]
	add	x5, x5, x4, lsl #4
	stp	w1, w2, [x5]
	stp	w3, w0, [x5, #8]
	add	w4, w4, #1
	str	w4, [G, #g_nnamed]
	b	line

// A. Frame: 8 type, 12 P, 32 names, 44 their type variables, 48 type
// operator applied, 52 ABS, 56 REP, 60 variable a, 64 variable r,
// 68 theorem 1, 80 second side of theorem 2
L65:	TYPE	x10, x1, x2
	TERM	x11
	THEOREM	x12, x1
	sub	sp, sp, #96
	ldr	w10, [x10]
	ldr	w11, [x11]
	stp	w10, w11, [sp, #8]
	ldp	w0, w2, [x12]
	ldr	w3, [x12, #TH_H]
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
5:	EOL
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
	ldr	w5, [G, #g_ntds]
	mov	w6, #MAXTDS
	cmp	w5, w6
	b.hs	err_types
	ldr	x6, [G, #g_tds]
	add	x6, x6, x5, lsl #5
	add	w5, w5, #1
	str	w5, [G, #g_ntds]
	stp	w0, w4, [x6, #TD_TH2]
	ldp	w1, w2, [sp, #32]
	ldr	w3, [sp, #40]
	stp	w1, w2, [x6, #TD_N]
	str	w3, [x6, #(TD_N + 8)]
	ldp	w0, w1, [sp, #68]
	stp	w0, w1, [x6, #TD_TH1]
	add	sp, sp, #96
	mov	w2, #0
	b	addthm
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

#include "kernel.S"
#include "rules.S"
#include "print.S"

// ---------------------------------------------------------------- tables

	.balign	64
digits:	// value of a digit, 32 + n for the character n back, else 255
	.set	i, 0
	.rept	256
	.if	i >= '0' && i <= '9'
	.byte	i - '0'
	.elseif	i >= 'A' && i <= 'V'
	.byte	i - 'A' + 10
	.elseif	i == '!'
	.byte	33
	.elseif	i == '@'
	.byte	34
	.elseif	i == '#'
	.byte	35
	.elseif	i == '$'
	.byte	36
	.elseif	i == '%'
	.byte	37
	.elseif	i == '^'
	.byte	38
	.elseif	i == '&'
	.byte	39
	.elseif	i == '*'
	.byte	40
	.elseif	i == '('
	.byte	41
	.elseif	i == ')'
	.byte	42
	.else
	.byte	255
	.endif
	.set	i, i + 1
	.endr

	.altmacro
	.macro	ENTRY n
	.ifdef	L\n
	.word	L\n - jt_line
	.else
	.word	err_kind - jt_line
	.endif
	.endm
	.balign	64
jt_line:				// distance of the handler for each byte
	.set	i, 0
	.rept	256
	ENTRY	%i
	.set	i, i + 1
	.endr
	.noaltmacro
	.size	holtrace_1_check, . - holtrace_1_check
