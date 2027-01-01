// Register assignment, record layouts and macros.
//
// These registers hold the same thing everywhere. No function saves them.
#define P     x19               // next byte of the expression
#define FS    x20               // top of the stack of macro positions
#define ND    x21               // term nodes, 32 bytes each
#define HT    x22               // hash table of the term nodes
#define SL    x23               // lowest value of sp for a new recursive call
#define NN    x24               // number of term nodes
#define NNw   w24
#define TY    x25               // types, 32 bytes each
#define HS    x26               // hypothesis sets, 16 bytes each
#define ST    x27               // last stamp given out
#define STw   w27
#define G     x28               // global variables
#define SC    x29               // top of the stack of assumptions in scope
#define INFw  w18
#define INF   x18               // number of inferences

// Term node. The word N_T holds the type (24 bits), kind (3 bits), flags.
#define N_A   0                 // COMB function, ABS variable, else name
#define N_B   4                 // COMB argument, ABS body, else type
#define N_T   8
#define N_KF  11
#define N_REP 12                // representative up to bound names, or 0;
                                // without ABS: set with this hypothesis
#define N_BL  16                // one bit for each free variable, by number
#define N_ST  24                // stamp that makes N_M valid
#define N_M   28                // result of the present traversal

#define COMB  0
#define ABS   1
#define VAR   3
#define CONST 5
#define F_ABS 8                 // contains ABS
#define F_TV  16                // contains a type variable
#define F_AK  64                // is in the list of keys with abstractions
#define KSH   24                // position of kind and flags in N_T

// Type
#define Y_NAME 0                // 2 * name + (1 for a type variable)
#define Y_META 4                // number of arguments and flags
#define Y_A0   8                // first argument, or offset of all if > 2
#define Y_A1   12
#define Y_EQ   16               // node of the constant = for this type, or 0
#define Y_ST   20
#define Y_M    24
#define Y_H    28               // hash
#define YF_FUN 30               // bit numbers in Y_META
#define YF_TV  31

// Name
#define A_PTR  0
#define A_LEN  8
#define A_HASH 12
#define A_AR   16               // arity of the type operator + 1, or 0
#define A_CTY  20               // general type of the constant, or 0
#define A_THM  24               // 1 if a theorem has this name (byte)
#define A_BIT  26               // number of the bit in N_BL (16 bits)
#define A_VARS 28               // 1 if a variable has this name

// Growing hash table with slots { index (32 bits), hash (32 bits) }
#define W_TAB  0
#define W_MASK 8
#define W_NUM  16
#define W_LIM  24

// Hypothesis set
#define H_OFF  0
#define H_LEN  4                // number of elements, flags from bit 24
#define H_BL   8
#define HF_ABS 24               // bit numbers in H_LEN
#define HF_EQ  25

// Goal kinds
#define GANY   0
#define GLEFT  1
#define GRIGHT 2
#define GEQ    3                // whole equation, given by its two sides
#define GST    4                // whole statement that is no equation
#define GFORM  5                // term up to the names of bound variables

// Lemma plan
#define PL_L    0               // the theorem
#define PL_R    4
#define PL_H    8
#define PL_KEY  12              // number of premises * 16 + symbol
#define PL_NV   16              // number of variables
#define PL_NP   20              // number of premises
#define PL_CL   24              // conclusion after the premises
#define PL_CR   28
#define PL_BH   32              // hypotheses that are no premises
#define PL_INF  40              // inferences without the cuts
#define PL_BL   48              // N_BL of all variables
#define PL_VARS 56              // address of the variables
#define PL_PR   64              // premises follow here
// Premise in a plan
#define PR_P    0               // statement
#define PR_L    4               // its sides if it is an equation, else 0
#define PR_R    8
#define PR_FL   12              // see below
#define PR_MP   16              // masks of the variables of P, L and R
#define PR_ML   24
#define PR_MR   32
#define PR_SIZE 40
#define PF_HYP  0               // bit numbers in PR_FL: is a hypothesis,
#define PF_ABS  1               // and P, L, R contain an abstraction
#define PF_LABS 2
#define PF_RABS 3
// Symbols for lemmas
#define LO_HYP   0              // bit numbers: hypotheses are premises
#define LO_EQ    1              // equation
#define LO_FIRST 2              // written terms come first
#define LO_ENTER 3              // after ;

// Smaller hash tables: slots hold indices of records, 0 is free.
#define T_TAB  0
#define T_MASK 8
#define T_LIM  16
#define T_HASH 24		// address of the hash of record 0
#define T_SH   32		// distance of the hashes, as a shift

	.macro	LI d, value		// constant of up to 48 bits
	movz	\d, #((\value) & 0xffff)
	.if	((\value) >> 16) & 0xffff
	movk	\d, #(((\value) >> 16) & 0xffff), lsl #16
	.endif
	.if	((\value) >> 32) & 0xffff
	movk	\d, #(((\value) >> 32) & 0xffff), lsl #32
	.endif
	.endm

	.macro	JUMP table		// to the handler of symbol w9
	adr	x10, \table
	ldrsw	x9, [x10, x9, lsl #2]
	add	x10, x10, x9
	br	x10
	.endm

	.macro	NODE d, i		// address of node i
	add	\d, ND, \i, lsl #5
	.endm

	.macro	DEPTH			// before a frame of a recursive routine
	cmp	sp, SL
	b.lo	err_deep
	.endm

	.macro	SCOPE a, b		// put \a and \b into the scope; uses x9
	ldr	x9, [G, #g_scbase]
	sub	x9, SC, x9
	lsr	x9, x9, #32
	cbnz	x9, err_deep
	stp	\a, \b, [SC], #8
	.endm

	.macro	FRESH d			// new stamp
	adds	STw, STw, #1
	b.cs	err_stamps
	mov	\d, STw
	.endm

	.macro	NUM d			// number at P; uses x14 to x17
	adr	x17, digits
	ldrb	w15, [P]
	ldrb	\d, [x17, x15]
	cmp	\d, #32
	b.hs	err_number
771:	ldrb	w15, [P, #1]!
	ldrb	w14, [x17, x15]
	cmp	w14, #32
	b.hs	772f
	lsr	w16, \d, #27
	cbnz	w16, err_big
	add	\d, w14, \d, lsl #5
	b	771b
772:
	.endm

	.macro	BODY d, i, a, b		// text of macro \i; \a = g_macros
	add	\a, \a, \i, lsl #3
	ldr	\b, [\a]
	tst	\b, #0xff
	lsr	\b, \b, #8
	csel	\d, \b, \a, eq
	.endm

	.macro	UNION			// w0 = union of w0 and w1
	cmp	w0, w1
	ccmp	w1, #0, #4, ne
	b.eq	773f
	cbz	w0, 774f
	bl	union
	b	773f
774:	mov	w0, w1
773:
	.endm

	.macro	DEFERR name, text
\name:	adr	x0, 775f
	b	fail
775:	.asciz	"\text"
	.balign	4
	.endm

	.macro	FUNC name
	.balign	32
\name:
	.endm
