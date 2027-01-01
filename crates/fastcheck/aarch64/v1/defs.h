// Register assignment, record layouts, limits and macros.
//
// These registers hold the same thing everywhere. No function saves them.
#define P     x19               // next byte of the file
#define TM    x20               // terms of the file, 4 bytes each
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
#define TE    x29               // end of the terms of the file
#define HE    x18               // end of the theorems, 16 bytes each

// Term node. The word N_T holds the type (24 bits), kind (3 bits), flags.
#define N_A   0                 // COMB function, ABS variable, else name
#define N_B   4                 // COMB argument, ABS body, else type
#define N_T   8
#define N_KF  11
#define N_SET 12                // set with only this hypothesis, or 0
#define N_BL  16                // one bit for each free variable, by number
#define N_ST  24                // stamp that makes N_M valid
#define N_M   28                // result of the present traversal

#define COMB  0
#define ABS   1
#define VAR   3
#define CONST 5
#define F_ABS 8                 // contains ABS
#define F_TV  16                // contains a type variable
#define F_AX  128               // is an axiom of the file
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

// Hypothesis set
#define H_OFF  0
#define H_LEN  4                // number of elements, flags from bit 24
#define H_BL   8
#define SHORTSET 8
#define HF_ABS 24               // bit number in H_LEN

// Theorem: the two sides of an equation, or a term and 0
#define TH_L   0
#define TH_R   4
#define TH_H   8                // set of hypotheses

// Type definition: names of the type, ABS and REP, then two theorems
#define TD_N   0
#define TD_TH1 16
#define TD_TH2 24

// Growing hash table with slots { index (32 bits), hash (32 bits) }
#define W_TAB  0
#define W_MASK 8
#define W_NUM  16
#define W_LIM  24

// Smaller hash tables: slots hold indices of records, 0 is free.
#define T_TAB  0
#define T_MASK 8
#define T_LIM  16
#define T_HASH 24		// address of the hash of record 0
#define T_SH   32		// distance of the hashes, as a shift

// Limits. Reaching one is an error. layout.h has room for them.
#define MAXNODES  (1 << 30)	// tested as bit 30, as for MAXHSETS
#define MAXTYPES  (1 << 24)
#define MAXARGS   (1 << 30)
#define MAXNAMES  (1 << 26)
#define MAXHSETS  (1 << 30)
#define MAXHEL    0xffffffff
#define MAXTYREFS (1 << 30)
#define MAXTERMS  (1 << 32)
#define MAXTHMS   (1 << 32)
#define MAXDEFS   (1 << 26)
#define MAXTDS    (1 << 24)
#define MAXAXIOMS (1 << 26)
#define MAXPAIRS  (1 << 30)
#define CHARBYTES (1 << 34)
#define STACKBYTES (1 << 34)
#define STACKSLACK (1 << 16)	// frames that need no check fit in here
#define CTYPES    1024		// entries of g_ctypes
#define SMALLTAB  (1 << 16)	// first size of the hash tables in bytes
#define GROWTAB   (1 << 19)
#define MINOUT    256		// room for an error message

// ---------------------------------------------------------- macros

	.macro	LI d, value		// constant of up to 48 bits
	movz	\d, #((\value) & 0xffff)
	.if	((\value) >> 16) & 0xffff
	movk	\d, #(((\value) >> 16) & 0xffff), lsl #16
	.endif
	.if	((\value) >> 32) & 0xffff
	movk	\d, #(((\value) >> 32) & 0xffff), lsl #32
	.endif
	.endm

	.macro	NODE d, i		// address of node i
	add	\d, ND, \i, lsl #5
	.endm

	.macro	FRESH d			// new stamp
	adds	STw, STw, #1
	b.cs	err_stamps
	mov	\d, STw
	.endm

	.macro	DEPTH			// before a frame of a recursive routine
	cmp	sp, SL
	b.lo	err_deep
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
