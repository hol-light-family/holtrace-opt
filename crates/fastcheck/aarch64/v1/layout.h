// The work area of the checker.
//
// All memory of holtrace_1_check, except its input and output, is in one work
// area of WORK_SIZE bytes. It starts at a multiple of 4096. Its contents at the
// start do not matter. Only a small part is used, so that most pages are never
// touched.
//
// These are the offsets of its parts. Each part ends where the next one
// starts. The tables from WORK_HUGE on are the ones that gain from huge pages;
// for this, the work area has to start at a multiple of 2 MB.
//
// A growing hash table has room for all its sizes: with a size of S bytes it
// is at offset S of its part. Growing leaves the old table unused.

#define O_STACK    0x00000000000	// the stack; grows down from its end
#define O_GLOBALS  0x00400000000	// global variables, see below
#define O_NAMES    0x00400200000	// names, 32 bytes each (A_*)
#define O_ARGS     0x00480200000	// arguments of types, u32; lists of type variables
#define O_TDS      0x00584200000	// type definitions, 32 bytes each
#define O_THNAMES  0x005a4200000	// named theorems, 16 bytes each
#define O_DEFS     0x005e4200000	// definitions, 16 bytes each
#define O_AXIOMS   0x00624200000	// axioms, u32
#define O_CHARS    0x00634200000	// text of names with primes
#define O_VALS     0x00a34200000	// values of an instance, u32
#define O_VARS     0x00b34200000	// variables of an instance, u32
#define O_YNUM     0x00c34200000	// --print: numbers of types, u32
#define O_TNUM     0x00c38200000	// --print: numbers of terms, u32
#define WORK_HUGE  0x00d38200000
#define O_NODES    0x00d38200000	// terms, 32 bytes each (N_*)
#define O_FST      0x01538200000	// stamps of terms for searches, u32
#define O_TERMS    0x01638200000	// terms of the file, u32
#define O_TYREFS   0x01a38200000	// types of the file, u32
#define O_THMS     0x01b38200000	// theorems of the file, 16 bytes each (TH_*)
#define O_TYPES    0x02b38400000	// types, 32 bytes each (Y_*)
#define O_HSETS    0x02b58400000	// sets of hypotheses, 16 bytes each (H_*)
#define O_HEL      0x02f58400000	// elements of these sets, u32
#define O_HT       0x03358400000	// main hash table of the terms, lines of 64 bytes
#define O_TABLE2   0x03b58600000	// growing hash table: the other terms
#define O_SETS     0x04358600000	// growing hash table: sets of hypotheses
#define O_NAMETAB  0x04b58600000	// growing hash table: names
#define O_TYPETAB  0x04b98600000	// growing hash table: types
#define WORK_SIZE  0x04bd8600000

// The global variables: offsets from O_GLOBALS. Register G holds this address.
	.set	gtop, 0
	.macro	GVAR where, bytes=8
	.if	\bytes > 4
	.set	gtop, (gtop + 7) & ~7
	.endif
	.equ	\where, gtop
	.set	gtop, gtop + \bytes
	.endm
	.macro	GAT offset
	.if	gtop > \offset
	.error	"variables overlap"
	.endif
	.set	gtop, \offset
	.endm
	// Pairs are read together and need small offsets. Variables of routines
	// that are also in the checker for HOLTrace-c have the same offsets there, so that
	// these routines are the same, too. GAT marks these places.
	GVAR	g_lstart		// start of the line
	GVAR	g_lastlf		// end of the last complete line
	GVAR	g_end
	GAT	24
	GVAR	g_table2, 32		// growing table
	GVAR	g_tyrefs		// types of the file, 4 bytes each
	GVAR	g_tyend
	GVAR	g_tylim
	GVAR	g_telim
	GAT	88
	GVAR	g_ready			// tables are ready up to this term
	GVAR	g_sets, 32		// growing table
	GVAR	g_nhsets, 4		// hypothesis sets and their elements
	GVAR	g_nhel, 4
	GVAR	g_thms
	GVAR	g_thstep		// 0 if theorems count only with a claim
	GVAR	g_thlim
	GVAR	g_ninf			// number of inferences
	GVAR	g_vals			// pairs of an instance
	GVAR	g_vars
	GVAR	g_outbuf
	GVAR	g_tds
	GAT	200
	GVAR	g_tname, 40
	GVAR	g_ttype, 40
	GVAR	g_out, 16		// next byte and end of the output
	GVAR	g_yout			// numbers of types in the output
	GVAR	g_save, 104		// x19 to x30 and sp of the caller
	GVAR	g_fst
	GVAR	g_names
	GVAR	g_args
	GVAR	g_nargs
	GVAR	g_hel			// elements of the hypothesis sets
	GVAR	g_tout			// numbers of terms in the output
	GVAR	g_thnames
	GVAR	g_defs
	GVAR	g_axioms
	GVAR	g_file
	GAT	576
	GVAR	g_chars
	GVAR	g_charend
	GVAR	g_ntds, 4
	GVAR	g_nnamed, 4
	GVAR	g_ndefs, 4
	GVAR	g_naxioms, 4
	GVAR	g_nyout, 4
	GVAR	g_ntout, 4
	GVAR	g_print, 4
	GAT	688
	GVAR	g_nnames, 4
	GVAR	g_ntypes, 4
	GAT	700
	GVAR	g_nvars, 4
	GAT	4096
	GVAR	g_ctypes, (8 * CTYPES)	// results of comparing types
	.equ	GLOBALBYTES, (gtop + 15) & ~15
