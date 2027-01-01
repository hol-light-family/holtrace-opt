// The work area of the checker.
//
// All memory of holtrace_c_check, except its input and output, is in one work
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
#define O_THNAMES  0x01584200000	// named theorems, 16 bytes each
#define O_DEFS     0x02584200000	// definitions, 16 bytes each
#define O_AXIOMS   0x03584200000	// axioms, u32
#define O_COLORS   0x03984200000	// marks of macros for the search for cycles, u32
#define O_TRIE     0x03a84200000	// nodes of the rule table, 16 bytes each
#define O_EDGES    0x03a94200000	// growing hash table: edges of the rule table
#define O_CELLS    0x03ab4200000	// lists of the search in the rule table
#define O_CHARS    0x03eb4200000	// text of names with primes
#define O_FRAMES   0x042b4200000	// positions in macros that are not finished, u64
#define O_SCOPES   0x046b4200000	// assumptions in scope, 8 bytes each
#define O_LOG      0x047b4200000	// circular list of recent results, 16 bytes each
#define O_AKEYS    0x057b4200000	// keys of results that contain abstractions, 8 bytes
#define O_AKHEAD   0x05fb4200000	// hash table for these keys, u32
#define O_YNUM     0x05fb4400000	// --print: numbers of types, u32
#define O_TNUM     0x05fb8400000	// --print: numbers of terms, u32
#define WORK_HUGE  0x060b8400000
#define O_NODES    0x060b8400000	// terms, 32 bytes each (N_*)
#define O_FST      0x068b8400000	// stamps of terms for searches, u32
#define O_AH       0x069b8400000	// hashes of terms up to variable names, u32
#define O_RK       0x06ab8400000	// latest results with a term as a side, 4 u32
#define O_RS       0x06eb8400000	// latest results with a term as statement, 2 u32
#define O_TERMS    0x070b8400000	// numbered terms, u32
#define O_TYREFS   0x074b8400000	// numbered types, u32
#define O_THMS     0x078b8400000	// numbered theorems, 16 bytes each
#define O_MACROS   0x088b8400000	// macros, 8 bytes each
#define O_PLANS    0x08ab8400000	// plans of theorems (PL_*)
#define O_TYPES    0x092b8400000	// types, 32 bytes each (Y_*)
#define O_HSETS    0x092d8400000	// sets of hypotheses, 16 bytes each (H_*)
#define O_HEL      0x096d8400000	// elements of these sets, u32
#define O_HT       0x09ad8400000	// main hash table of the terms, lines of 64 bytes
#define O_TABLE2   0x09ed8600000	// growing hash table: the other terms
#define O_REPS     0x0a6d8600000	// growing hash table: terms up to bound names
#define O_SETS     0x0aed8600000	// growing hash table: sets of hypotheses
#define O_PLANTAB  0x0b6d8600000	// growing hash table: plans
#define O_NAMETAB  0x0bed8600000	// growing hash table: names
#define O_TYPETAB  0x0bf18600000	// growing hash table: types
#define WORK_SIZE  0x0bf58600000

// The global variables: offsets from O_GLOBALS. Register G holds this address.
	.set	gtop, 0
	.macro	GVAR where, bytes=8
	.if	\bytes > 4
	.set	gtop, (gtop + 7) & ~7
	.endif
	.equ	\where, gtop
	.set	gtop, gtop + \bytes
	.endm
	// pairs are read together and need small offsets
	GVAR	g_nrec, 4
	GVAR	g_width, 4		// must follow g_nrec
	GVAR	g_digits, 16
	GVAR	g_table2, 32		// growing tables
	GVAR	g_reps, 32
	GVAR	g_ready			// tables are ready up to this term
	GVAR	g_sets, 32
	GVAR	g_plantab, 32
	GVAR	g_fsbase, 16		// and the limit
	GVAR	g_edges, 16
	GVAR	g_plans
	GVAR	g_tname, 40
	GVAR	g_ttype, 40
	GVAR	g_out, 24		// buffer, length, numbers of types
	GVAR	g_save, 104		// x19 to x30 and sp of the caller
	GVAR	g_fst
	GVAR	g_names
	GVAR	g_args
	GVAR	g_nargs
	GVAR	g_hel
	GVAR	g_nhel
	GVAR	g_terms
	GVAR	g_tyrefs
	GVAR	g_thms
	GVAR	g_latest		// entry of the latest theorem read
	GVAR	g_tds
	GVAR	g_thnames
	GVAR	g_defs
	GVAR	g_axioms
	GVAR	g_macros
	GVAR	g_colors
	GVAR	g_plantop
	GVAR	g_planend
	GVAR	g_trie
	GVAR	g_cells
	GVAR	g_cellend
	GVAR	g_chars
	GVAR	g_charend
	GVAR	g_scbase
	GVAR	g_log
	GVAR	g_rk
	GVAR	g_rs
	GVAR	g_akeys
	GVAR	g_akhead
	GVAR	g_ah
	GVAR	g_file
	GVAR	g_outsize
	GVAR	g_end
	GVAR	g_lastlf
	GVAR	g_line
	GVAR	g_nnames, 4
	GVAR	g_ntypes, 4
	GVAR	g_nhsets, 4
	GVAR	g_nvars, 4
	GVAR	g_nterms, 4
	GVAR	g_ntyrefs, 4
	GVAR	g_nthms, 4
	GVAR	g_ntds, 4
	GVAR	g_nnamed, 4
	GVAR	g_ndefs, 4
	GVAR	g_naxioms, 4
	GVAR	g_nmacros, 4
	GVAR	g_forward, 4
	GVAR	g_checked, 4
	GVAR	g_color, 4
	GVAR	g_ntrie, 4
	GVAR	g_mp, 4
	GVAR	g_dot, 4
	GVAR	g_logmask, 4
	GVAR	g_nakeys, 4
	GVAR	g_akdone, 4
	GVAR	g_print, 4
	GVAR	g_tout
	GVAR	g_nyout, 4
	GVAR	g_ntout, 4
	.equ	GLOBALBYTES, (gtop + 15) & ~15
