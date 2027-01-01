# AArch64 checkers: interface, memory and limits

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

Each directory holds one checker of `holtrace-fastcheck`, a program that
replays recorded HOL Light proofs. A checker is a single function for Armv8 with
CRC32 instructions. It runs in one thread, makes no system calls and calls no
other code. [Design, with figures](../../../docs/fastcheck.html)

| Directory | Function | Accepted files |
| --- | --- | --- |
| `v1` | `holtrace_1_check` | [HOLTrace 1](https://holtrace.cr.yp.to/format.html), and its variant `HOLTrace 1 noclaims` |
| `compact` | `holtrace_c_check` | [HOLTrace-c](../../compact/holtrace-c.md) |

| File | Content |
| --- | --- |
| `check.S` | Interface, start of the function, lines of the file. Includes the other files |
| `layout.h` | Parts of the work area |
| `defs.h` | Registers, record layouts, macros |
| `kernel.S` | Terms, types, substitution, sets of hypotheses |
| `v1/rules.S` | Rules of inference and claims |
| `compact/eval.S` | Expressions, goals and rules of inference |
| `compact/lemma.S` | Theorems as rules, and the rule table |
| `print.S` | Output and error messages |

The two versions of `kernel.S` and `defs.h` differ, because each is tuned for
its format. Comments in front of the routines state their arguments, results,
changed registers and use of the stack.

## Interface

Both functions follow the procedure call standard for AArch64:

```c
struct { uint64_t status, length; }
holtrace_1_check(const uint8_t *file, uint64_t size,
                 void *work, uint64_t worksize,
                 uint8_t *out, uint64_t outsize, uint64_t flags);
```

| Argument | Requirement |
| --- | --- |
| `work` | `WORK_SIZE` bytes from `layout.h`, at a multiple of 4096. The contents do not matter |
| `out` | At least 256 bytes. A file with more output is refused |
| `flags` | Bit 0 also prints axioms, definitions and named theorems |

The three areas must not overlap. A status of 0 means a valid file, 1 a refused
one and 2 wrong arguments. `length` is the number of bytes written to `out`.

`WORK_SIZE` is about 0.33 TB for `v1` and 0.75 TB for `compact`, enough for every
table at its largest size. The caller reserves addresses, and only the pages in
use take memory. `holtrace-fastcheck` reserves them with `MAP_NORESERVE`. A limit
on the address space, such as `ulimit -v`, makes this fail.

## Limits

A file that reaches a limit is refused. The main limits are:

- 2^30 terms, 2^30 sets of hypotheses, 2^26 names and 2^24 types;
- 2^32 theorems, and 2^32 traversals of terms, where a large file needs
  about one to a few for each inference;
- 16 GB of stack for nested terms and expressions.

The time is not bounded by the size of the file. Terms with shared subterms
below many nested binders can take exponential time. Limit time and memory for
files from unknown sources.

Both checkers refuse a file without a named theorem, as `holtrace-opt validate`
does.
