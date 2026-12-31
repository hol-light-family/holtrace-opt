# Results for `abc`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

| File | Inferences | Bytes | Bytes after zstd |
| --- | ---: | ---: | ---: |
| Published trace | 22916590 | 819699655 | 140276801 |
| `pruned.50`, without claims | 22916590 | 312652997 | 73496977 |
| `short.50`, without claims | 8471246 | 139504616 | 40642258 |
| `short.50`, with claims | 8471983 | 356612015 | 81078110 |
| `short.5c`, HOLTrace-c | 15002778 | 29806817 | 14371828 |

- SHA-256 of `original.50.zst`: `f8746b260a9b736d7c036ba63efd6bdc3e4475946498c6862a8fd576e49d237b`
- Program: holtrace-opt 0.1.0, with `--preset default` for `short.50`
- Compression: `zstd -19 --long=27`, version 1.5.5
