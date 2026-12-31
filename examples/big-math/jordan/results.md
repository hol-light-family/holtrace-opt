# Results for `jordan`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

| File | Inferences | Bytes | Bytes after zstd |
| --- | ---: | ---: | ---: |
| Published trace | 3117364 | 96057547 | 18977296 |
| `pruned.50`, without claims | 3116989 | 31002916 | 7961361 |
| `short.50`, without claims | 714986 | 8426145 | 3024635 |
| `short.50`, with claims | 715041 | 25062781 | 6873425 |
| `short.5c`, HOLTrace-c | 1415228 | 2493429 | 1293123 |

- SHA-256 of `original.50.zst`: `15e06b6c308e78bfa448e7515d747e7df58b6f9fba59782b95b737aed0b0095c`
- Program: holtrace-opt 0.1.0, with `--preset default` for `short.50`
- Compression: `zstd -19 --long=27`, version 1.5.5
