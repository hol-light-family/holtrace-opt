# Results for `fta`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

| File | Inferences | Bytes | Bytes after zstd |
| --- | ---: | ---: | ---: |
| Published trace | 9806520 | 304516560 | 52640651 |
| `pruned.50`, without claims | 9806520 | 107180815 | 24985037 |
| `short.50`, without claims | 2240391 | 32068613 | 10481719 |
| `short.50`, with claims | 2240860 | 86221107 | 21590717 |
| `short.5c`, HOLTrace-c | 4281770 | 8688032 | 4176928 |

- SHA-256 of `original.50.zst`: `a7017473e947997a9929e4f66409d203d2875f535a07462e37f4917732707766`
- Program: holtrace-opt 0.1.0, with `--preset default` for `short.50`
- Compression: `zstd -19 --long=27`, version 1.5.5
