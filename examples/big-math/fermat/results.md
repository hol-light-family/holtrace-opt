# Results for `fermat`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

| File | Inferences | Bytes | Bytes after zstd |
| --- | ---: | ---: | ---: |
| Published trace | 31743086 | 1116499570 | 195312584 |
| `pruned.50`, without claims | 31743086 | 421349929 | 101018818 |
| `short.50`, without claims | 12652298 | 209217055 | 60763542 |
| `short.50`, with claims | 12653296 | 527035591 | 121541625 |
| `short.5c`, HOLTrace-c | 20373254 | 40531337 | 19729852 |

- SHA-256 of `original.50.zst`: `fc940cb3f1173d49dcce1bce9ee1fd04263262ae34189318dbc93c9e57aa2df1`
- Program: holtrace-opt 0.1.0, with `--preset default` for `short.50`
- Compression: `zstd -19 --long=27`, version 1.5.5
