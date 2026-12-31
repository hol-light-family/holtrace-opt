# Results for `fermat-certificate`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

| File | Inferences | Bytes | Bytes after zstd |
| --- | ---: | ---: | ---: |
| Published trace | 52629114 | 2032863302 | 432821980 |
| `pruned.50`, without claims | 52629114 | 698351550 | 200585767 |
| `short.50`, without claims | 25469700 | 392023251 | 139989852 |
| `short.50`, with claims | 25472550 | 1160791753 | 311352842 |
| `short.5c`, HOLTrace-c | 44381930 | 99485155 | 49596450 |

- SHA-256 of `original.50.zst`: `0855db88317c7b866f121e678625fe30aeecb068cf89a2a91ca0bc1a4fbd576b`
- Program: holtrace-opt 0.1.0, with `--preset default` for `short.50`
- Compression: `zstd -19 --long=27`, version 1.5.5
