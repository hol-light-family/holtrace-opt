# Results for `poincare`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

| File | Inferences | Bytes | Bytes after zstd |
| --- | ---: | ---: | ---: |
| Published trace | 183078510 | 5904547982 | 966830644 |
| `pruned.50`, without claims | 167794071 | 1726215522 | 364099511 |
| `short.50`, without claims | 30465644 | 467640458 | 141585519 |
| `short.50`, with claims | 30468888 | 1365455555 | 330658091 |
| `short.5c`, HOLTrace-c | 74264814 | 94573512 | 45088027 |

- SHA-256 of `original.50.zst`: `2589e858cc15cd885b20ae11e7cdc29a2c7ec8afe5c927b321ffc6b5d2455d8b`
- Program: holtrace-opt 0.1.0, with `--preset large` for `short.50`
- Compression: `zstd -19 --long=27`, version 1.5.5
