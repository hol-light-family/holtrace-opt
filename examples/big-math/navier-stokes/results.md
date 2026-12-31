# Results for `navier-stokes`

**NOTE:** Experimental software. Code, documentation and specifications need further review and may have bugs.

| File | Inferences | Bytes | Bytes after zstd |
| --- | ---: | ---: | ---: |
| Published trace | 54001524 | 1681498687 | 268563810 |
| `pruned.50`, without claims | 51778008 | 540146329 | 101625432 |
| `short.50`, without claims | 7054887 | 116841918 | 35551235 |
| `short.50`, with claims | 7055644 | 324517882 | 77536443 |
| `short.5c`, HOLTrace-c | 20909911 | 27023198 | 12959895 |

- SHA-256 of `original.50.zst`: `0b33eb3e2fc98ca3d70483232b4fc3bb7712a82d7aa646374d07f823584009a5`
- Program: holtrace-opt 0.1.0, with `--preset default` for `short.50`
- Compression: `zstd -19 --long=27`, version 1.5.5
