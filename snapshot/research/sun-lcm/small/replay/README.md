# Consecutive-product LCM sums, fixed lengths 10 to 12

This package reproduces computer-assisted results on [Zhi-Wei Sun’s two LCM questions](https://mathoverflow.net/questions/507228). For a fixed length k let N be the least possible sum. Every integer from N onwards is represented in each of the following cases.

| Length | N | Initial interval ends | Infinite tail starts | Classes checked |
|---:|---:|---:|---:|---:|
| 10 | 375 | 187669 | 68040 | 453600 |
| 11 | 386 | 397491 | 324000 | 1944000 |
| 12 | 1317 | 4766654 | 3960000 | 129600000 |

The proof is in [proof.md](proof.md). [sources.md](sources.md) records prior work, including earlier computational results at length 10. The unrestricted question remains open in this work. The product variant is separate. The programs use exact integer validation. There is no end-to-end Lean formalization of these checks.

## Reproduction

Run `sh run.sh` from a fresh copy of this folder. Tested on Linux with GCC 14.2, Python 3.12 and standard shell utilities including `sha256sum`. The build needs C++17, a compiler with unsigned 128-bit integers and the POSIX resource-usage header, plus Python 3.9 or newer. No external Python modules, downloads, accounts or API calls are used. Allow about 120 MB of disk space and 250 MB of RAM. The two jobs run in sequence and typically take a few minutes in total. The scripts build binaries and replace their own logs and generated tables inside this folder.

The two computations may also be run separately.

```sh
sh fixed/run.sh
sh mixed/run.sh
```

For lengths 10 and 11, `fixed/search.cpp` creates a table with one row per residue z starting at zero. Column one is a start class R modulo 60. The other columns are positive multipliers. A stand-alone Python checker validates the entire file without importing any search code. To repeat just the audit after table generation, run

```sh
python3 fixed/verify.py 10 7560 60 fixed/k10.tsv
python3 fixed/verify.py 11 32400 60 fixed/k11.tsv
```

The search splits the positions into two groups and joins rows with complementary partial sums. For length 11 it samples deterministic submenus and reflects some successes. Search heuristics affect only which witnesses are found. A different complete table passing the checker is equally valid.

For length 12, `mixed/cover12.cpp` streams individual witnesses directly into its `Auditor` routine. Only that routine can mark a residue as covered. It reconstructs the factorial bounds from products of distances, independently checks the prime requirements, slope and moment, and verifies the LCM of the first representative by ordinary integer arithmetic. It marks all residues reached by that progression and checks the entire coverage array at the end. It does this separately even for reflected witnesses. No large certificate file is needed.

For each length, `mixed/prefix.py` directly computes the whole initial sumset with a bit per integer. The files under `logs/` in both subfolders report successful runs. The length-12 run includes an additional log from a build with bounds assertions and undefined-behavior checks. To repeat that optional build on Linux, run

```sh
g++ -std=c++17 -O2 -Wall -Wextra -D_GLIBCXX_ASSERTIONS -fsanitize=undefined -fno-sanitize-recover=all mixed/cover12.cpp -o cover12san
./cover12san
```
