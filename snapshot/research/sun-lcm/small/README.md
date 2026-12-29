# Finite checks of consecutive-product LCM sums

The individual folders contain computer-assisted arguments for the indicated fixed lengths in [Zhi-Wei Sun’s question](https://mathoverflow.net/questions/507228). For each listed k, the sums of k positive integers whose least common multiple is a product of k consecutive positive integers form exactly the interval of integers beginning at N(k). Each N(k) is at most 2ᵏ − 2. These are finite-length results. The separate product question and the case of arbitrary k are outside the scope of this directory.

The [short replay for k = 3 through 9](replay3-9/proof.md) checks the earlier results independently. The table below starts at length 10. Each link opens the corresponding proof. The README in the same directory describes the scripts, their inputs and required software.

| k | N(k) | Common period | Proof |
|---:|---:|---:|---|
| 10 | 375 | 453600 | [replay](replay/proof.md) |
| 11 | 386 | 1944000 | [replay](replay/proof.md) |
| 12 | 1317 | 129600000 | [replay](replay/proof.md) |
| 13 | 1330 | 1555200000 | [replay13](replay13/proof.md) |
| 14 | 2397 | 5443200000 | [replay14-15](replay14-15/proof.md) |
| 15 | 2984 | 25401600000 | [replay14-15](replay14-15/proof.md) |
| 16 | 33705 | 522547200000 | [replay16](replay16/proof.md) |
| 17 | 33722 | 8230118400000 | [replay17](replay17/proof.md) |
| 18 | 72323 | 73766246400000 | [replay18](replay18/proof.md) |
| 19 | 72342 | 7302858393600000 | [replay19](replay19/proof.md) |
| 20 | 269451 | 73007837179200000 | [replay20](replay20/proof.md) |
| 21 | 282868 | 730048140803520000 | [replay21](replay21/proof.md) |
| 22 | 545123 | 8030501557182720000 | [replay22](replay22/proof.md) |

## Reproduction

Run the scripts in fresh copies. They replace their own logs and may build executables or generate temporary tables. The directories are independent and use no online data. Use `sh run.sh` in each one. For lengths from 19 onward the complete reference replays used `sh run-fast.sh` with C++17 and GMP. A slower Python implementation of that step is also included. The programs verify arithmetic certificates for infinite families. This collection does not claim formal verification in Lean.

[parameters.tsv](parameters.tsv) gives exact integer constants for k ≥ 10. Parameters for 3 through 9 are in [the short proof](replay3-9/proof.md). A denotes (k−1)!, the least common multiple of the allowed caps i!(k−1−i)!. Lambda denotes the least common multiple of 1 through k−1. P is a common multiple of the start moduli. C is the least common multiple of the slopes. The last column is the common period PC. Each package contains a `SHA256SUMS` file for its distributed inputs, logs, documentation and source code. To check all files together, run `sha256sum --check SHA256SUMS` in this directory before rerunning any programs.

## Attribution

The [prior work notes](replay/sources.md) include earlier reports covering length 10. The separate proof files give additional references to prior constructions and reductions. No claim of priority is intended.
