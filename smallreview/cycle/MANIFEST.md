# Cyclic kernel checks

Snapshot dated 29 December 2026 at 13:53 UTC. All modules in this table passed kernel checking. Each row number refers to a one-based index in `tail/nets.json`. Times measure individual standalone Lean processes, including startup and imports. The generated arithmetic rows contain 272,626 directly tested divisors selected from 2,487,848 normalized candidates, counting the starting point in each list.

| Module | Available | Tested | Source bytes | Wall seconds | Peak RSS, MiB |
|---|---:|---:|---:|---:|---:|
| `SunCycle` | — | — | 5,036 | 8.59 | 1,635.1 |
| `SunSegments` | — | — | 1,505 | 10.93 | 1,627.7 |
| `SunCycle097` | 3,000 | 629 | 3,416 | 5.89 | 1,645.1 |
| `SunCycle090` | 33,966 | 5,079 | 35,708 | 12.24 | 1,807.7 |
| `SunCycle002` | 63,200 | 9,626 | 74,512 | 26.52 | 1,962.5 |
| `SunCycle021` | 110,438 | 15,978 | 138,252 | 25.25 | 1,672.4 |
| `SunCycle038` | 174,160 | 22,438 | 210,919 | 33.28 | 1,700.3 |
| `SunCycle094` | 491,777 | 58,322 | 680,309 | 62.18 | 1,713.0 |
| `SunCycle025` | 1,611,307 | 160,554 | 2,480,189 | 184.94 | 1,778.7 |
| `SunCycles` | — | — | 637 | 2.97 | 1,618.1 |

The evidence directory records the source digest, dependency reports and resource observations for each module. The actual row constants and both choices of orientation appear in `PARAMETERS.tsv`. Any schedule applying these certificates retains responsibility for the two side conditions in `README.md`.
