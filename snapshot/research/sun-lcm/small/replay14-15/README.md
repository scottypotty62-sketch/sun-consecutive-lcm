# Verifiable interval covers for Sun’s LCM questions at lengths 14 and 15

Each short parameter table, together with the arithmetic proof and verifier, certifies an entire infinite tail. An initial interval argument overlaps that tail and proves the exact minimum.

| Length | Minimum | Number of table rows | Residues covered |
|---:|---:|---:|---:|
| 14 | 2397 | 172 | 5443200000 |
| 15 | 2984 | 521 | 25401600000 |

These are computer-assisted results at fixed lengths. The verifier uses ordinary Python integers. No Lean verification or proof of the unrestricted conjecture is claimed.

## Replay

Run `sh run.sh` from this folder or invoke the two checks directly.

```sh
python3 verify.py k14.tsv
python3 verify.py k15.tsv
```

Use Python 3.10 or later. The verifier runs offline and requires no external packages, solver or compiler. The reference replay on Linux using Python 3.12 took about 40 seconds in total. Allow 250 MB of RAM. The shell script replaces its own files in `logs/`. The direct commands print the results without changing any input file.

The first line of each table gives k, P and M. The remaining lines specify five integers per row.

| Column | Meaning |
|---|---|
| R | Start residue modulo P |
| q | Factor multiplying increments on the second set of positions |
| mask | Integer whose set bits give the first set of positions, numbered from 0 |
| j | Choice of the first group’s total increment in its residue class modulo q |
| S | Sum of the multipliers, dividing M |

The original search code is unnecessary for verification. The verifier reconstructs every allowed menu, computes the exact attainable moments for both groups, derives the complete intervals guaranteed by each row, and checks their union. No counts, interval endpoints, candidate multipliers or success flags are supplied to the verifier.

See [proof.md](proof.md) for the argument, assumptions and references.
