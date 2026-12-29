# An interval cover for Sun’s LCM questions at length 18

For k = 18, the threshold is 72323. A 1240-row table covers all 73766246400000 residues in a common period. An initial interval calculation reaches the start of the infinite tail. These are computer-assisted results at a fixed length. There is no claim of Lean verification or a proof for arbitrary k.

## Replay

Run `sh run.sh` from this folder or use `python3 verify.py k18.tsv`. The verifier uses Python 3.10 or later and requires no external packages, solver, compiler or network access. The shell script replaces its own logs. The direct command prints its results without changing any input file.

The first line of the table gives k, P and M. The remaining lines specify five integers per row.

| Column | Meaning |
|---|---|
| R | Start residue modulo P |
| q | Factor multiplying increments on the second set of positions |
| mask | Integer whose set bits give the first set of positions, numbered from 0 |
| j | Choice of the first group’s total increment in its residue class modulo q |
| S | Sum of the multipliers, dividing M |

The original search code is unnecessary for verification. The verifier reconstructs every allowed menu, computes the exact attainable moments for both groups, derives the complete intervals guaranteed by each row, and checks their union. No counts, interval endpoints, candidate multipliers or success flags are supplied to the verifier.

See [proof.md](proof.md) for the argument, assumptions and references.
