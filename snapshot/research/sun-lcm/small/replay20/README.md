# An interval cover for Sun’s LCM questions at length 20

For k = 20, the threshold is 269451. A 17784-row table covers all 73007837179200000 residues in a common period. An initial interval calculation reaches the start of the infinite tail. These are computer-assisted results at a fixed length. There is no claim of Lean verification or a proof for arbitrary k.

## Replay

Run `sh run.sh` for a complete Python-only replay or use `python3 verify.py k20.tsv`. The verifier uses Python 3.10 or later and requires no external packages, solver, compiler or network access. The shell script replaces its own logs. The direct command prints its results without changing any input file.

For a faster replay, run `sh run-fast.sh` with a C++17 compiler, the GMP library and its C++ headers available. It compiles `moments.cpp` as `moments` and invokes the same verifier with `--fast`. Only the sum-and-moment function changes. The included fast replay log was generated this way. The CPU figures in the Python progress lines omit the helper process.

The first line of the table gives k, P and M. The remaining lines specify six integers per row.

| Column | Meaning |
|---|---|
| p₀ | Start modulus, dividing P |
| R | Start residue modulo p₀ |
| q | Factor multiplying increments on the second set of positions |
| mask | Integer whose set bits give the first set of positions, numbered from 0 |
| j | Choice of the first group’s total increment in its residue class modulo q |
| S | Sum of the multipliers, dividing M |

The original search code is unnecessary for verification. The verifier reconstructs every allowed menu, computes the exact attainable moments for both groups, derives the complete intervals guaranteed by each row, and checks their union. No counts, interval endpoints, candidate multipliers or success flags are supplied to the verifier.

See [proof.md](proof.md) for the argument, assumptions and references.
