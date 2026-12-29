# An interval cover for Sun’s LCM questions at length 21

For k = 21, the threshold is 282868. The 60526-row table covers all 730048140803520000 residues in a common period. An initial interval calculation reaches the start of the infinite tail. These are computer-assisted results at a fixed length. There is no claim of Lean verification or a proof for arbitrary k.

## Replay

Run `sh run.sh` for a complete Python-only replay or use `python3 verify.py k21.tsv`. The verifier uses Python 3.10 or later and requires no external packages, solver, compiler or network access. The shell script replaces its own logs. The direct command prints its results without changing any input file.

For a faster replay, run `sh run-fast.sh` with a C++17 compiler, the GMP library and its C++ headers available. It compiles `moments.cpp` as `moments` and invokes the same verifier with `--fast`. Only the sum-and-moment function changes. The included fast replay log was generated this way. The CPU figures in the Python progress lines omit the helper process.

The input table is split across `k21.tsv`, `k21-002.tsv`, `k21-003.tsv`, `k21-004.tsv`, `k21-005.tsv`. Both commands load the numbered continuation files automatically. Keep the files in the same directory.

The header gives k, P and M. Subsequent rows have thirteen integer fields plus optional pairs of fields.

| Field | Meaning |
|---|---|
| p₀ | Row modulus, dividing P |
| R | Reduced start residue |
| a11, a13 | Optional class restrictions at 11 and 13 |
| q, Q | Two scales with q dividing Q |
| lowmask, midmask | Position sets given by binary masks, starting at bit zero |
| t, y, h | Required sums of normalized increments in the low, middle and high groups |
| count | Number of additional position and divisor pairs |
| optional pairs | Each gives a zero-based position and a stronger required divisor |
| S | Total coefficient sum, dividing M |

A zero class mask gives no additional restriction. For each nonzero mask a_p with p equal to 11 or 13, divide the row modulus by p once to obtain the reduced modulus. Use all starts r modulo p₀ that are congruent to R modulo the reduced modulus and that meet every active class restriction. Each such restriction requires bit (−r modulo p) of a_p to be set. The high positions are those in neither of the two position masks.

The verifier reconstructs all start classes and the associated coefficient menus, recomputes attainable moments, and checks coverage. No interval endpoints or search results are trusted. See [proof.md](proof.md) for details.
