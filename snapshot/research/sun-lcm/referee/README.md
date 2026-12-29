# Arithmetic cross-checks for lengths 23 and above

The replay here checks the integer and intermediate rounding plans, the four-site correction, all finite large-length schedules, and the numerical ingredients of the uniform estimates. Read [REPORT.md](REPORT.md) for the mathematical arguments, scope and assumptions. The smaller lengths have their own progression replays.

## How to run

Use 64-bit Linux with Python 3.10 or later, Bash, a C++17 compiler named g++ supporting unsigned 128-bit arithmetic, and GNU MP with its C++ development headers. Keep assertions enabled. The scripts use no network access. Run from this directory in a complete copy of the companion archive.

~~~sh
sha256sum --check SHA256SUMS
bash run.sh
~~~

By default the script expects integer, intermediate and tail as sibling directories. To use a different location, pass the archive root to the runner.

~~~sh
bash run.sh /path/to/archive
~~~

The runner builds executables and intermediate files in a temporary directory and removes them on exit. Allow several minutes, with timings depending on hardware. A successful run ends with **PASS referee arithmetic cross-checks**. The supplied [reference.log](reference.log) records a complete run. The printed counts and margins make comparisons possible. Logs serve as diagnostics and are never read by the verifier.

## What is independent

* **correction.cpp** searches directly for the four positive divisors without bitsets or parity transformations. It checks both correction ranges and the extreme residual moments.
* **prepare.py** derives the coefficient capacities from prime-power counts. **octave.cpp** reconstructs the gap profiles by doubling surviving divisors and merging them with newly entering odd divisors.
* **verify_paths.py** imports the archive’s integer and intermediate routines to propose parameters, affine bounds and scale selections. It then tests those choices separately, using the reconstructed profiles. It checks state coverage, offset valuations and prices, share bounds for every allowed site, transitions, terminal caps and the required resource counts.
* **net_rows.py** checks the ratio ladders from tail/nets.json and passes the cyclic data and ratio products to **tail_schedule.cpp**. This independently tests exact cyclic extrema and finds complete schedules by scanning legal nets with exact GMP arithmetic.
* **infinite.py** verifies the small numeric thresholds, the dyadic ladders from tail/dyadic.json, the degree-eight polynomial identity and the arithmetic used to establish the large-length estimates. The unbounded argument also requires the mathematical induction in the manuscript and report.

The computations share the plan tables, divisor certificates and mathematical construction. The supplementary tests do not by themselves prove the theorem in a proof assistant. A separate Codex context prepared them during the same project. Independent human review remains welcome.

## Optional explicit examples

The second runner constructs actual tuples for 49 selected targets at 18 lengths between 50 and 4,096. It uses the same directory convention as run.sh.

~~~sh
bash examples.sh
~~~

In **examples.py** each length is tested at the factorial and at a second target chosen so that the first successful denominator is 31. Lengths up to 160 get a third target, the factorial times 2¹⁷³ plus one. The script constructs the assigned and free coefficients, follows the advance schedule using the rank lower bounds, rounds to actual divisors and performs the mixed-radix correction. It divides the odd factors into two groups and matches products from their divisor lists to find a divisor in the required interval. Ratio ladders are traversed in reverse. Only cyclic nets may use a reflected orientation. In that orientation the algorithm rounds the reciprocal and divides back.

The C++ helper **block.cpp** computes each complementary gcd by modular prefix and suffix products. It then multiplies out the actual terms, checks the sum and compares the lcm by a balanced tree against the exact product. At lengths through 100 Python also recomputes these quantities directly. The [examples.log](examples.log) file gives bit lengths of the resulting integers and schedule details. These are illustrative calculations. The finite and uniform proofs rely on the inequalities checked by run.sh and the arguments in the paper.

The optional example generator also returns a concrete tuple when called by the archive’s construct.py script. The same schedule restrictions apply in both uses.
