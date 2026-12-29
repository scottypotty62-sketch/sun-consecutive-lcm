# The exact range of sums in Sun’s consecutive-product LCM problem

[Preprint, 28 pages](article/Sun_consecutive_LCM.pdf) · [TeX source](article/Sun_consecutive_LCM.tex) · [Original question](https://mathoverflow.net/questions/507228) · [Corrected formal target](https://lefttosolve.com/p/mo-507228-c2)

Working preprint by S. Patterson, December 29, 2026. Scott Patterson directed the research. OpenAI Codex developed the proofs, software and manuscript. Additional model runs checked the work in the same environment. Independent review is welcome.

## Claim and scope

For each integer k ≥ 3, consider sums of k positive integers whose least common multiple is the product of k consecutive positive integers. The manuscript gives a computer-assisted proof that these sums are exactly the integers starting at

$$N(k)=k+\sum_{p\le k,\ p\text{ prime}}(p^{v_p(k!)}-1)\le 2^k-2.$$

The proof uses an initial interval, exact periodic covers, and a construction controlling both the sum of the multipliers and their first moment. The number of required numerical checks is finite. The passage from those checks to the universal statement requires the proofs in the manuscript.

The entire theorem has not been formalized in Lean. The [standalone Lean files](kernel/README.md) give exact thresholds 375 and 386 for lengths 10 and 11, a sharp common divisor for positions that can be left unassigned, the divisor approximation arguments for rational inputs in Section 5b, the full arithmetic descent for a supplied schedule in Sections 8 and 9, including the final two-moment correction and the conversion of a valid layout into a block of the fourth hypothesis, and the prime count in Section 10. The companion project reduction also expresses the remaining arithmetic tasks as precise hypotheses. These concern lengths 12–22 and 23 onward. The separate question where the **product** of the summands is prescribed is not part of this theorem.

## Try a sum

From this directory, with Python 3.10 or later and assertions enabled, run any of the following.

~~~sh
python3 construct.py 10 374
python3 construct.py 10 375
python3 construct.py 11 1000000000
python3 construct.py 21 min --json
python3 construct.py 23 factorial+100000000000000 --summary
python3 construct.py 50 factorial+100000000000000000000 --summary
~~~

For example, at length 11 and sum 1,000,000,000 the program gives the following integers.

~~~text
216013 414758400 3888486 1728272 92589 88888320 154325 12963720 62227872 414865920 216083
~~~

The program checks that they add to the requested sum and that their least common multiple is the product of the eleven integers from 30,859 to 30,869. You can check this example with only Python’s standard library.

~~~python
from math import lcm, prod
x = [216013, 414758400, 3888486, 1728272, 92589, 88888320,
     154325, 12963720, 62227872, 414865920, 216083]
assert len(x) == 11 and min(x) > 0 and sum(x) == 10**9
assert lcm(*x) == prod(range(30859, 30870))
~~~

The demonstration tool accepts lengths 3 through 8192 and nonnegative decimal inputs up to 60,000 digits. It also accepts min, sun, factorial and factorial+ followed by a nonnegative integer. With --json the large integers are decimal strings. With --summary it omits the list of summands. Inputs outside the practical range are not a limitation of the mathematical theorem. Large inputs can take substantial time and memory. Above the initial interval from length 50 the program compiles a C++17 helper and uses GMP to check the actual product and lcm. Keep all directories together. This is a command-line utility for trusted local use.

## Reproduce the arithmetic

Use a fresh unpacked copy on 64-bit Linux. You will need Bash, GNU coreutils, Python 3.10 or newer, a C++17 compiler supporting unsigned 128-bit integers, and GMP with its C++ headers, typically g++ and libgmp-dev. The arithmetic checks need no web access. Keep Python assertions enabled. The largest finite replays can take a long time. The script makes temporary copies and returns a nonzero status on failure.

~~~sh
sha256sum --quiet --check SHA256SUMS
bash run_all.sh
~~~

For individual stages give one argument to run_all.sh. The default combines the six main selections. The two optional selections are separate.

| Selection | What to inspect |
| --- | --- |
| 3-13 | [Small cases](small/README.md), the first interval and direct residue checks |
| 14-20 | Interval certificates and period lifting |
| 21 | [60,526 rows](small/replay21/README.md) and 730,048,140,803,520,000 covered residues |
| 22 | [Last finite cover](small/replay22/README.md) |
| 23-49 | [23–32](integer/SCALING.md) and [33–49](intermediate/EXTENSION.md), including the terminal four-position correction |
| 50+ | [Numerical conditions](tail/README.md) for 50–4095 and supporting estimates for the uniform proof |
| examples | Illustrative constructed tuples at the intermediate lengths |
| gmp | Alternative cyclic-gap check, sharing the rest of the numerical conditions |

The main checks use the hypotheses of specific mathematical lemmas. A passing log is not an independent certification of those lemmas. The uniform part from length 4096 includes three initial dyadic ranges and a proof by inequalities for every subsequent range.

## Separate checks and examples

~~~sh
bash review-small/run.sh small
bash referee/run.sh
bash referee/examples.sh
python3 -B witness/test.py
python3 -B constructor/rebuild.py integer
python3 -B constructor/rebuild.py intermediate
python3 -B constructor/test.py
~~~

- [Second check through 22](review-small/README.md) uses a separate arithmetic implementation with the supplied parameters.
- [Numerical audit from 23 onward](referee/REPORT.md) describes the independent gap, valuation and schedule calculations. The examples use the certified rank bounds and permit a reversed orientation only for cyclic nets. Replacing these bounds by locally faster choices can invalidate later cutoffs.
- [Witness recovery through 22](witness/README.md) and the precomputed 103 and 128 schedules for lengths 23–49 support the demonstration tool. The rebuild commands recompute those schedules from the source inequalities and compare the results. Examples test individual sums. They play no role in proving coverage.
- [Lean sources and logs](kernel/README.md) use Lean 4.33.1 with Mathlib as pinned by the project. Check one file at a time. The two formal short-length covers and the main arithmetic replay use different encodings. At eleven they even use different periods.

## Sources

Section 14 lists earlier contributions. This work builds on the minimum and initial range, prior coverage through nine, earlier computations for ten, and a proposed sufficiently-large-length method by @yxchen-leo. References to local scope in [the notes for lengths 10–12](small/replay/sources.md) describe those fixed-length calculations. The large-length argument in this manuscript specifically develops the earlier method. The literature review does not establish priority.

To rebuild the PDF with running heads, run python3 build.py from article/ with pdflatex, the Latin Modern fonts, pypdf and reportlab available. The TeX source also compiles directly without the optional running heads. Build on a copy after checking the distributed hashes.
