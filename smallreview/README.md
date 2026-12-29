# Sun LCM, independent finite audit for lengths 3 through 22

Research review. All 20 lengths passed the independent arithmetic checks. I found no mathematical gap in the audited progression argument. The interval computations reconstructed all 96,776 supplied rows at lengths 14 through 22. This directory audits the weighted-progression argument and its finite applications in Sections 3, 3b and 4 of `article/Sun_consecutive_LCM.tex`, with supporting checks for Sections 1 and 2. See [MANIFEST.md](MANIFEST.md) for current results. A pass means independent arithmetic coverage with the methods below. Formal verification in Lean has separate scope.

## Inputs and independence

The argument, row formats and search parameters came from the manuscript and its explanatory text under `small/replay*/`. The replay is new code. It does not run the authors' verification programs or use their computed supports, logs or interval unions. I built the ordinary arithmetic checks from the definitions and input rows before consulting any of the existing verifier implementations. After a first restricted pass at 13 I checked the usage of the fifth search parameter against the search code, as detailed below. An additional test at 10 and 11 separately reads raw grid parameters from the Lean sources. Numerical claims in the manuscript are comparison targets. Length 13 uses the 359 search choices in `small/replay13/plan.tsv`. Lengths 14–22 use the supplied raw TSV row parameters, including all five parts for length 21. These results test the certificates, with reuse of the original search choices. No claim about independence of discovery, historical priority, the product variant, or lengths above 22 follows from these checks.

## Mathematical audit

Let each of the k terms be xᵢ = cᵢ(r+i) at positions i from 0 to k−1, with r positive. Write Aᵢ = i!(k−1−i)! and Wᵢ for the product of the block away from i. The two consecutive segments of lengths i and k−1−i have products divisible by their respective factorials. Consequently Aᵢ divides Wᵢ. Each choice cᵢ dividing Wᵢ ensures xᵢ divides the full product.

For a prime p, maximize vₚ(r+i). Every other p-part of r+j divides j−i because it divides both r+i and r+j. Multiplying over j ≠ i bounds the p-part of Wᵢ by the p-part of Aᵢ. The reverse inequality already follows from divisibility. Including that full p-part of Aᵢ in cᵢ therefore gives an entry with the complete p-part of the block. For p ≥ k there is at most one multiple in the block. This proves the exact LCM, including ties at the maximum. For p < k the block contains a multiple of the largest power H of p at most k. With r ≡ R modulo P, every maximizing position passes gcd(P,H) ∣ R+i. Requiring the corresponding prime powers at every passing position is sufficient. Taking the union of the required factors across several starts is safe.

The finite reduction in Section 2 is consistent. For i ≠ j, a common divisor of xᵢ and xⱼ divides cᵢcⱼ|j−i| by a linear combination. If all cᵢ divide A, shifting r by A lcm(1,…,k−1) changes both entries by multiples of that bound. The same bound holds after the shift, so pairwise gcds are unchanged. Their values determine product divided by LCM prime by prime. The conclusion uses a bounded-slope witness and imposes no necessity claim on general representations. The computations here use the more direct start classes above.

Put S = ∑ cᵢ and Z = ∑ i cᵢ. Then Z < (k−1)S by positivity at index zero. A congruence n ≡ SR+Z modulo PS with n ≥ (k−1)S makes (n−Z)/S a positive integer of the correct class, even at equality in the lower bound. Under reversal the new start class is −R−(k−1), the moment becomes (k−1)S−Z and the residue becomes its negative. All interval conventions below are half open. In particular the negatives of [x,y) form [1−y,1−x) before reduction, including both endpoint corrections.

The lower bound on the sum follows by assigning each prime power in k! to a summand that supplies it. The sum of increments beyond 1 of the assigned powers is at most the product of the powers minus 1. The powers plus enough 1s attain the bound. The initial interval in Section 1 follows by ordering the permitted digits and testing that each gap is no more than the length of the interval already covered. The code also checks these digit conditions at every length. The progression tail joins this initial interval whenever (k−1)S ≤ k!. The first two lengths with larger tails receive separate direct checks.

## How to reproduce the arithmetic replay

Use a Unix shell with GNU C++17 and Python 3.10 or later. The audit host used GCC 14.2 and Python 3.12.16. From this directory set `TOP` to the path of the manuscript project ending in `research/sun-lcm`. The following commands keep binaries and scratch files local. CPU measurements depend on the machine. The arithmetic driver builds its own executables and runs serially. No Lean executable is needed for these checks.

```bash
sha256sum --check CHECKSUMS.sha256
bash audit.sh ../snapshot/research/sun-lcm
```

`audit.sh` checks the source data hashes, rebuilds the programs and runs each test. It fails if any length is incomplete. The runs recorded in this snapshot were executed by component, with independent CPU-intensive jobs overlapping on two cores. Evidence logs retain component timings. The scratch files and binaries can be deleted after a run.

### First lengths

At 3–7, `early.py` uses uᵢ = gcd(P,R+i) and the larger cap lcm(Aᵢ, ∏ⱼ≠ᵢ uⱼ), which divides Wᵢ. At 8 and 9 it uses Aᵢ. All indices maximizing vₚ(uᵢ) are guarded since truncation at vₚ(P) preserves every maximizer. The program enumerates divisor menus and attainable moments with Python integer bitsets, replicating each arc over the common period. Small sums before the progression bound at lengths 3 and 4 are checked directly by enumerating unordered tuples with the exact LCM for starts 1 and 2 at length 3, and start 1 alone at length 4.

At 10–13, `mixed.cpp` factors a two-variable Boolean polynomial product, splitting positions into two scales, and joins complementary totals. For each low moment X the column X mod q receives all translated high moments Y+⌊X/q⌋, with the fixed moment offset included in X. Flattening the columns yields a bitset of the achieved moments. Start shifts, period copies and final checks of positive or reflected membership cover a common period. At 10 and 11, the outer group uses scale 7, and the central four or three positions use explicit recursion. At 12 the two candidate outer scales are 168 and 126. Sites 5 and 6 and the three remaining sites with the most legal choices up to 4,000 form the unscaled group, with a combined increment at most 1,600. The first two slopes leave 62 residues. The trial at slope 216,000 and scale 168 already fills these. The final two slopes are optional in this recomputation. At 13, all positions except 6 carry a factor of 7. For each S, put c₀′ = S mod 7. Enumerate c₆ ≡ c₀′ mod 7, treat 6c₀′ as a fixed offset and divide all remaining contributions by 7. This is equivalent to multiplying every residue by the inverse of 7 modulo 1,555,200,000, a permutation commuting with negation. The code checks the inverse and uses the same permutation at every slope.

The fifth column L in the length-13 search plan limits each individual normalized unscaled increment. The group has a total allowance of 2L. A first independent pass used the stricter total limit L and left 10,120 residues. I checked the search-parameter convention in `small/replay13/cover13.cpp` where the menu restriction and group limit are specified separately. With the intended bounds, all residues were covered. The sixth search column gives discovery counts and is ignored by the verifier. I recommend making the two limits explicit in the description of column five in `small/replay13/README.md`.

The additional check in `grids.py` reads the outer menus and central tuples in `kernel/SunTen.lean` and `kernel/SunEleven.lean`. It matches the grid identifiers to the corresponding row declarations. It then independently recomputes all supports using the guarded divisors and actual center entries. In particular, the alternative length-11 check here uses slope 42,000. All 2,405 central quadruples at 10 and 1,027 central triples at 11 have partners. The positive residues alone already cover the entire respective periods of 453,600 and 2,520,000. This is arithmetic validation of the data. Building the Lean files is a separate test.

### Largest lengths

For each row at 14–22, `rows.cpp` computes Aᵢ as a product of distances and the required prime powers from scratch. For 21 and 22 it expands the two start masks, accumulates every required p-part over the starts, and checks supplemental divisibility conditions. In a group of scale b the baseline mᵢ is the least common multiple of the required divisor and b. Every d dividing Aᵢ/mᵢ gives an admissible normalized increment (d−1)mᵢ/b. Unused large increments may be omitted. The specified totals give a direct check of the slope identity. Signed 64-bit arithmetic would be unsafe at length 22 because 21! exceeds even the unsigned range. The factorial caps, baseline sums, weighted sums and slope products here use 128-bit unsigned arithmetic, with checked conversions to smaller types.

The engine in `poly.hpp` evaluates the product of factors with monomials at (a,ia) for each allowed normalized increment a. A Boolean monomial at (s,z) means some tuple of the included positions attains sum s and moment z. Multiplying by one more factor gives this invariant by induction. Suffix feasibility in s prunes the product. Subtracting the minimum active position from all weights just shifts the final moment back by that position times the target. Two scratch arrays store bitsets over z, including padding for whole-word shifts.

For sets U,V and base q, each residue a in [0,q) yields quotients h with qh+a in U. Intersect, over a, the unions of V+h. A resulting index j certifies all q moments qj+a in U+qV. Repeated identical quotient lists may be collapsed. Applying the test twice works at scales 1,q,Q, because the second test at relative scale Q/q supplies Q/q consecutive complete blocks of size q. The final interval includes the baseline moment. Retaining only the longest intervals can lose witnesses but can never create one. For lengths needing the full lists, `full.sh` removes the longest-twelve filter in a private build, and uses a run limit of 999,999 in the subsequent Python program. This exceeds every row length for the supplied data.

`union.py` groups translated and reflected intervals by stride PS. It checks the least common multiple of the strides, row count, largest slope and number of slopes against the documented figures. A greedy choice of period ladder affects work only. At any lift d to fd it copies the remaining intervals f times. At fixed period, a stride may remove classes only when it divides that period. After every subtraction a separate prefix measure checks the number removed and verifies that the remainder is disjoint from the deleted classes. An empty final remainder proves coverage. The verification does not require materializing a bitset of the 8,030,501,557,182,720,000 classes at length 22.

For length 20, `prune.cpp` selects a shorter list from all reconstructed runs. The process first lifts untreated intervals to compatible periods, then greedily marks the intervals used to remove them. The score used to schedule those operations can change the result size without affecting the verification. `compact.py` checks that every retained interval occurs verbatim in the original reconstruction, with identical slope and starts, before rerunning the exact Python coverage check. The Python sweep verifies the period divisibilities and exact uncovered counts after each lift. Empty lists are allowed for rows that play no role in the shorter cover. The selection algorithm itself is outside the trust boundary. The reconstruction for length 20 was called `tmp/f20` during a concurrent trial. Its digest must match `tmp/r20` in the selector log.

The smaller covers in the manifest are an optional compression test. The selected length-20 cover is already part of the main check. After `audit.sh` has built the row files, the command below reproduces the additional verified selections. At length 21 the main replay with two retained runs per row is the verified result in this snapshot.

```bash
bash compact.sh 14 15 16 17 18 19 22
```

## Further checks

`sample.py` independently recomputes selected rows with Python integer bitsets, direct enumeration of congruence cycles at each prime and explicit divisibility tests for each candidate increment. It checks every retained interval on each sampled row. It traces back coefficients at the ends and midpoint of the longest retained interval. For each supported start it checks positive and reversed tuples, both at a low positive representative and after a shift by more than 10¹⁸ periods. At each point it recomputes the actual LCM and sum residue. This supplement covered 49 sampled rows and 6,824 of their intervals, with 756 explicit LCM tests. The primary arithmetic replay uses every input row.

`uniontest.py` compares 2,200 random small periodic examples under two different processing orders to direct enumeration of the residues, with a fixed seed.

The auxiliary stress test `selftest.cpp` compares 1,400 polynomial products in five orders and a multi-target version with ordinary finite sets. Another 800 instances compare complete blocks, two-column joins, cyclic lifts and endpoint reflection with direct enumeration. The recorded run used address and undefined-behavior instrumentation. Leak detection was disabled because the process tracer in the working environment is incompatible with LeakSanitizer.

```bash
mkdir -p tmp
g++ -std=c++17 -O1 -Wall -Wextra -D_GLIBCXX_ASSERTIONS \
  -fsanitize=address,undefined -fno-omit-frame-pointer selftest.cpp -o tmp/test
ASAN_OPTIONS=quarantine_size_mb=48:detect_leaks=0 UBSAN_OPTIONS=halt_on_error=1 tmp/test
```

## Interpretation

These checks concern a specific finite data set. The executables assume those bounded inputs. They rely on ordinary arithmetic, program correctness, the compiler and runtime. Independent reimplementation reduces shared implementation risk but does not replace a kernel-checked proof. The input search can be incomplete because only attained moments are needed. In particular, failure after restricting the retained runs or permitted grids calls for a broader replay and does not establish a counterexample.

## Local Lean development

`SunLocal.lean` imports the companion module `SunRows`. It proves soundness of one-site support updates, disjoint joins, complete-block compression including repeated scales, and extraction of a `SunSupports.Span` from a contiguous set of bits. `SunTables.lean` adds a finite sparse table interface and a way for many low residues to share the same short list of quotient witnesses. The generator retains only the states needed by a requested block, tracing them backward from the final support.

The following two demonstrations were checked by the Lean kernel with the standard axioms. Both intervals exclude the translation by slope times start. Each is a single block taken from the interior of the longest run in that row. Rows are numbered from 1 after the header.

| Theorem | Length | Data row | Slope | Moment interval | States | Transitions |
|---|---:|---:|---:|---|---:|---:|
| `Demo21.supported` | 21 | 11,146 | 974,160 | [13,495,907, 13,495,985) | 108 | 185 |
| `Demo22.supported` | 22 | 7,407 | 195,804,000 | [2,356,555,730, 2,356,560,371) | 181 | 410 |

At 22, scales 1, 91 and 4,641 produce 4,641 consecutive moments in one proof. The generator supplies untrusted natural-number bitsets. The kernel checks every required transition for the chosen masks and coefficients. These examples certify local moments only. They leave the connection from these particular masks to the start guards and the complete global covers outside this local formalization. The generic local lemmas and both examples contain no native evaluation or admissions. Their checked axiom dependencies appear in `evidence/`.

The generated Lean files are included. The first two commands below regenerate them. In the original working environment the last command uses the local build helper. In a separately prepared Lean environment use the companion `SunRows.olean`, its dependencies and the corresponding Mathlib release on LEAN_PATH. Build the four modules in the indicated order with automatic implicit arguments disabled.

```bash
python3 -B compress.py 21 11146 --name Demo21
python3 -B compress.py 22 7407 --name Demo22
../env/checklean SunLocal SunTables Demo21 Demo22
```

The largest local example reported about 2.03 GiB peak resident memory, including shared imported modules. A complete conversion of the 96,776 rows to formal proofs would require further compression and resource testing.
