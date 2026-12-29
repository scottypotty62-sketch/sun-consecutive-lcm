# Sun LCM, independent review for k ≥ 50

Prepared 29 December 2026 for Scott Patterson with OpenAI Codex. Internal research materials. The mathematical audit found no substantive gap in this range. It is not a human referee report or a machine verification of the full conjecture.

The Lean proofs **SunLong.exact_large** and **SunMid.exact_mid** characterize all sums at every length at least 301. Read **MIDDLE.md** for the interval proof from 301 through 4095. Read **LONG.md** for its alternative argument and **REPORT.md** for the ordinary proof review. **STATUS.md** records the precise formal coverage. The executable checks below work from the manuscript formulas and raw data only. They do not need the authors’ search scripts, verification programs or logs.

## Findings

| Check | Result |
|---|---|
| Cyclic nets | 72 rows, 50,401,681 divisor mantissas, 7,318,861 occupied buckets |
| Finite ratio nets | 33 rows, giving 210 oriented tests together with the cyclic nets |
| Lengths 50–4095 | 4,046 distinct lengths, 5 scale choices each, 20,230 successful paths |
| Replay | 9,516,925 scalar transitions, compressed to 313,477 runs, longest path 985 steps |
| Rank improvement | Used on 446,966 steps where the basic binomial cap alone failed |
| Dyadic blocks | 54, 58 and 62 pairs for starting lengths 4096, 8192 and 16384 |
| Remaining lengths | Uniform argument in the report, with exact checks of base inequalities |

The last line is a proof by bounds and induction. The large finite samples in uniform.log serve only as diagnostics.

## Reproduction of the exact numerical checks

Use a 64-bit Linux system with Python 3.10 or later, GCC with C++17 and unsigned 128-bit integers, and GMP with C++ headers (libgmp-dev on Debian). No Python packages are required. Keep assertions enabled. The environment variable should point to the reviewed version of the repository's research/sun-lcm directory. The input reader checks the SHA-256 of tail/nets.json and tail/dyadic.json before use.

```sh
export SUN_LCM=/path/to/research/sun-lcm
python3 -Bu uniform.py
python3 -Bu cross.py
python3 -Bu variant.py
```

The first command recomputes dyadic ratios, the universal base estimates, the polynomial difference and other inequalities. The second checks all cyclic bucket extrema, finite ratio hypotheses and path transitions. The third checks the exact integer budgets and edge cases for the alternative argument. It uses the largest possible initial cap as a diagnostic. Compare the results with uniform.log, cross.log and variant.log. To generate a new copy of all paths by independent search, run

```sh
python3 -Bu schedules.py --paths replay.paths
gzip -cd paths.gz | cmp replay.paths -
sha256sum replay.paths
```

The uncompressed digest should be `1654364f3e5f3d15a8adaa8c61c953e1a6b03fea6ed4577c38cbb22270cfb156`. No output from cmp means the paths match exactly. Python prints the last (k,d) maximizing path length. C++ prints the first. This is a tie.

The checks use two scalar implementations. **schedules.py** constructs an explicit path for each choice of length and dyadic scale. **cross.py** supplies those choices and the raw table to **rerun.cpp**, which independently checks the scalar constraints using GMP with integer roots and divisions. **certificates.py** checks the ratio chains in Python and uses **buckets.cpp** to certify the cyclic nets without sorting. Each cyclic row contains the precision, an unused field, the low and high exponents and a list of factor and multiplicity pairs. Only the first precision field is relied on, and this value is tested directly.

A path row gives the length, scale and terminal cap. Every remaining token gives a signed one-based row index followed by a colon and repetition count. A negative index denotes the reciprocal orientation. At each repetition the verifier recomputes the current cap, step type, available site count, required precision and the capacity bound. There is no assumption that the schedule is optimal. The ordinary argument treating every admissible sum is also necessary.

## Lean

Build the Lean sources in order with Lean 4.33.1 and the mathlib environment of the main Sun project. Include the current directory and the main project modules on LEAN_PATH. The directly imported companion modules are UnboundedNets, DyadicNets, SunDefects, SunSelection, SunInitial and SunFill. Compile these with their full dependencies first. Commands for the checked modules at this checkpoint are

```sh
for m in TowerBands TowerPrefix TowerPack TowerBounds SunTower \
  LongCore LongFactor LongSlope LongSites LongAdjacent LongEdges \
  LongGeometry LongPlan LongLayout SunLong
do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
```

The .log files record the printed axiom dependencies. No native decision tactic or external oracle is used. The integer construction modifies the manuscript's choice of centers while preserving the required ratio and capacity specifications. See STATUS.md for the extent of formal coverage.


## What the proof covers

In the notation of the main project, SunLong.block proves the coefficient construction at every target at least k factorial for k ≥ 4096. SunLong.exact_large then gives SunExact.ExactAt k, equivalently

$$
\forall n\in\mathbb N,\quad
  \mathrm{sumWithLcm}(k,n)\iff
  k+\sum_{p\mid k!,\ p\text{ prime}}(p^{v_p(k!)}-1)\le n.
$$

This implies both parts of the LCM question in that range, using the separate estimate on the endpoint from SunBase. The related question on products of summands is outside the scope of this proof.


## The finite bridge

The separate modules for lengths 50 and above prove SunTail.finish. Its exact input hypotheses are in TailStatement.lean. It converts a scalar schedule, rank bounds and numerical budgets into the full characterization at that length. Divisor-net certificates and arithmetic for individual lengths are supplied separately.

After the preceding modules and the companion modules SunRankStart and SunShortInit, run

```sh
for m in TailAPI TailScalar TailStatement TailDigits TailRank TailNested TailPlace \
  TailShares TailGeometry TailRun TailLayout TailBridge
do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
```

The seven directory gives reproducible, independent scalar path generation and arithmetic replay for 50–300, using the same seven cyclic rows for the entire range.


## Thirteen bands

After the bridge and the companion modules SunCensus and SunCycle025, include the cyclic modules on LEAN_PATH and run

```sh
for m in MidScalar MidPath MidDigital MidCosts MidRank MidLadders MidBand MidRows MidLow SunMid
do
  lean -j1 -DautoImplicit=false -DrelaxedAutoImplicit=false -o "$m.olean" "$m.lean" || exit 1
done
python3 -Bu middle.py
```

SunMid.exact_mid uses the same exact sum criterion as SunLong.exact_large. Its proof covers every length between 301 and 4095 inclusive, over arbitrary sums. The last command rechecks the endpoint witnesses and individual budgets in Python. Compare the result with middle.log. See MIDDLE.md for the estimates and the scope of this check.

## Supplement for shorter lengths

The divisor-profile supplement is documented in profiles_note.md. It certifies one arithmetic component of the construction for shorter lengths and is separate from the scope of the independent audit in REPORT.md. See STATUS.md for the specific lengths included. Before the modules listed in profile_order.txt, compile SunProfileKernel, SunProfileJoin, SunProfileSound, SunRebase and SunPairing from the sibling midreview project, including their dependencies. The companion SunFields module and related length-specific modules supply the proof that each site can use one of the certified grids. The main project supplies the common modulus and prime assignment.
