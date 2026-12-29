# Sun LCM, the mixed-slope test at length 12

Scott Patterson with OpenAI Codex. Research material, 29 December 2026.

The goal is exactly `SunRows.Cover 12` from the reduction in this project.
The computational input is separate from the original length-12 tables.
The reduced period comes from the coordinator's mixed-slope search. This
version uses one scaling factor, 126, and certifies all rows directly.

The argument follows the mixed-slope reduction and the Boolean polynomial
method in the accompanying manuscript. See `SunGrids.lean` for the credit
history of related Lean proofs at lengths 9–11. Nothing in the build relies
on an unchecked claim about a table or on the C++ or Python programs below.

## Why the computation implies a cover

For a fixed start class r modulo 120, write A_i = i!(11−i)!. A legal
coefficient is a positive divisor of A_i which is divisible by the complete
p-part of A_i whenever the progression guard applies. For 2, 3 and 5 this
guard requires that r+i be divisible by 8, 3 and 5 respectively. For 7 and
11 it is automatic. The code implements these parts by taking gcd with
256, 81, 25 and 77. The bridge checks the factorial table, all prime parts
and the implications to the actual `SunRows.Guard` definition.

Five positions use explicit coefficients. The other seven have finite
menus of coefficients of the form m_i + 126 x_i. In a high grid let h be
the sum of the x_i and y the sum of i x_i. Using pitch p = 11 n + 1,
where n is the largest requested h, a bit at p h + y records this choice.
The initial bit at zero is shifted by (p+i) x_i for each menu option and
the shifted words are combined by bitwise OR. Bits may be discarded.
Since 0 ≤ y ≤ 11 h, if the resulting position is p h₀ + y₀ with h₀ ≤ n
and y₀ < p then h = h₀ and y = y₀. In particular a carry cannot create a
spurious positive. Only the bits used by the certificate need to be present.

For a choice of five fixed coefficients and a high slice, let S be the
total coefficient sum, and W the first moment with high increments removed.
Membership at y certifies a moment W + 126 y. Independently for each placement
we test that 120 S divides T = 19,800,000, that S ≤ 11!, and that
7(a + 18 j) is congruent to S r + W modulo 120 S. The covered bits are
exactly translates by j of valid high masks in channel a. Adding y to j
increases the represented residue by 126 y.

The multiplier 7 has inverse 5,657,143 modulo T. Thus 18 channels a from 0
to 17, each covering j from 0 to 1,099,999, suffice for every residue.
The kernel checks the union in each channel with one cyclic wrap. Each
reversed grid and repeated placement is verified in its own right.
No symmetry shortcut is trusted.

The selected certificate has 118 grids before reversal, 236 oriented grids,
1,226 oriented slices, 9,222 oriented low tuples and 37,622 placements.
These counts describe the generated data, not hypotheses of the theorem.

## Independent regeneration

The Lean modules contain all the arithmetic inputs. The search and rendering
scripts under `tools/` are optional for verifying those inputs. To regenerate
the 15 grid files, the source index and the 18 channel files, run from an
empty scratch directory with SRC pointing at this directory.

```sh
g++ -std=c++17 -O3 -D_GLIBCXX_ASSERTIONS "$SRC/tools/search.cpp" -o search
./search 120 165000 126 1400 2 5 10 0 > selected.txt
python3 -B "$SRC/tools/render.py" selected.txt
for f in *.lean; do cmp "$f" "$SRC/$f" || exit 1; done
```

The search ranks masks heuristically, then greedily selects placements at
decreasing thresholds for the number of newly covered residues. Its
floating-point ranking influences which witnesses are found. Python
reconstructs their low tuples, checks the high supports with integer shifts
and checks every residue channel before emitting Lean. Slight ranking
changes on another platform can produce different candidate files. A
candidate is usable only after the Lean checks pass.

## Lean build

In the companion environment use Lean 4.33.1 and the same mathlib snapshot
as `SunRows.lean`. Build `SunRows` and its transitive dependencies first.
Point `LEAN_PATH` at that directory and the mathlib dependencies, then run
`./kernel.sh` from this directory. The modules are listed in dependency
order in `order.txt`. The final statement is `SunTwelve.cover : SunRows.Cover 12`
in `Sun12.lean`. This is one component of the full question. It does not
establish the other lengths or the complete theorem.

The split allows the large data checks to use just Lean's core library.
`TwelveBridge` imports `SunRows`. It is independent of the actual certificate.
`TwelveComplete` links the 18 channel proofs. `Sun12` applies the bridge.
Numerical facts use `decide +kernel`. Check `STATUS.md` in this directory
for the actual tested modules, times, peak RSS and any unresolved steps.
