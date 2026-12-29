# Sun LCM, a mixed-modulus certificate at length 13

Scott Patterson with OpenAI Codex. Research material, 29 December 2026.

The target is `SunRows.Cover 13`, one step in the mixed-slope reduction.
See `STATUS.md` and `build.tsv` for exactly which Lean modules have passed.
The arithmetic argument and code below are independent of the original
length-13 row plan. The Boolean polynomial method follows the manuscript.
See also the attribution for related length-9 to length-11 grid methods in
`SunGrids.lean` and the length-12 implementation in this research package.

## Arithmetic check

The new common period T is 81,259,200, or 360 times 225,720.
This reduces the original 1,555,200,000 arithmetic period by a factor
of about 19. The selected progressions use starting moduli P in
{60, 90, 120, 180, 360}. Each slope S satisfies P S dividing T. The
coefficients c_i are positive divisors of A_i = i!(12−i)!, and whenever
gcd(P,H) divides R+i for H the largest power of a prime p below 13, the
coefficient at i must contain the full p-part of A_i.

Seven divides every cap apart from A₆. None of these moduli P contains 7,
so every noncentral coefficient must contain 7. The center consequently
has c₆ congruent to S modulo 7. Multiplication by 7 permutes the residues
modulo T, with inverse 69,650,743. We test the target at z = 7 v with
v represented as a + 18 j, 0 ≤ a < 18, 0 ≤ j < 4,514,400.

The choice of P matters particularly near z = 0. If P S divides
S R + W, where W is the first moment, then i = W/S is integral, 0 ≤ i ≤ 12,
and P divides R+i. Every prime part of A_i is then forced, so c_i = A_i.
For example, the single choice P = 360 would require T ≥ 360 A₆ =
186,624,000. Different starting moduli allow different large coefficients
without paying this cost in the common period.

Each grid designates four or five explicit low positions and fixes a baseline
m_i at each remaining site. At a high site, increments are of the form
126 f x_i, where f is a positive integer. The normalized mass h and moment y
are the sums of x_i and i x_i. For requested masses up to n a bit at
(12 n + 1) h + y stores a positive witness. The pitch prevents carries from
a smaller mass into a requested position because y ≤ 12 h.

A low tuple and a high slice determine S and a baseline moment W, with
actual first moment W + 126 f y. The arithmetic check verifies a shift j₀
with 7(a + 18 j₀) congruent to S R + W modulo P S. A high bit y then
supplies j₀ + f y in the channel. The placements can be repeated every
P S / 18 steps. Reversing a coefficient vector supplies the negative phase
by changing the start to −R−12 modulo P. This feeds an opposite channel,
which is read in reverse. In channel zero one extra shift aligns the
self-inverse origin.

The sparse arithmetic certificate consists of 814 distinct high grids,
3,304 high slices, 22,102 low tuples and 110,982 placements before
reflection. Each high mask stores only sufficient positions. Reusing a
verified mask across several low tuples does not require checking any
negative information about the omitted positions.

## Discovery, reconstruction and regeneration

The C++ program is a heuristic witness finder for the fixed constants in
this directory. Its final coverage is checked separately. Python recovers
low tuples from their mass and moment by exact coefficient enumeration.
It then verifies the selected high words and all eighteen channels.
Python can also prune unnecessary menu entries by following positive
bits backwards through the polynomial product, then generate the Lean
arithmetic data. Different C++ floating-point rankings may select different
witnesses. Use `selected.sha256` to check for the same selection as this run.

From an empty scratch directory, with SRC pointing here, use

```sh
g++ -O3 -std=c++17 -march=native -D_GLIBCXX_ASSERTIONS "$SRC/tools/search.cpp" -o search
./search > selected.txt
sha256sum -c "$SRC/selected.sha256"
python3 -B "$SRC/tools/render.py" selected.txt
for f in *.lean; do if [ -f "$SRC/$f" ]; then cmp "$f" "$SRC/$f" || exit 1; fi; done
```

Use Python 3.10 or later with assertions enabled. For a second implementation of
the final cyclic sweep, which marks each orientation and placement explicitly,
run `python3 -B "$SRC/tools/verify.py" selected.txt --full`. Neither C++ nor
Python is part of the Lean inference path.

## Kernel architecture

`ThirteenData` checks legal high menus and the packed high masks.
`ThirteenWire` proves the soundness of two bit operations. Dilation moves
an input bit at y to f y by shifting the upper halves of progressively
smaller blocks. Reversal swaps equal-sized halves at each binary scale.
`ThirteenRows` supplies the data types and periodic tiling algorithm.
`ThirteenDecode` and `ThirteenSound` turn successful checks into coefficient
witnesses and modular congruences. The bridge to `SunRows` uses the
preexisting general reflection theorem in `SunReflect`.

The concrete grid, cell, placement and coverage declarations are checked
separately. Build the included modules in the order in `order.txt` using
`./kernel.sh`. Use Lean 4.33.1 and the same mathlib as the accompanying proof.
For the bridge, build `SunReflect` and its dependencies first and include them
on `LEAN_PATH`. The target final statement is `SunThirteen.cover : SunRows.Cover 13`.
This single length does not settle the remaining lengths.

## The least possible period within the certificate format

The separate note `Necessity.md` and Lean modules `SunForced`,
`SunCutoff` and `SunPeriod13` study the specific assumptions in
`SunRows.Hit`. The main proof above does not need these extra modules.
The theorem `SunPeriod13.bounds` shows that a least admissible period
exists and lies between 75,473,760 and 81,259,200. The exhibited period
is less than 7.7% above the least possible period. Whether it is
optimal remains open in this work.
