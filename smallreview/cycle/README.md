# Cyclic divisor certificates for Sun’s LCM problem

Work for Scott Patterson with OpenAI Codex. The seven certificates here concern the divisor approximation needed by the finite schedules. They use the original odd factors in rows 2, 21, 25, 38, 90, 94 and 97 of `tail/nets.json`, numbered from 1. The general formulas below improve the available endpoint by a factor of two before rounding.

## What the kernel proves

Write B for the fixed divisor modulus of a row, and X for its approximation precision. For a row with odd product F and exponents a < b, take

\[
 V=2^b,\quad B=2^{b-a}F,\quad U=\left\lceil F/2^{a+1}\right\rceil.
\]

`SunCycle.Base X U V B` records positivity of X, U and V, the inequality \(B\le 2VU\), and coverage of the entire interval \([V,2V]\) by divisors of B, with downward multiplicative error at most \(1+1/X\). Coverage is stated for rational inputs, as needed by the accompanying scalar formulation.

For any k, G and t satisfying \(k\le 2^t\) and \(B2^t\mid G\), the two consequences are

| Theorem | Conclusion |
|---|---|
| `Base.direct` | `SunTail.Net k G X U V` |
| `Base.reflected` | `SunTail.Net k G X V (2*U)` |

These are conditional on the explicit size and divisibility tests. The cyclic files supply the arithmetic rows. The schedule, the tests selecting rows at individual lengths and the translation to the original LCM problem are separate obligations.

### Why the smaller endpoint works

If \(G\mid D\mid(k-1)!\), write \(D=B2^t m\). Every prime dividing m is at most \(k-1\). The companion lemma `SunNets.cyclic` therefore extends the octave to \([V, 2V\,2^t m]\). Start with one octave, then make t doublings and extend across the remaining smooth factor. The upper endpoint includes the extra factor 2 from the starting octave. Because \(B\le2VU\), that endpoint is at least \(D/U\). This proves the direct orientation.

For the other orientation, apply the reciprocal lemma to \((1+1/X)D/z\). If \(2U\le z\le D/V\), then this transformed point lies in the direct range since \(1+1/X\le 2\). Dividing D by the chosen divisor gives the reflected approximation. For the precise rational interface the proof chooses \(X\lfloor D/V\rfloor\) as the scaled endpoint in the reflected direction, enough for every integer cap in `SunTail.Net`.

## How the finite data are checked

The generator enumerates products d in \([2^a,2^b)\) and scales each by a power of two into \([V,2V)\). It starts from half the largest scaled point. From each point y it takes the greatest available point at most \((1+1/X)y\) and stops when the upper endpoint reaches \(2V\). These choices reduce the number of points needed. The proof does not rely on enumerating all divisors or on an optimal selection.

The kernel tests each retained integer directly. For a first point p it checks positivity, \(p\mid B\) and \(p\le V\). At every transition from y to d it checks positivity, \(B\bmod d=0\), and \(Xd\le(X+1)y\). The last point must reach \(2V\) after extending by the allowed ratio. Each integer is packed in a fixed-width slot. A chunk stores the count, packed word and claimed final integer. The checker decodes the low bits first and checks the endpoint. Long lists are split into short proofs using `SunSegments`. Their matching endpoints compose exactly. Input order and completeness are untrusted.

The generated row files contain their own arithmetic witnesses. They have no dependency on Python, JSON or a compiled external checker. The supplied SHA-256 manifest and input digest serve only to identify the files that were tested.

## Replay

Use the Lean and Mathlib revisions from the companion project, with `DivisorNets.olean` and `TailScalar.olean` already built and Mathlib available on LEAN_PATH. From the extracted directory `smallreview/cycle` run the following command.

```bash
bash replay.sh
```

To reconstruct the untrusted inputs in a scratch copy, use the following command, which expects the original data in the project snapshot.

```bash
python3 -B generate.py 97 90 2 21 38 94 25
```

For example, import `SunCycle097` to obtain `SunCycle.row97`, or import `SunCycles` for all seven. The shape of a direct application is `SunCycle.row97.direct (t:=t) hk hB` with proofs hk and hB of the two side conditions above. Each generated source includes an axiom report.
