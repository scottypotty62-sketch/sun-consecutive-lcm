# Restrictions on the mixed-slope certificate

These are elementary necessary conditions for a cover of the specific kind
defined in `SunRows`. They concern the coefficients in this reduction.
They impose no requirement on other ways of representing sums by numbers
with prescribed least common multiple. The accompanying file SunForced.lean proves
the basic restrictions independently. Its public lemmas include
`SunForced.force`, `at_one`, `at_odd_prime`, `period` and `at_two`.
The final section explains the sharper bound proved in `SunCutoff.lean`
and `SunPeriod13.lean`. The numerical constants can also be checked with
`python3 -B tools/check_bounds.py`.

## Small target residues force an exact coefficient

Fix k ≥ 2, a positive period T, and a hit for a residue z. Denote the
starting modulus and residue by P and R. Write

- Aᵢ = i! (k − 1 − i)!,
- S = ∑ᵢ cᵢ and W = ∑ᵢ i cᵢ,
- Hₚ for the largest power of p at most k.

The definition requires positive integer coefficients cᵢ dividing Aᵢ,
P S dividing T, and z congruent to S R + W modulo P S. For each prime
p < k, the full p-part of Aᵢ must divide cᵢ if gcd(P,Hₚ) divides R+i.

Suppose 0 ≤ z < k. Since W ≥ k(k−1)/2 ≥ z, the congruence implies
W − z = i S for a nonnegative integer i. The bound W ≤ (k−1) S gives
i ≤ k−1. Cancelling S in the congruence now gives P dividing R+i.
Every guard therefore applies at i. Every prime factor of Aᵢ is less
than k, so Aᵢ divides cᵢ. Consequently **cᵢ = Aᵢ**.

Let mₖ = ⌊(k−1)/2⌋! ⌈(k−1)/2⌉!. The ratio Aᵢ₊₁/Aᵢ = (i+1)/(k−1−i)
shows this is the smallest cap. The other k−1 coefficients are positive,
so T ≥ P S ≥ P (mₖ + k−1).

## A primorial restriction at z = 1

If p is a prime with 2p ≤ k, at least one of i and k−1−i is at least p
at every site. Thus p divides every cap. If p does not divide P, all
gcd(P,Hₚ) equal 1 for this prime and the guard makes every cᵢ divisible
by p. Then p divides S, W and the modulus P S, which is impossible for
z = 1. The product Qₖ of the primes at most k/2 therefore divides P at
this residue, by pairwise coprimality.

For any complete cover, the z = 0 bound already gives T ≥ k, so z = 1
is available. In particular Qₖ divides T and T ≥ Qₖ (mₖ + k−1).
Only the modulus of a hit at 1 is asserted to be divisible by Qₖ.

## The odd length 2p − 1

Let p be prime, k = 2p−1 and p not divide P. Only the central cap Aₚ₋₁
is prime to p. Thus the guard forces p to divide every noncentral
coefficient. Consequently W ≡ (p−1) S modulo p. At a small target
residue z the forced identity W − z = i S yields

**z ≡ (p−1−i) S modulo p.**

At length 13 and T = 81,259,200, the following consequences help explain
the search.

- Starting moduli 360 and 180 cannot supply even z = 0, since T/P is
  smaller than the minimum cap 518,400.
- At modulus 120 or 90, the only possible slope for z = 2 is T/P.
  Its proper divisors are too small. The adjacent caps at 5 and 7 are
  604,800, while those at 4 and 8 are 967,680. Hence a forced index
  must be 5, 6 or 7. But T/120 = 677,160 is 1 modulo 7, and T/90 =
  902,880 is −1 modulo 7. Neither slope can satisfy the displayed
  congruence for z = 2 with these indices.
- Thus among the five moduli in the selected certificate, 60 is the
  only possible starting modulus at z = 2. The other moduli contribute
  substantially to coverage elsewhere. The argument does not establish
  that several moduli are essential if one redesigns the certificate.

The inequalities are necessary tests. They do not guarantee realizable
coefficients and do not prove minimality of the selected period.

## A stronger period bound specific to length 13

The theorem `SunCutoff.period_bound` proves the following lower bound
without importing the large certificate data. The accompanying theorem
`SunPeriod13.bounds` imports both this result and the certificate to bound
the minimum and certify the ratio.

**Claim.** Any length-13 cover satisfying `SunRows.Cover` has period
T ≥ 75,473,760. In particular the exhibited period 81,259,200 is less
than 1.077 times the smallest period possible under these specific rules.

It suffices to consider T ≤ 81,259,200. The elementary lower bound already
gives T > 19. Use the three targets z = 1, 11, 19. The small-residue
argument applies to all three because W ≥ 0+1+⋯+12 = 78. The argument
about primes at z = 1 also applies to each of these targets, since they
are coprime to 30. For each hit, therefore,

- W = z + i S, P divides R+i, cᵢ = Aᵢ, and S ≥ 518,412.
- P is a multiple of 30. Write K = T/30 and d = K/S, so d is an
  integer multiple of P/30 and 1 ≤ d ≤ 5.
- P = 30m with 1 ≤ m ≤ 5, so 7 does not divide P. Hence z ≡ (6−i) S modulo 7.

The hit at 1 shows 7 does not divide K. The residues of our three
targets are 1, −3, −2 modulo 7. Choose a target congruent to K or −K.
Since S is nonzero modulo 7, 6−i is congruent to d or −d modulo 7.

For each possible i, the compulsory factors of cⱼ are determined by P
and j−i alone. Indeed gcd(P,Hₚ) divides R+j exactly when it divides j−i.
Call their product Bⱼ. Then Bⱼ divides cⱼ and cⱼ divides Aⱼ. By
symmetry we may use i ≤ 6. Reversing a vector changes the sign of the
centered moment W − i S, so its absolute value is at most 19.

Consider the five possibilities for d.

- For d = 1, i must be 0 or 5. The endpoint cap is too large. For i = 5
  one has P = 30, c₅ = 604,800 and B₁₁ = 1,596,672. Thus
  W ≥ 5·604,800 + 11·1,596,672 > 5·2,708,640 + 19, a contradiction.
- For d = 3 or 4, i is 2 or 3. The smaller of these caps is
  2,177,280, whereas S ≤ 2,708,640/3.
- For d = 5, i is 1 or 4. Even A₄ = 967,680 exceeds 2,708,640/5.
- For d = 2, i is 1 or 4. Only i = 4 is possible. Here P is 30 or 60.
  For P = 30 the compulsory sum is 1,433,240, exceeding
  2,708,640/2. Thus P = 60.

At P = 60 and i = 4 the compulsory vector in site order is

```
(78848, 6237, 7, 7, 967680, 7, 1, 189, 7168, 35, 567, 77, 78848).
```

Its sum is 1,139,671 and its centered moment is 330,024. Write
eⱼ = cⱼ − Bⱼ and E = ∑ eⱼ. Then

```
330005 ≤ 4 e₀ + 3 e₁ + 2 e₂ + e₃ − ∑_{j=5}^12 (j−4) eⱼ ≤ 330043.
```

We show E ≥ 118,225. Since A₀/B₀ = 6,075 is odd, a positive e₀
would already be at least 157,696. Take e₀ = 0. Since A₁/B₁ = 6,400,
the ratio c₁/B₁ is at most 16 or at least 20.

- In the first case e₁ ≤ 93,555. Then 330,005 ≤ 2E+e₁, giving
  E ≥ (330,005 − 93,555)/2 = 118,225.
- In the second case e₁ ≥ 118,503, which suffices on its own.

Consequently S ≥ 1,139,671 + 118,225 = 1,257,896, and
T = 60S ≥ 75,473,760 as claimed. This bound applies to every admissible
set of starting moduli at length 13. It does not establish that the
displayed period is optimal.
