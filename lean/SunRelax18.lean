import SunBlock

/-!
# Relaxed certificates for length 18

The common divisor will lose its factor 17. If the start is prime to 17,
the highest power of this prime must be attained in the interior where
the slot capacity carries no such factor. Thus it need not occupy a fixed
site. The implication is proved separately at length 18 only.
-/
namespace SunRelax
open Finset SunTotals SunBlock

def Protected18 (k r : ℕ) (fixed : List Row) : Prop :=
  ∀ p : ℕ, p.Prime → p < k-1 → ∃ j : Fin k,
    (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      ∃ x : ℕ, (j.val,x) ∈ fixed ∧ p ^ (cap j).factorization p ∣ x

def Block18 (k n G₀ : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ (¬ 17 ∣ r) ∧ ∃ c : Fin k → ℕ,
    (∀ i, 0 < c i ∧ (c i ∣ cap i ∨
      (c i ∣ Nat.lcm G₀ (cap i) ∧
        ∀ p : ℕ, p.Prime → p < k-1 → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
      (50 ≤ k ∧ c i ∣ available r i))) ∧
    (∀ p : ℕ, p.Prime → p < k-1 → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ c j) ∧
    (∑ i, c i) ≤ (k-1).factorial ∧
    (∑ i, c i) * r + (∑ i, c i * i.val) = n

end SunRelax
