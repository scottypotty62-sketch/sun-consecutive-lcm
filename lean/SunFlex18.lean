import SunRelax18
/-!
# Keeping the full free modulus except at a multiple of 17

Only one site can be a multiple of 17 in a block starting away from
multiples of 17. We may use the older free divisor elsewhere.
-/
namespace SunRelax
open Finset SunTotals SunBlock

def Flex18 (k n G₀ : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ (¬ 17 ∣ r) ∧ ∃ c : Fin k → ℕ,
    (∀ i, 0 < c i ∧ (c i ∣ cap i ∨
      (c i ∣ Nat.lcm (if 17 ∣ r+i.val then G₀/17 else G₀) (cap i) ∧
        ∀ p : ℕ, p.Prime → p < k-1 → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
      (50 ≤ k ∧ c i ∣ available r i))) ∧
    (∀ p : ℕ, p.Prime → p < k-1 → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ c j) ∧
    (∑ i, c i) ≤ (k-1).factorial ∧
    (∑ i, c i) * r + (∑ i, c i * i.val) = n

end SunRelax
