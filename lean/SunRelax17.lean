import SunBlock
import Sun17Safe

/-! # A single weak site with a reduced modulus at length 17 -/
namespace SunRelax
open Finset SunTotals SunBlock

def Protected17 (k r : ℕ) (fixed : List Row) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → p ≠ 13 → ∃ j : Fin k,
    (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      ∃ x : ℕ, (j.val,x) ∈ fixed ∧ p ^ (cap j).factorization p ∣ x

def Flex17 (k n G₀ : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ Sun17Criterion.Safe r ∧ ∃ c : Fin k → ℕ,
    (∀ i, 0 < c i ∧ (c i ∣ cap i ∨
      (c i ∣ Nat.lcm (if 13 ∣ r+i.val then G₀/13 else G₀) (cap i) ∧
        ∀ p : ℕ, p.Prime → p < k → p ≠ 13 → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
      (50 ≤ k ∧ c i ∣ available r i))) ∧
    (∀ p : ℕ, p.Prime → p < k → p ≠ 13 → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ c j) ∧
    (∑ i, c i) ≤ (k-1).factorial ∧
    (∑ i, c i) * r + (∑ i, c i * i.val) = n

end SunRelax
