import SunLayout
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# The block conditions in the large-length LCM construction

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Supplement to Sections 8 and 9 on Sun's question
https://mathoverflow.net/questions/507228.

The result is for one target n. The fixed rows include the sites
reserved for prime maxima. A variable site can use any positive
divisor of its modulus. We impose the sufficient complementary-product
test there. No final coefficient vector is an input to this theorem.
-/

namespace SunBlock
open Finset SunDigits SunSchedule SunTotals SunLayout

def available {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  Nat.gcd (k-1).factorial (∏ t ∈ univ.erase i, (r+t.val))

def cap {k : ℕ} (i : Fin k) : ℕ :=
  i.val.factorial * (k-1-i.val).factorial

/-- A certificate that the fixed entries already protect all prime maxima. -/
def Protected (k r : ℕ) (fixed : List Row) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
    (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      ∃ x : ℕ, (j.val,x) ∈ fixed ∧ p ^ (cap j).factorization p ∣ x

/-- The conclusion has exactly the form of the block required by H4 of the
companion reduction. The argument does not need the intermediate
free-site disjunct, so the value of the common divisor G₀ is immaterial. -/
def Block (k n G₀ : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ c : Fin k → ℕ,
    (∀ i, 0 < c i ∧ (c i ∣ cap i ∨
      (c i ∣ Nat.lcm G₀ (cap i) ∧
        ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
          (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
      (50 ≤ k ∧ c i ∣ available r i))) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ c j) ∧
    (∑ i, c i) ≤ (k-1).factorial ∧
    (∑ i, c i) * r + (∑ i, c i * i.val) = n

theorem build {k n r G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (fixed : List Row) (hk : 50 ≤ k) (hr : 0 < r)
    (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B)
    (perm : (fixed.map Prod.fst ++ (layout G z j ds ms).map Slot.site).Perm
      (List.range k))
    (already : ∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed →
      0 < x ∧ (x ∣ cap i ∨ x ∣ available r i))
    (flex : ∀ s ∈ layout G z j ds ms, ∀ i : Fin k, i.val = s.site →
      s.modulus ∣ available r i)
    (guarded : Protected k r fixed)
    (small : mass fixed + mass (base (layout G z j ds ms)) + R ≤ (k-1).factorial)
    (target : (n : ℤ) = ↑((mass fixed + mass (base (layout G z j ds ms)) + R) * r) +
      (moment fixed : ℤ) + (moment (base (layout G z j ds ms)) : ℤ) +
      ((T/2 : ℕ) : ℤ) + B) : ∀ G₀, Block k n G₀ := by
  obtain ⟨c,pin,member,me,mo⟩ := fill fixed digits period plan initial perm
  intro G₀
  refine ⟨r,hr,c,?_,?_,me.trans_le small,?_⟩
  · intro i
    rcases member i with h | ⟨s,hs,e,pos,dvd⟩
    · obtain ⟨pos,allowed⟩ := already i (c i) h
      exact ⟨pos,allowed.imp_right (fun d => Or.inr ⟨hk,d⟩)⟩
    · exact ⟨pos,Or.inr (Or.inr ⟨hk,dvd_trans dvd (flex s hs i e)⟩)⟩
  · intro p hp pk
    obtain ⟨i,hmax,x,hx,dvd⟩ := guarded p hp pk
    refine ⟨i,hmax,?_⟩
    rw [pin i x hx]
    exact dvd
  · apply (Nat.cast_injective (R := ℤ))
    rw [Nat.cast_add,mo,me,target]
    ring

/-- Exact copy of the fourth hypothesis of the reduction, for a
definitional comparison. -/
def HypothesisFour : Prop := ∀ k : ℕ, 23 ≤ k →
    let M := (k-1).factorial
    let L := (Icc 1 M).lcm id
    let A := fun i : Fin k => i.val.factorial * (k-1-i.val).factorial
    let G := Nat.gcd M (k.factorial / (Icc 1 (k/2)).lcm id)
    ∀ n : ℕ, k.factorial ≤ n →
    n < k.factorial + L * (L * (Icc 1 (k-1)).lcm id) →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ A i ∨
        (a i ∣ Nat.lcm G (A i) ∧
          ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
            (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd M (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (A j).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ M ∧
      (∑ i, a i) * r + (∑ i, a i * i.val) = n

def ByBlocks : Prop := ∀ k : ℕ, 23 ≤ k →
    let M := (k-1).factorial
    let L := (Icc 1 M).lcm id
    let G := Nat.gcd M (k.factorial / (Icc 1 (k/2)).lcm id)
    ∀ n : ℕ, k.factorial ≤ n →
    n < k.factorial + L * (L * (Icc 1 (k-1)).lcm id) →
    Block k n G

theorem same : HypothesisFour = ByBlocks := rfl

#print axioms SunBlock.build
#print axioms SunBlock.same
end SunBlock
