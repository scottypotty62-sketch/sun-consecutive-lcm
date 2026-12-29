import SunReduction
import SunBlock

/-!
# Exact first value, with no deferred hypotheses

This file and its companion SunExact.lean are a private integration test for
Scott Patterson, with OpenAI Codex, 29 December 2026. Provenance of the
foundations appears in SunReduction.lean. None of the block certificates
above length eleven is assumed in the results printed at the end of this file.
-/

open Finset OMA.S_mo_507228_c2 OMA.R_mo_507228_c2_R2
namespace SunExact

def first (k : ℕ) : ℕ :=
  k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)

def endpoint (k : ℕ) : ℕ := ∑ i ∈ range k, k.factorial / i.factorial

theorem first_pos {k : ℕ} (h : 0 < k) : 0 < first k :=
  Nat.add_pos_left h _

theorem pow_bound (k : ℕ) (h : 3 ≤ k) : 2^k - 2 ≤ k.factorial := by
  have upper (j : ℕ) (hj : 3 ≤ j) : 2^j ≤ j.factorial + 2 := by
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ a ha ih =>
        have hf : 2 ≤ a.factorial :=
          Nat.le_trans (show 2 ≤ Nat.factorial 3 by decide) (Nat.factorial_le ha)
        have ht := Nat.mul_le_mul_right a.factorial (show 3 ≤ a+1 by omega)
        rw [pow_succ, Nat.factorial_succ]
        omega
  exact Nat.sub_le_iff_le_add.mpr (upper k h)

theorem bound (k : ℕ) (h : 3 ≤ k) : first k ≤ 2^k - 2 :=
  minimum_le_threshold k h

theorem factorial_le_end {k : ℕ} (h : 0 < k) : k.factorial ≤ endpoint k := by
  have t := single_le_sum (f := fun i : ℕ => k.factorial / i.factorial)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr h)
  simpa [endpoint] using t

theorem band {k n : ℕ} (hi : n ≤ endpoint k) :
    sumWithLcm k n ↔ first k ≤ n :=
  ⟨lower_bound, fun lo => factorial_band k n lo hi⟩

theorem minimum {k : ℕ} (h : 3 ≤ k) :
    sumWithLcm k (first k) ∧ ∀ n : ℕ, sumWithLcm k n → first k ≤ n := by
  have hi := (bound k h).trans ((pow_bound k h).trans (factorial_le_end (by omega)))
  exact ⟨(band hi).mpr (le_refl _), fun _ => lower_bound⟩

theorem threshold_eq {k N : ℕ} (hk : 3 ≤ k)
    (h : ∀ n, sumWithLcm k n ↔ N ≤ n) : N = first k :=
  le_antisymm ((h (first k)).mp (minimum hk).1) (lower_bound ((h N).mpr (le_refl N)))

def G (k : ℕ) : ℕ :=
  Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id)

def BlockAt (k : ℕ) : Prop := ∀ n : ℕ, k.factorial ≤ n →
    SunBlock.Block k n (G k)

theorem block_interface : H4 = SunBlock.ByBlocks := rfl

theorem by_blocks (h : ∀ k : ℕ, 23 ≤ k → BlockAt k) : H4 := by
  rw [block_interface]
  intro k hk _ _ _ n hn _
  exact h k hk n hn

end SunExact

#print axioms SunExact.minimum
#print axioms SunExact.threshold_eq
#print axioms SunExact.band
#print axioms SunExact.by_blocks
