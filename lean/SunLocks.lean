import SunJoin23
import SunJoin24
import SunJoin25
import SunJoin26
import SunJoin27
import SunJoin28
import SunJoin29
import SunJoin30
import SunJoin31
import SunJoin32
import SunRoute35
import SunRoute36
import SunRoute37
import SunRoute38
import SunRoute39
import SunRoute40
import SunRoute41
import SunRoute42
import SunRoute43
import SunRoute44
import SunRoute45
import SunRoute46
import SunRoute47
import SunRoute48
import SunRoute49
import SunDozen
import SunKeepFifty

/-!
# Ranges assembled in the fourth checkpoint

Each certified length covers all targets. The proof for lengths at least
35 retains the full block conclusions, so these proofs work with the
original H4 reduction.
-/
namespace SunLocks
open OMA.S_mo_507228_c2 Finset

theorem early {k : ℕ} (l : 23 ≤ k) (u : k ≤ 32) : SunExact.BlockAt k := by
  by_cases e23 : k = 23
  · subst k; exact SunAdjust.at23
  by_cases e24 : k = 24
  · subst k; exact SunAdjust.at24
  by_cases e25 : k = 25
  · subst k; exact SunAdjust.at25
  by_cases e26 : k = 26
  · subst k; exact SunAdjust.at26
  by_cases e27 : k = 27
  · subst k; exact SunAdjust.at27
  by_cases e28 : k = 28
  · subst k; exact SunAdjust.at28
  by_cases e29 : k = 29
  · subst k; exact SunAdjust.at29
  by_cases e30 : k = 30
  · subst k; exact SunAdjust.at30
  by_cases e31 : k = 31
  · subst k; exact SunAdjust.at31
  have e : k = 32 := by omega
  subst k; exact SunAdjust.at32

theorem late {k : ℕ} (l : 35 ≤ k) (u : k ≤ 49) : SunExact.BlockAt k := by
  by_cases e35 : k = 35
  · subst k; exact SunCases.at35
  by_cases e36 : k = 36
  · subst k; exact SunCases.at36
  by_cases e37 : k = 37
  · subst k; exact SunCases.at37
  by_cases e38 : k = 38
  · subst k; exact SunCases.at38
  by_cases e39 : k = 39
  · subst k; exact SunCases.at39
  by_cases e40 : k = 40
  · subst k; exact SunCases.at40
  by_cases e41 : k = 41
  · subst k; exact SunCases.at41
  by_cases e42 : k = 42
  · subst k; exact SunCases.at42
  by_cases e43 : k = 43
  · subst k; exact SunCases.at43
  by_cases e44 : k = 44
  · subst k; exact SunCases.at44
  by_cases e45 : k = 45
  · subst k; exact SunCases.at45
  by_cases e46 : k = 46
  · subst k; exact SunCases.at46
  by_cases e47 : k = 47
  · subst k; exact SunCases.at47
  by_cases e48 : k = 48
  · subst k; exact SunCases.at48
  have e : k = 49 := by omega
  subst k; exact SunCases.at49

theorem onward {k : ℕ} (hk : 35 ≤ k) : SunExact.BlockAt k := by
  rcases le_or_gt k 49 with h|h
  · exact late hk h
  exact SunKeep.blocks h

theorem proved {k : ℕ} (hk : 3 ≤ k)
    (h : k ≤ 12 ∨ (23 ≤ k ∧ k ≤ 32) ∨ 35 ≤ k) :
    SunExact.ExactAt k := by
  rcases h with low|⟨l,u⟩|high
  · exact SunDozen.short hk low
  · exact SunExact.from_blocks hk (early l u)
  · exact SunExact.from_blocks hk (onward high)

theorem formula (k : ℕ) (hk : 3 ≤ k) (h : k ≤ 12 ∨ (23 ≤ k ∧ k ≤ 32) ∨ 35 ≤ k)
    (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  proved hk h n

theorem except_two (a : SunExact.BlockAt 33) (b : SunExact.BlockAt 34) :
    OMA.R_mo_507228_c2_R2.H4 := by
  apply SunKeep.h4
  intro k l u
  by_cases high : 35 ≤ k
  · exact onward high
  by_cases small : k ≤ 32
  · exact early l small
  rcases (show k = 33 ∨ k = 34 by omega) with rfl | rfl
  · exact a
  · exact b

end SunLocks
#print axioms SunLocks.except_two
#print axioms SunLocks.early
#print axioms SunLocks.late
#print axioms SunLocks.onward
#print axioms SunLocks.formula
