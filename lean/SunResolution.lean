import SunAfter14
import Sieve15Final
import SunComplete16
import SunJoin17
import SunJoin18
import SunJoin19

/-! # Exact coverage of positive sums with a consecutive-product LCM

The equality below is the full set equality, including the lower endpoint.
There is no assumption about the product of the summands.
-/
namespace SunResolution
open Finset OMA.S_mo_507228_c2

theorem proved {k : ℕ} (hk : 3 ≤ k) : SunExact.ExactAt k := by
  by_cases e15 : k = 15
  · subst k
    exact SunExact.from_cover (by decide) SunFifteen.cover
  by_cases e16 : k = 16
  · subst k
    exact SunExact.from_cover (by decide) SunBands.complete16
  by_cases e17 : k = 17
  · subst k
    exact SunAdjust17.at17
  by_cases e18 : k = 18
  · subst k
    exact SunAdjust18.at18
  by_cases e19 : k = 19
  · subst k
    exact SunExact.from_blocks (by decide) SunAdjust19.at19
  exact SunAfter14.proved hk (by omega)

theorem formula (k : ℕ) (hk : 3 ≤ k) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  proved hk n

theorem answers : Question := by
  apply SunAfter14.remaining
  intro k lo _
  exact proved (by omega)

theorem original : ∀ k : ℕ, 2 < k →
    (∀ n : ℕ, 2 ^ k - 2 ≤ n → sumWithLcm k n) ∧
    (∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n) :=
  answers

end SunResolution
#print axioms SunResolution.formula
#print axioms SunResolution.original
