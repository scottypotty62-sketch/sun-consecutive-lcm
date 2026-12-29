import SunGroup50_69
import SunGroup70_89
import SunGroup90_109
import SunGroup110_129
import SunGroup130_149
import SunGroup150_169
import SunGroup170_189
import SunGroup190_209
import SunGroup210_229
import SunGroup230_249
import SunGroup250_269
import SunGroup270_289
import SunGroup290_300

/-!
# The complete answer for the consecutive lengths 50 through 300

The interval is assembled from all thirteen checks. Each one proves
the required equivalence for every n. All five denominator bands at
each length have been checked against the same seven cyclic rows.
-/
open Finset
namespace SunFinite

theorem full {k : ℕ} (h50 : 50 ≤ k) (limit : k ≤ 300) : SunExact.ExactAt k := by
  rcases lt_or_ge k 70 with u|h70
  · exact SunTail.exact50_69 k h50 u
  rcases lt_or_ge k 90 with u|h90
  · exact SunTail.exact70_89 k h70 u
  rcases lt_or_ge k 110 with u|h110
  · exact SunTail.exact90_109 k h90 u
  rcases lt_or_ge k 130 with u|h130
  · exact SunTail.exact110_129 k h110 u
  rcases lt_or_ge k 150 with u|h150
  · exact SunTail.exact130_149 k h130 u
  rcases lt_or_ge k 170 with u|h170
  · exact SunTail.exact150_169 k h150 u
  rcases lt_or_ge k 190 with u|h190
  · exact SunTail.exact170_189 k h170 u
  rcases lt_or_ge k 210 with u|h210
  · exact SunTail.exact190_209 k h190 u
  rcases lt_or_ge k 230 with u|h230
  · exact SunTail.exact210_229 k h210 u
  rcases lt_or_ge k 250 with u|h250
  · exact SunTail.exact230_249 k h230 u
  rcases lt_or_ge k 270 with u|h270
  · exact SunTail.exact250_269 k h250 u
  rcases lt_or_ge k 290 with u|h290
  · exact SunTail.exact270_289 k h270 u
  exact SunTail.exact290_300 k h290 (Nat.lt_succ_of_le limit)

theorem explicit (k : ℕ) (lo : 50 ≤ k) (hi : k ≤ 300) (n : ℕ) :
    (∃ r : ℕ, 0 < r ∧ ∃ x : Fin k → ℕ,
      (∀ i, 0 < x i) ∧ (∑ i, x i) = n ∧
      Finset.univ.lcm x = ∏ i : Fin k, (r+i.val)) ↔
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n :=
  full lo hi n

end SunFinite
#print axioms SunFinite.full
#print axioms SunFinite.explicit
