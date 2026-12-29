import SunCanonical
import Sieve15Final
import SunComplete16

/-! The remaining obligation for the particular submitted certificate.
No implication from the exact answer to this stronger test is claimed. -/
namespace SunCertificateScope
open SunCanonical SunRows OMA.R_mo_507228_c2_R2

theorem strict_criterion : H3 ↔ ∀ k : ℕ, 17 ≤ k → k ≤ 22 → Fixed k := by
  constructor
  · intro h k lo hi
    exact criterion.mp h k (by omega) hi
  · intro h
    apply remaining
    intro k lo hi
    by_cases e : k = 15
    · subst k
      exact (canonical (k := 15) (by decide)).mp SunFifteen.cover
    by_cases f : k = 16
    · subst k
      exact (canonical (k := 16) (by decide)).mp SunBands.complete16
    exact h k (by omega) hi

theorem rows : H3 ↔ ∀ k : ℕ, 17 ≤ k → k ≤ 22 → Cover k := by
  rw [strict_criterion]
  exact ⟨fun h k lo hi => (canonical (by omega)).mpr (h k lo hi),
    fun h k lo hi => (canonical (by omega)).mp (h k lo hi)⟩

end SunCertificateScope
#print axioms SunCertificateScope.strict_criterion
#print axioms SunCertificateScope.rows
