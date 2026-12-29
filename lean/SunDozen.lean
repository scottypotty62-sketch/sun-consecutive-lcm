import Sun12
import SunExact

/-!
# Inclusive minimum formula through twelve

The twelfth case is the new progression certificate. The first two groups
come from the earlier short-length modules. The remaining hypothesis for
the original H3 is restricted to the ten lengths 13 to 22.
-/

namespace SunDozen

theorem short {k : ℕ} (hk : 3 ≤ k) (lo : k ≤ 12) : SunExact.ExactAt k := by
  by_cases h : k ≤ 11
  · exact SunExact.short hk h
  have e : k = 12 := by omega
  subst k
  exact SunExact.from_cover (by decide) SunTwelve.cover

theorem complete (h : ∀ k, 13 ≤ k → k ≤ 22 → SunRows.Cover k) :
    OMA.R_mo_507228_c2_R2.H3 := by
  rw [SunRows.asCovers]
  intro k hk hi
  obtain h12 | rest := eq_or_lt_of_le hk
  · subst k
    exact SunTwelve.cover
  exact h k rest hi

end SunDozen

#print axioms SunDozen.short
#print axioms SunDozen.complete
