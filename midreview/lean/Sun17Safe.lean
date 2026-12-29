/-! The unique multiple of 13 lies at a site from 4 through 12. -/
namespace Sun17Criterion

def Safe (r : Nat) : Prop := 1 ≤ r%13 ∧ r%13 ≤ 9

theorem unique {r i : Nat} (safe : Safe r) (within : i < 17)
    (dv : 13 ∣ r+i) : i = 13-r%13 := by
  unfold Safe at safe
  rw [Nat.dvd_iff_mod_eq_zero] at dv
  omega

#print axioms unique
end Sun17Criterion
