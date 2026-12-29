import Sun13
import SunCutoff

/-!
# Bounds on the least period of a length-thirteen certificate

The restriction to the exact rules of SunRows.Hit is essential.
The constants say nothing about other proofs of the LCM problem.
-/

namespace SunPeriod13
open SunRows SunThirteen

def admissible (T : ℕ) : Prop :=
  0 < T ∧ ∀ z : ℕ, z < T → Hit 13 T z

theorem upper : admissible 81259200 := by
  refine ⟨by decide, ?_⟩
  intro z _
  let v := z*69650743%81259200
  have hi : v < 81259200 := Nat.mod_lt _ (by decide)
  have eq : z ≡ 7*v [MOD 81259200] := by unfold Nat.ModEq; dsimp [v]; omega
  rcases complete_ok complete v hi with h | ⟨u,hu,e⟩
  · exact covered_hit eq h
  · apply SunRows.reflect (covered_hit (Nat.ModEq.refl _) hu)
    apply Nat.dvd_of_mod_eq_zero
    unfold Nat.ModEq at eq
    omega

theorem bounds : ∃ T : ℕ, admissible T ∧ (∀ U, admissible U → T ≤ U) ∧
    75473760 ≤ T ∧ T ≤ 81259200 ∧ 1000*81259200 < 1077*T := by
  classical
  have exists_one : ∃ T : ℕ, admissible T := ⟨81259200,upper⟩
  let t := Nat.find exists_one
  have ht : admissible t := Nat.find_spec exists_one
  have hm : ∀ u : ℕ, admissible u → t ≤ u := fun _ h => Nat.find_min' exists_one h
  have lo : 75473760 ≤ t := SunCutoff.period_bound ht.1 ht.2
  exact ⟨t,ht,hm,lo,hm _ upper,by omega⟩

#print axioms SunPeriod13.bounds
end SunPeriod13
