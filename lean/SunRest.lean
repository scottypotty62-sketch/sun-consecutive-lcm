import SunCriterion
import SunFold
/-!
# One exceptional payment at lengths 23 to 32

Among the occupied sites choose any one with the largest payment. The
sum of the rest is bounded by one square-root bound and at most one
cube-root bound per prime. This also controls the centered first moment.
-/

namespace SunAdjust
open Finset SunStart SunMiddle SunTotals
set_option maxHeartbeats 1200000

theorem rest {α : Type*} [DecidableEq α] {u v M : ℕ} {s : Finset α}
    {i : α} (f : α → ℕ) (hm : 0 < M) (total : ∏ j ∈ s, f j ∣ M)
    (sq : M < (u+1)*(u+1)) (cube : M ≤ v*v*v)
    (hi : i ∈ s) (top : ∀ j ∈ s, f j ≤ f i) :
    ∑ a ∈ s.erase i, f a ≤ u + s.card*v := by
  rcases (s.erase i).eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,sec⟩ := exists_max_image _ f ne
  obtain ⟨ji,js⟩ := mem_erase.mp hj
  have bd : f j ≤ u := by
    have sub : ({j,i} : Finset α) ⊆ s := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact js
      · exact hi
    have prod := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ f sub).trans total)
    simp only [prod_insert (show j ∉ ({i} : Finset α) by simpa using ji),prod_singleton] at prod
    have pp := (Nat.mul_le_mul_left (f j) (top _ js)).trans prod
    by_contra! h
    exact sq.not_ge ((Nat.mul_le_mul h h).trans pp)
  have small (a) (ha : a ∈ (s.erase i).erase j) : f a ≤ v := by
    obtain ⟨aj,h⟩ := mem_erase.mp ha
    obtain ⟨ai,hs⟩ := mem_erase.mp h
    have sub : ({a,j,i} : Finset α) ⊆ s := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact hs
      · exact js
      · exact hi
    have prod := Nat.le_of_dvd hm ((prod_dvd_prod_of_subset _ _ f sub).trans total)
    rw [prod_insert (by simp [aj,ai]),prod_insert (by simp [ji]),prod_singleton,← mul_assoc] at prod
    have b := (Nat.mul_le_mul (Nat.mul_le_mul_left (f a) (sec _ h)) (top _ hs)).trans
      (prod.trans cube)
    by_contra! big
    have x1 := Nat.pow_lt_pow_left big (by decide : (3:ℕ) ≠ 0)
    rw [show (3:ℕ) = 2+1 by decide, pow_succ, pow_succ (f a) 2, pow_two,pow_two] at x1
    exact x1.not_ge b
  rw [← Finset.add_sum_erase _ f hj]
  apply Nat.add_le_add bd
  calc
    _ ≤ ∑ _a ∈ (s.erase i).erase j, v := sum_le_sum small
    _ = ((s.erase i).erase j).card*v := by simp
    _ ≤ s.card*v := Nat.mul_le_mul_right _ (card_le_card
      ((erase_subset _ _).trans (erase_subset _ _)))

variable {k c P u v : ℕ} {J : ℕ → Fin k}

def Peak (J : ℕ → Fin k) (i : Fin k) : Prop :=
  i ∈ owners J ∧ ∀ j ∈ owners J, payment J j ≤ payment J i

theorem peak_exists (J : ℕ → Fin k) (hk : 3 ≤ k) : ∃ i : Fin k, Peak J i := by
  have yes : (owners J).Nonempty := ⟨J 2,mem_image_of_mem J
    (Nat.mem_primesBelow.mpr ⟨by omega,Nat.prime_two⟩)⟩
  obtain ⟨i,hi,top⟩ := exists_max_image _ (payment J) yes
  exact ⟨i,hi,top⟩

theorem center {i : Fin k} (peak : Peak J i) (price : payment J i ≤ c)
    (bound : k.primeCounting' ≤ P)
    (sq : (k-1).factorial < (u+1)*(u+1)) (cube : (k-1).factorial ≤ v*v*v) :
    Centered (k-1) (c+(u+P*v)) (deviation (k-1) i.val*c+(k-1)*(u+P*v)) (rows J) := by
  have budget := (rest (payment J) (Nat.factorial_pos _) (pay_product J) sq cube
    peak.1 peak.2).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((owner_exact J).trans bound)) u)
  apply centeredOfWeights
  · rw [rows_mass,← add_sum_erase _ _ peak.1]
    exact Nat.add_le_add price budget
  · rw [← add_sum_erase _ _ peak.1]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ price) (le_trans ?_ (Nat.mul_le_mul_left _ budget))
    rw [mul_sum]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by unfold deviation;omega)

end SunAdjust
#print axioms SunAdjust.rest
#print axioms SunAdjust.center
