import SunGate17

/-! # Two bounds on the costliest remaining site

The second payment cannot exceed either the first payment or the
square-root bound. If five distinct sites are needed on the short
route, all the active primes have distinct owners.
-/
namespace SunCost17
open Finset SunStart SunMiddle SunTotals SunAdjust SunBlock
set_option maxHeartbeats 3600000

theorem second {α : Type*} [DecidableEq α] {u v M : ℕ} {s : Finset α}
    {i : α} (f : α → ℕ) (hm : 0 < M) (total : ∏ j ∈ s, f j ∣ M)
    (sq : M < (u+1)*(u+1)) (cube : M ≤ v*v*v)
    (hi : i ∈ s) (top : ∀ j ∈ s, f j ≤ f i) :
    ∑ a ∈ s.erase i, f a ≤ min u (f i) + s.card*v := by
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
  apply Nat.add_le_add (le_min bd (top j js))
  calc
    _ ≤ ∑ _a ∈ (s.erase i).erase j, v := sum_le_sum small
    _ = ((s.erase i).erase j).card*v := by simp
    _ ≤ s.card*v := Nat.mul_le_mul_right _ (card_le_card
      ((erase_subset _ _).trans (erase_subset _ _)))

variable {k c P u v : ℕ} {J : ℕ → Fin k}

theorem centeredAll {i : Fin k} (peak : Peak J i) (price : payment J i ≤ c)
    (bound : k.primeCounting' ≤ P)
    (sq : (k-1).factorial < (u+1)*(u+1)) (cube : (k-1).factorial ≤ v*v*v) :
    Centered (k-1) (c+(min u c+P*v)) (deviation (k-1) i.val*c+(k-1)*(min u c+P*v)) (rows J) := by
  have budget := (second (payment J) (Nat.factorial_pos _) (pay_product J) sq cube
    peak.1 peak.2).trans (Nat.add_le_add (min_le_min_left u price)
      (Nat.mul_le_mul_right _ ((owner_exact J).trans bound)))
  apply centeredOfWeights
  · rw [rows_mass,← add_sum_erase _ _ peak.1]
    exact Nat.add_le_add price budget
  · rw [← add_sum_erase _ _ peak.1]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ price) (le_trans ?_ (Nat.mul_le_mul_left _ budget))
    rw [mul_sum]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by unfold deviation;omega)


open SunAdjust17

theorem spread {J : ℕ → Fin 17} {r : ℕ} (hr : 0 < r) (safe : Sun17Criterion.Safe r)
    (mx : Maxima r J) (many : ¬ (active J).card ≤ 4) (i : Fin 17) :
    payment J i ≤ 32768 := by
  let U := ((17:ℕ).primesBelow.erase 13)
  have size : U.card = 5 := by decide +kernel
  have same : (U.image J).card = U.card := by
    change (active J).card = U.card
    have h := count17 J
    omega
  have inj := Finset.card_image_iff.mp same
  have one : ∀ p ∈ (17:ℕ).primesBelow, J p = i → p = 13 →
      p ^ (cap i).factorization p = 1 := by
    intro p hp own eq
    subst p
    have hit : 13 ∣ r+i.val := by
      rw [← own]
      exact gets_power (a:=1) hr (by decide : Nat.Prime 13) mx (by decide)
    have pos := Sun17Criterion.unique safe i.isLt hit
    unfold Sun17Criterion.Safe at safe
    have cheap : ∀ t : Fin 17, 4 ≤ t.val → t.val < 13 → (cap t).factorization 13 = 0 :=
      by decide +kernel
    rw [cheap i (by omega) (by omega), pow_zero]
  unfold payment
  by_cases yes : ∃ p ∈ U, J p = i
  · obtain ⟨p,hp,own⟩ := yes
    rw [Finset.prod_eq_single_of_mem p (Finset.mem_filter.mpr ⟨(mem_erase.mp hp).2,own⟩)]
    · have small : ∀ t y : Fin 17, y.val.Prime → y.val ^ (cap t).factorization y.val ≤ 32768 :=
        by decide +kernel
      obtain ⟨l,pr⟩ := Nat.mem_primesBelow.mp (mem_erase.mp hp).2
      exact small i ⟨p,l⟩ pr
    · intro q hq ne
      obtain ⟨hq,oq⟩ := mem_filter.mp hq
      exact one q hq oq (by by_contra neq; exact ne (inj (mem_erase.mpr ⟨neq,hq⟩) hp (oq.trans own.symm)))
  · have all : ∀ p ∈ (17:ℕ).primesBelow.filter (fun p => J p = i), p ^ (cap i).factorization p = 1 := by
      intro p hp
      obtain ⟨hp,h⟩ := mem_filter.mp hp
      exact one p hp h (by by_contra ne; exact yes ⟨p,mem_erase.mpr ⟨ne,hp⟩,h⟩)
    rw [prod_eq_one all]
    decide

end SunCost17
#print axioms SunCost17.spread
#print axioms SunCost17.centeredAll
