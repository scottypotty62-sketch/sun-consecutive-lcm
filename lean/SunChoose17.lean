import SunGate17

/-! # Two possible slopes and two kinds of block at length seventeen -/
namespace SunAdjust17
open OMA.S_mo_507228_c2 Finset SunMiddle SunAdjust SunStart SunBlock SunExact SunRelax OMA.R_mo_507228_c2_R2
set_option maxHeartbeats 1900000

theorem ordinary {n : ℕ} (h : Block 17 n (G 17)) : sumWithLcm 17 n := by
  obtain ⟨r,hr,a,ha,hm,_,hz⟩ := h
  refine ⟨r,hr,fun i => a i*(r+i.val),
    fun i => Nat.mul_pos (ha i).1 (Nat.add_pos_left hr _), ?_,
    lift_coefficients (by omega) hr a ?_ hm⟩
  · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact hz
  intro i
  refine ⟨(ha i).1,?_⟩
  rcases (ha i).2 with d|⟨d,f⟩|⟨_,d⟩
  · exact d.trans (slotCap_dvd_W i)
  · exact d.trans (Nat.lcm_dvd (free_divisor hr i f) (slotCap_dvd_W i))
  · exact d.trans (Nat.gcd_dvd_right _ _)


theorem relaxed {n : ℕ} (h : Flex17 17 n (G 17)) : sumWithLcm 17 n := by
  obtain ⟨r,hr,avoid,a,ha,hm,_,hz⟩ := h
  have full : ∀ p : ℕ, p.Prime → p < 17 → ∃ j : Fin 17,
      (∀ i : Fin 17, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ a j := by
    intro p hp lt
    by_cases sm : p ≠ 13
    · exact hm _ hp lt sm
    · have e : p = 13 := by omega
      subst p
      exact no_charge17 hr avoid a
  refine ⟨r,hr,fun i => a i*(r+i.val),
    fun i => Nat.mul_pos (ha i).1 (Nat.add_pos_left hr _), ?_,
    lift_coefficients (by decide) hr a ?_ full⟩
  · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact hz
  intro i
  refine ⟨(ha i).1,?_⟩
  rcases (ha i).2 with d|⟨d,f⟩|⟨_,d⟩
  · exact d.trans (slotCap_dvd_W i)
  · apply d.trans
    refine Nat.lcm_dvd ?_ (slotCap_dvd_W i)
    split
    · exact reduced_free17 hr i f
    next nt =>
      apply free_divisor hr i
      intro p hp lt
      by_cases sm : p ≠ 13
      · exact f _ hp lt sm
      · have e : p = 13 := by omega
        subst p
        obtain ⟨j,ne⟩ := exists_ne i
        exact ⟨j,ne,(Nat.factorization_eq_zero_of_not_dvd nt).le.trans (Nat.zero_le _)⟩
  · exact d.trans (Nat.gcd_dvd_right _ _)



theorem pick {n : ℕ} (hn : (17:ℕ).factorial ≤ n) :
    (∃ r, 0 < r ∧ Sun17Criterion.Safe r ∧ Close 16 n r 47185920 1 1) ∨
    (∃ r, 0 < r ∧ Sun17Criterion.Safe r ∧ Close 16 n r 23592960 1 1) := by
  obtain ⟨r,hr,c⟩ := begin_at (S:=47185920) (by decide) hn (by decide) (by decide)
  by_cases h : Sun17Criterion.Safe r
  · exact Or.inl ⟨r,hr,h,c⟩
  obtain ⟨t,ht,d⟩ := begin_at (S:=23592960) (by decide) hn (by decide) (by decide)
  refine Or.inr ⟨t,ht,?_,d⟩
  unfold Sun17Criterion.Safe at h ⊢
  unfold Close at c d
  have interval : 2*r+7 ≤ t ∧ t ≤ 2*r+9 := by omega
  clear c d
  by_cases z : r % 13 = 0
  · have b : t/13 = 2*(r/13) := by omega
    omega
  · have b : t/13 = 2*(r/13)+2 := by omega
    omega

theorem mask_ok {r : ℕ} {J : ℕ → Fin 17} {i : Fin 17} {x : Cell}
    (hr : 0 < r) (mx : Maxima r J) (pref : Pref r (deviation 16) J)
    (prime : x.p.Prime) (ne : x.p ≠ 13) (owner : J x.p = i)
    (cell : x.good 17 (r+i.val)) : mask17 16 i.val x = true := by
  simp only [mask17,Bool.and_eq_true,decide_eq_true_eq]
  refine ⟨⟨ne,first_ok hr mx pref prime owner cell⟩,?_⟩
  intro eq endpt d
  rw [eq] at owner
  apply cell.2.2
  apply dvd_trans d
  have hit : 16 ∣ r+i.val := by
    rw [← owner]
    exact gets_power (a:=4) hr Nat.prime_two mx (by decide)
  have other (j : Fin 17) (hj : 32 ∣ r+j.val) : 32 ∣ r+i.val := by
    rw [← owner]
    exact gets_from (a:=5) hr Nat.prime_two mx j hj
  by_contra no
  rcases endpt with e|e
  · exact no (other ⟨16,by decide⟩ (by change 32 ∣ r+16;omega))
  · exact no (other ⟨0,by decide⟩ (by change 32 ∣ r+0;omega))

end SunAdjust17
#print axioms SunAdjust17.pick
#print axioms SunAdjust17.mask_ok
#print axioms SunAdjust17.ordinary
#print axioms SunAdjust17.relaxed
