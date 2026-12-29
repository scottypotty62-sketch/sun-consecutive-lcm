import SunRelax17
import SunFree18

/-! # A safe block suffices for the exact range at 17

The sole multiple of 13 occurs at an index from 4 through 12. At
that index neither factorial in the slot capacity contains 13.
Every other site can keep the full common divisor.
-/
namespace SunRelax
open Finset SunBlock SunAdjust SunExact OMA.R_mo_507228_c2_R2
set_option maxHeartbeats 1900000
theorem reduced_free17 {r : ℕ} (hr : 0 < r) (i : Fin 17)
    (h : ∀ p : ℕ, p.Prime → p < 17 → p ≠ 13 → ∃ j : Fin 17, j ≠ i ∧
         (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    G 17 / 13 ∣ ∏ j ∈ univ.erase i, (r+j.val) := by
  have hm : G 17 / 13 ∣ (17-1).factorial := by decide +kernel
  have hd : 0 < G 17 / 13 := by decide +kernel
  have hD : ∀ h : Fin 9, h.val * (G 17/13) ∣ (17:ℕ).factorial ∨ h.val = 0 := by
    decide +kernel
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases eq : p = 13
    · subst p
      have eq13 : (G 17 / 13).factorization 13 = 0 := by decide +kernel
      rw [eq13]
      exact Nat.zero_le _
    by_cases lt : p < 17
    · apply short_prime hr (h p hp lt eq) _ hp lt
      intro t ht tu
      exact (hD ⟨t,by omega⟩).resolve_right ht.ne'
    · have le := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
      have he : (17-1).factorial.factorization p = 0 :=
        Nat.factorization_factorial_eq_zero_of_lt (by omega)
      exact le.trans (he.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime _ hp).le.trans (Nat.zero_le _)

theorem no_charge17 {r : ℕ} (hr : 0 < r) (avoid : Sun17Criterion.Safe r) (a : Fin 17 → ℕ) :
    ∃ j : Fin 17,
      (∀ i : Fin 17, (r+i.val).factorization 13 ≤ (r+j.val).factorization 13) ∧
        13 ^ (cap j).factorization 13 ∣ a j := by
  obtain ⟨J,mx⟩ := SunStart.choose_max r (by decide : 0 < 17)
  have hit : 13 ∣ r+(J 13).val :=
    gets_power (a:=1) hr (by decide : Nat.Prime 13) mx (by decide)
  have position := Sun17Criterion.unique avoid (J 13).isLt hit
  unfold Sun17Criterion.Safe at avoid
  have lo : 4 ≤ (J 13).val := by omega
  have hi : (J 13).val < 13 := by omega
  have cheap : ∀ t : Fin 17, 4 ≤ t.val → t.val < 13 → (cap t).factorization 13 = 0 :=
    by decide +kernel
  refine ⟨J 13,mx 13,?_⟩
  rw [cheap _ lo hi,pow_zero]
  exact one_dvd _

def Flexible17 := ∀ n : ℕ, (17:ℕ).factorial ≤ n → Flex17 17 n (G 17)

theorem exact17 (blocks : Flexible17) : ExactAt 17 := by
  apply exact_of_tail (by decide)
  intro n hn
  obtain ⟨r,hr,avoid,a,ha,hm,_,hz⟩ := blocks n hn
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


end SunRelax
#print axioms SunRelax.exact17
