import SunFlex18
import SunIndependent
import SunPrefer

/-!
# The exceptional prime at length 18

The first four lemmas specialize the proof in SunReduction to the one
prime under consideration. Their mathematical attribution is the same
as there. The exceptional site can discard the factor 17 while the
other sites use the original flexible modulus.
-/
namespace SunRelax
open Finset SunBlock SunAdjust SunExact OMA.R_mo_507228_c2_R2
set_option maxHeartbeats 1900000

private lemma two_multiples {k r q : ℕ} {i j : Fin k} (hij : i ≠ j)
    (hi : q ∣ r + i.val) (hj : q ∣ r + j.val) :
    ∃ s : ℕ, 0 < s ∧ s + q ≤ k ∧ q ∣ r + s - 1 := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hq := Nat.le_of_dvd (show 0 < r + j.val - (r + i.val) by omega) (Nat.dvd_sub hj hi)
    exact ⟨i.val + 1, by omega, by omega, by rw [show r + (i.val + 1) - 1 = r + i.val by omega]; exact hi⟩
  · have hq := Nat.le_of_dvd (show 0 < r + i.val - (r + j.val) by omega) (Nat.dvd_sub hi hj)
    exact ⟨j.val + 1, by omega, by omega, by rw [show r + (j.val + 1) - 1 = r + j.val by omega]; exact hj⟩

private lemma carry {n k s q : ℕ} (hs : 0 < s) (ht : s + q ≤ k)
    (hd : q ∣ n + s) (hq : k < 2*q) : q ≤ k % q + n % q := by
  have h : q ≤ n % q + s := by
    by_contra! h'
    have e := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show s < q by omega), Nat.mod_eq_of_lt h'] at e
    omega
  rw [Nat.mod_eq_sub_mod (show q ≤ k by omega),
    Nat.mod_eq_of_lt (show k - q < q by omega)]
  omega

private lemma carry_factor {r k s p e : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hs : 0 < s) (ht : s + p^e ≤ k) (hd : p^e ∣ r + s - 1)
    (hq : k < 2*p^e) :
    0 < (((r-1)+k).choose k).factorization p := by
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at ht hq
    omega
  have hde : p^e ∣ (r - 1) + s := by rw [show r - 1 + s = r + s - 1 by omega]; exact hd
  let b := Nat.log p (r - 1 + k) + e + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (r - 1 + k) < b by dsimp [b]; omega)]
  apply Finset.card_pos.mpr
  exact ⟨e, mem_filter.mpr ⟨mem_Ico.mpr ⟨he, by dsimp [b]; omega⟩, carry hs ht hde hq⟩⟩

/-- If h*d divides the factorial for every h up to half the length,
then every prime below k occurs to sufficient order in the complement. -/
theorem short_prime {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : 
      ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (_hlt : p < k) :
    d.factorization p ≤ ((∏ j ∈ univ.erase i, (r+j.val))).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h
  let e := (r + i.val).factorization p
  have hi : p^e ∣ r + i.val := Nat.ordProj_dvd _ _
  have hj : p^e ∣ r + j.val := (Nat.pow_dvd_pow p hmax).trans (Nat.ordProj_dvd _ _)
  obtain ⟨s,hs,ht,hd⟩ := two_multiples hji hj hi
  have lower (a : ℕ) (ha : p^a ≤ k/2) :
      a + d.factorization p ≤ k.factorial.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), pow_add]
    exact (mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd _ _)).trans
      (hD _ (pow_pos hp.pos _) ha)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  have heq : e + ((∏ j ∈ univ.erase i, (r+j.val))).factorization p =
      k.factorial.factorization p + (((r-1)+k).choose k).factorization p := by
    have eq := congrArg (fun a : ℕ => a.factorization p) (product_identity hr i)
    change ((r + i.val) * (∏ j ∈ univ.erase i, (r+j.val))).factorization p = (k.factorial * ((r-1+k).choose k)).factorization p at eq
    rw [Nat.factorization_mul (by omega) hco.ne', Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne', Finsupp.add_apply,
      Finsupp.add_apply] at eq
    exact eq
  by_cases hb : p^e ≤ k/2
  · have := lower e hb
    omega
  have hc := carry_factor hp hr hs ht hd (by omega)
  have h1 : 0 < e := by
    by_contra! he
    rw [show e = 0 by omega, pow_zero] at ht hb
    omega
  have h2 : p^(e-1) ≤ k/2 := by
    have hmul := Nat.mul_le_mul_left (p^(e-1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel h1] at hmul
    omega
  have := lower _ h2
  omega

theorem reduced_free {r : ℕ} (hr : 0 < r) (i : Fin 18)
    (h : ∀ p : ℕ, p.Prime → p < 18-1 → ∃ j : Fin 18, j ≠ i ∧
         (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    G 18 / 17 ∣ ∏ j ∈ univ.erase i, (r+j.val) := by
  have hm : G 18 / 17 ∣ (18-1).factorial := by decide +kernel
  have hd : 0 < G 18 / 17 := by decide +kernel
  have hD : ∀ h : Fin 10, h.val * (G 18/17) ∣ (18:ℕ).factorial ∨ h.val = 0 := by
    decide +kernel
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · rcases lt_trichotomy p 17 with lt|eq|gt
    · apply short_prime hr (h p hp lt) _ hp (by omega)
      intro t ht tu
      exact (hD ⟨t,by omega⟩).resolve_right ht.ne'
    · subst p
      have eq17 : (G 18 / 17).factorization 17 = 0 := by decide +kernel
      rw [eq17]
      exact Nat.zero_le _
    · have le := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
      have he : (18-1).factorial.factorization p = 0 :=
        Nat.factorization_factorial_eq_zero_of_lt (by omega)
      exact le.trans (he.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime _ hp).le.trans (Nat.zero_le _)

theorem no_charge {r : ℕ} (hr : 0 < r) (avoid : ¬17 ∣ r) (a : Fin 18 → ℕ) :
    ∃ j : Fin 18,
      (∀ i : Fin 18, (r+i.val).factorization 17 ≤ (r+j.val).factorization 17) ∧
        17 ^ (cap j).factorization 17 ∣ a j := by
  obtain ⟨J,mx⟩ := SunStart.choose_max r (by decide : 0 < 18)
  have hit : 17 ∣ r+(J 17).val :=
    gets_power (a:=1) hr (by decide : Nat.Prime 17) mx (by decide)
  have lo : 0 < (J 17).val := by omega
  have hi : (J 17).val < 17 := by omega
  have cheap : ∀ t : Fin 18, 0 < t.val → t.val < 17 → (cap t).factorization 17 = 0 :=
    by decide +kernel
  refine ⟨J 17,mx 17,?_⟩
  rw [cheap _ lo hi,pow_zero]
  exact one_dvd _

def FlexibleAt := ∀ n : ℕ, (18:ℕ).factorial ≤ n → Flex18 18 n (G 18)

theorem exact18 (blocks : FlexibleAt) : ExactAt 18 := by
  apply exact_of_tail (by decide)
  intro n hn
  obtain ⟨r,hr,avoid,a,ha,hm,_,hz⟩ := blocks n hn
  have full : ∀ p : ℕ, p.Prime → p < 18 → ∃ j : Fin 18,
      (∀ i : Fin 18, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (cap j).factorization p ∣ a j := by
    intro p hp lt
    rcases lt_or_ge p 17 with sm|large
    · exact hm _ hp sm
    · have e : p = 17 := by omega
      subst p
      exact no_charge hr avoid a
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
    · exact reduced_free hr i f
    next nt =>
      apply free_divisor hr i
      intro p hp lt
      rcases lt_or_ge p 17 with sm|large
      · exact f _ hp sm
      · have e : p = 17 := by omega
        subst p
        obtain ⟨j,ne⟩ := exists_ne i
        exact ⟨j,ne,(Nat.factorization_eq_zero_of_not_dvd nt).le.trans (Nat.zero_le _)⟩
  · exact d.trans (Nat.gcd_dvd_right _ _)

theorem flex_of_reduced {n : ℕ} (h : Block18 18 n (G 18/17)) : Flex18 18 n (G 18) := by
  obtain ⟨r,hr,avoid,a,ha,hm,tot,eq⟩ := h
  refine ⟨r,hr,avoid,a,?_,hm,tot,eq⟩
  intro i
  refine ⟨(ha i).1,?_⟩
  rcases (ha i).2 with d|⟨d,f⟩|d
  · exact Or.inl d
  · refine Or.inr (Or.inl ⟨d.trans (Nat.lcm_dvd ?_ (Nat.dvd_lcm_right _ _)),f⟩)
    apply dvd_trans _ (Nat.dvd_lcm_left _ _)
    split
    · exact dvd_refl _
    · exact (by decide +kernel : G 18/17 ∣ G 18)
  exact Or.inr (Or.inr d)

end SunRelax
#print axioms SunRelax.exact18
#print axioms SunRelax.flex_of_reduced
