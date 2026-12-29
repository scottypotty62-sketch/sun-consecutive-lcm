import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# The largest common divisor available at every unassigned site

S. Patterson (@scottypotty62-sketch), with OpenAI Codex.
Companion to the consecutive-product LCM manuscript, Lemma 4.
Question by Zhi-Wei Sun, https://mathoverflow.net/questions/507228.
Background on maximum-valuation sites and dense divisors in shifted blocks
includes @xup5 (PR 230227) and @yxchen-leo (notes 2736937, 2736946)
in lefttosolve2/open-math-agents.

The proof uses Kummer's theorem to pay for a repeated prime power above
the half-length. Sharpness comes from the single block beginning at one.
-/

namespace SunFree
open Finset

/-- A position can be left free in the assignment if every short prime
has another position at which its valuation is at least as high. -/
def Free {k : ℕ} (r : ℕ) (i : Fin k) : Prop :=
  ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
    (r + i.val).factorization p ≤ (r + j.val).factorization p

def complement {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  ∏ j ∈ univ.erase i, (r + j.val)

def available {k : ℕ} (r : ℕ) (i : Fin k) : ℕ :=
  Nat.gcd (k - 1).factorial (complement r i)

def Universal (k d : ℕ) : Prop :=
  ∀ (r : ℕ), 0 < r → ∀ i : Fin k, Free r i → d ∣ available r i

theorem product_identity {k r : ℕ} (hr : 0 < r) (i : Fin k) :
    (r + i.val) * complement r i = k.factorial * ((r - 1) + k).choose k := by
  unfold complement
  rw [Finset.mul_prod_erase _ (fun j : Fin k => r + j.val) (mem_univ i)]
  rw [Fin.prod_univ_eq_prod_range (fun j => r + j),
    ← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel hr]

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
theorem short_bound {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : Free r i)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (hlt : p < k) :
    d.factorization p ≤ (complement r i).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h p hp hlt
  let e := (r + i.val).factorization p
  have hi : p^e ∣ r + i.val := Nat.ordProj_dvd _ _
  have hj : p^e ∣ r + j.val := (Nat.pow_dvd_pow p hmax).trans (Nat.ordProj_dvd _ _)
  obtain ⟨s,hs,ht,hd⟩ := two_multiples hji hj hi
  have lower (a : ℕ) (ha : p^a ≤ k/2) :
      a + d.factorization p ≤ k.factorial.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), pow_add]
    exact (mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd _ _)).trans
      (hD _ (pow_pos hp.pos _) ha)
  have hco : 0 < complement r i := Finset.prod_pos (fun _ _ => by omega)
  have heq : e + (complement r i).factorization p =
      k.factorial.factorization p + (((r-1)+k).choose k).factorization p := by
    have eq := congrArg (fun a : ℕ => a.factorization p) (product_identity hr i)
    change ((r + i.val) * complement r i).factorization p = (k.factorial * ((r-1+k).choose k)).factorization p at eq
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

/-- The criterion suffices at every free site in every positive block. -/
theorem universal_of_multiples {k d : ℕ} (hm : d ∣ (k-1).factorial)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial) :
    Universal k d := by
  intro r hr i hi
  refine Nat.dvd_gcd hm ?_
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hm (Nat.factorial_pos _)
  have hco : 0 < complement r i := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < k
    · exact short_bound hr hi hD hp hlt
    have hle := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
    have hzero : (k - 1).factorial.factorization p = 0 :=
      Nat.factorization_factorial_eq_zero_of_lt (by have := hp.pos; omega)
    exact hle.trans (hzero.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime d hp).le.trans (Nat.zero_le _)

/-- Every value h in the lower half of 1,...,k can be avoided by
every assignment, by choosing 2h instead whenever necessary. -/
theorem first_free {k h : ℕ} (hh : 0 < h) (hu : h ≤ k/2) :
    Free 1 (⟨h - 1, by omega⟩ : Fin k) := by
  intro p _ _
  refine ⟨⟨2*h-1, by omega⟩, ?_, ?_⟩
  · intro e
    have := congrArg Fin.val e
    dsimp at this
    omega
  · dsimp only
    rw [show 1 + (h-1) = h by omega, show 1 + (2*h-1) = 2*h by omega]
    exact Nat.factorization_le_factorization_of_dvd_right (dvd_mul_left h 2) hh.ne' (by omega)

/-- A finite characterization independent of r, with necessity witnessed
simultaneously in the first block. -/
theorem universal_iff {k d : ℕ} (hk : 2 ≤ k) :
    Universal k d ↔ d ∣ (k-1).factorial ∧ ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial := by
  constructor
  · intro H
    refine ⟨(H 1 (by decide) _ (first_free (h := 1) (by decide) (by omega))).trans
      (Nat.gcd_dvd_left _ _), ?_⟩
    intro h hh hu
    let i : Fin k := ⟨h-1, by omega⟩
    have hv : d ∣ complement 1 i :=
      (H 1 (by decide) i (first_free hh hu)).trans (Nat.gcd_dvd_right _ _)
    have he := product_identity (by decide : 0 < 1) i
    rw [show 1 + i.val = h by dsimp [i]; omega] at he
    simp only [Nat.sub_self, zero_add, Nat.choose_self, mul_one] at he
    rw [← he]
    exact mul_dvd_mul (dvd_refl h) hv
  · exact fun H => universal_of_multiples H.1 H.2

def halfLcm (k : ℕ) : ℕ := (Icc 1 (k/2)).lcm id

def common (k : ℕ) : ℕ := Nat.gcd (k-1).factorial (k.factorial / halfLcm k)

private lemma half_dvd (k : ℕ) : halfLcm k ∣ k.factorial := by
  apply Finset.lcm_dvd
  intro h hh
  obtain ⟨ha,hb⟩ := mem_Icc.mp hh
  exact Nat.dvd_factorial (m := h) ha (by omega)

/-- The gcd formula gives the greatest such divisor for divisibility. -/
theorem universal_iff_dvd {k d : ℕ} (hk : 2 ≤ k) :
    Universal k d ↔ d ∣ common k := by
  rw [universal_iff hk]
  constructor
  · rintro ⟨hm,hD⟩
    refine Nat.dvd_gcd hm ((Nat.dvd_div_iff_mul_dvd (half_dvd k)).mpr ?_)
    have hd : d ∣ k.factorial := by simpa using hD 1 (by decide) (by omega)
    rw [mul_comm, ← Nat.dvd_div_iff_mul_dvd hd]
    apply Finset.lcm_dvd
    intro h hh
    obtain ⟨ha,hb⟩ := mem_Icc.mp hh
    apply (Nat.dvd_div_iff_mul_dvd hd).mpr
    exact (dvd_of_eq (mul_comm d h)).trans (hD h ha hb)
  · intro hd
    refine ⟨hd.trans (Nat.gcd_dvd_left _ _), ?_⟩
    intro h hh hu
    have hv : h ∣ halfLcm k := Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hh,hu⟩)
    exact (mul_dvd_mul hv (dvd_refl d)).trans ((Nat.dvd_div_iff_mul_dvd
      (half_dvd k)).mp (hd.trans (Nat.gcd_dvd_right _ _)))

theorem common_dvd {k r : ℕ} (hk : 2 ≤ k) (hr : 0 < r) (i : Fin k)
    (hfree : Free r i) : common k ∣ available r i :=
  (universal_iff_dvd hk).mpr (dvd_refl _) r hr i hfree

#print axioms SunFree.universal_iff_dvd
#print axioms SunFree.common_dvd
end SunFree
