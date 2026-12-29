import SunAfter14

/-! # A canonical period for the original third hypothesis

This is an equivalence for the progression certificate, not a
necessary condition for unrestricted representations. The lifting step
uses the same calculation as SunIndependent and SunReduction.
-/
namespace SunCanonical
open Finset SunRows SunExact OMA.R_mo_507228_c2_R2

def span (k : ℕ) := (Icc 1 k).lcm id
def width (k : ℕ) := span (k-1).factorial * span k

theorem span_pos (k : ℕ) : 0 < span k := Nat.pos_of_ne_zero
  (lcm_ne_zero_iff.mpr fun i hi => (show 0 < i from (mem_Icc.mp hi).1).ne')

theorem included {a k : ℕ} (ha : 0 < a) (lim : a ≤ k) : a ∣ span k :=
  Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨ha,lim⟩)

def Strict (k n : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ Cap i) ∧
    (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
       p ^ Nat.log p k ∣ r+i.val → p ^ (Cap i).factorization p ∣ a i) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i)*r + (∑ i, a i*i.val) = n

def Fixed (k : ℕ) : Prop :=
  ∀ z : Fin (width k), ∃ R : Fin (span k), ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ Cap i) ∧ Guard (span k) R.val a ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    z.val ≡ (∑ i, a i)*R.val + (∑ i, a i*i.val) [MOD (∑ i, a i)*span k]

private lemma recover_start {n Z S R P : ℕ} (hs : 0 < S) (hz : Z < n)
    (he : n ≡ S * R + Z [MOD S * P]) :
    ∃ r : ℕ, 0 < r ∧ r ≡ R [MOD P] ∧ S*r + Z = n := by
  have hzero : n - Z ≡ S * R [MOD S * P] :=
    Nat.ModEq.add_right_cancel' Z (by rw [Nat.sub_add_cancel hz.le]; exact he)
  have hd : S ∣ n - Z := ((hzero.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _))
  obtain ⟨r,hr⟩ := hd
  rw [hr] at hzero
  refine ⟨r, ?_, Nat.ModEq.mul_left_cancel' hs.ne' hzero, ?_⟩
  · by_contra! h
    rw [show r = 0 by omega, mul_zero] at hr
    omega
  · rw [← hr, Nat.sub_add_cancel hz.le]


theorem lift {k n : ℕ} (hk : 0 < k) (hn : k.factorial ≤ n) (h : Cover k) : Strict k n := by
  obtain ⟨T,ht,all⟩ := h
  obtain ⟨P,R,a,_,_,ha,mask,hm,hd,he⟩ := all (n%T) (Nat.mod_lt n ht)
  let S := ∑ i, a i
  let Z := ∑ i, a i * i.val
  have hs : 0 < S := (ha ⟨0,by omega⟩).1.trans_le
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hz : Z < n := by
    calc
      Z ≤ S * (k-1) := by
        unfold S Z
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (by omega))
      _ < S * k := Nat.mul_lt_mul_of_pos_left (by omega) hs
      _ ≤ (k-1).factorial * k := Nat.mul_le_mul_right _ hm
      _ = k.factorial := by rw [mul_comm, Nat.mul_factorial_pred (by omega)]
      _ ≤ n := hn
  obtain ⟨r,hr,heq,hz'⟩ := recover_start hs hz (((Nat.mod_modEq n T).symm.of_dvd hd).trans he)
  refine ⟨r,hr,a,ha,?_,hm,hz'⟩
  intro p hp lt i hit
  exact mask p hp lt i (((heq.add_right i.val).dvd_iff (Nat.gcd_dvd_left _ _)).mp
    ((Nat.gcd_dvd_right _ _).trans hit))

theorem fixed_of_window {k : ℕ} (hk : 0 < k)
    (h : ∀ z : Fin (width k), Strict k (k.factorial * width k + z.val)) : Fixed k := by
  intro z
  obtain ⟨r,_,a,ha,guard,small,eq⟩ := h z
  let S := ∑ i, a i
  have hs : 0 < S := (ha ⟨0,hk⟩).1.trans_le
    (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have md : S * span k ∣ width k := mul_dvd_mul (included hs small) (dvd_refl _)
  have start : r ≡ r % span k [MOD span k] := (Nat.mod_modEq r _).symm
  refine ⟨⟨r % span k, Nat.mod_lt _ (span_pos _)⟩,a,ha,?_,small,?_⟩
  · intro p hp lt i hit
    have dv : p ^ Nat.log p k ∣ span k :=
      included (pow_pos hp.pos _) (Nat.pow_log_le_self p hk.ne')
    apply guard p hp lt i
    apply ((start.add_right i.val).dvd_iff dv).mpr
    rwa [Nat.gcd_eq_right dv] at hit
  · have ht : k.factorial * width k + z.val ≡ z.val [MOD width k] := by
      show (k.factorial * width k + z.val) % width k = z.val % width k
      simp [Nat.add_mod]
    apply (ht.symm.of_dvd md).trans
    rw [← eq]
    exact (start.mul_left' S).add_right _

theorem cover_of_fixed {k : ℕ} (hk : 0 < k) (h : Fixed k) : Cover k := by
  refine ⟨width k, Nat.mul_pos (span_pos _) (span_pos _),?_⟩
  intro z hz
  obtain ⟨R,a,ha,g,small,e⟩ := h ⟨z,hz⟩
  have hs : 0 < ∑ i, a i := (ha ⟨0,hk⟩).1.trans_le
    (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (mem_univ _))
  exact ⟨span k,R.val,a,span_pos _,R.isLt,ha,g,small,
    mul_dvd_mul (included hs small) (dvd_refl _),e⟩

theorem canonical {k : ℕ} (hk : 0 < k) : Cover k ↔ Fixed k := by
  refine ⟨fun h => fixed_of_window hk ?_,cover_of_fixed hk⟩
  intro z
  have pos : 0 < width k := Nat.mul_pos (span_pos _) (span_pos _)
  apply lift hk _ h
  exact (Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_right _ _)

theorem criterion : H3 ↔ ∀ k : ℕ, 12 ≤ k → k ≤ 22 → Fixed k := by
  rw [asCovers]
  exact ⟨fun h k lo hi => (canonical (by omega)).mp (h k lo hi),
    fun h k lo hi => (canonical (by omega)).mpr (h k lo hi)⟩

theorem remaining (h : ∀ k : ℕ, 15 ≤ k → k ≤ 22 → Fixed k) : H3 := by
  apply SunAfter13.using_covers
  intro k lo hi
  rcases lo.eq_or_lt with e|e
  · subst k
    exact SunCheck14.cover
  exact cover_of_fixed (by omega) (h k e hi)

end SunCanonical
#print axioms SunCanonical.lift
#print axioms SunCanonical.canonical
#print axioms SunCanonical.criterion
#print axioms SunCanonical.remaining
