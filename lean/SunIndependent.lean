import SunBase
import SunRows

/-!
# From a certificate at just one length to the full half-line at that length

The local copies of the private auxiliary results and the residue lifting
argument are from SunReduction.lean, with the same provenance. In particular,
the slot cap argument follows @para1lel and related work there. This version
has no dependencies on H1 through H4, or on other lengths. The direct
block-to-sum proof does not require an upper bound on the target.
-/

open Finset OMA.S_mo_507228_c2 OMA.R_mo_507228_c2_R2
namespace SunExact

def ExactAt (k : ℕ) : Prop := ∀ n, sumWithLcm k n ↔ first k ≤ n

theorem exact_of_tail {k : ℕ} (hk : 3 ≤ k)
    (tail : ∀ n, k.factorial ≤ n → sumWithLcm k n) : ExactAt k := by
  intro n
  refine ⟨lower_bound, fun hn => ?_⟩
  rcases le_total k.factorial n with h|h
  · exact tail n h
  · exact (band (h.trans (factorial_le_end (by omega)))).mpr hn

theorem slotCap_dvd_W {k t : ℕ} (i : Fin k) :
    (i.val.factorial * (k-1-i.val).factorial) ∣ ∏ j ∈ univ.erase i, (t + j.val) := by
  classical
  let s1 : Finset (Fin k) := univ.filter (fun j : Fin k => j.val < i.val)
  let s2 : Finset (Fin k) := univ.filter (fun j : Fin k => i.val < j.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase i := by
    ext j
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq
      rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h
      have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      omega
  rw [← hunion, Finset.prod_union hdisj]
  apply mul_dvd_mul
  · have hprod1 : ∏ j ∈ s1, (t + j.val) = t.ascFactorial i.val := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : m < k then ⟨m, h⟩ else i)
      · intro m hm
        have hmi : m < i.val := Finset.mem_range.mp hm
        have hmk : m < k := hmi.trans i.isLt
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]
        exact hmi
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k := (Finset.mem_range.mp hm1).trans i.isLt
        have h2 : m2 < k := (Finset.mem_range.mp hm2).trans i.isLt
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        exact heq
      · intro j hj
        have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val, Finset.mem_range.mpr hji, ?_⟩
        simp [j.isLt]
      · intro m hm
        have hmk : m < k := (Finset.mem_range.mp hm).trans i.isLt
        simp [hmk]
    rw [hprod1]
    exact t.factorial_dvd_ascFactorial i.val
  · have hprod2 : ∏ j ∈ s2, (t + j.val) = (t + i.val + 1).ascFactorial (k - 1 - i.val) := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : i.val + 1 + m < k then ⟨i.val + 1 + m, h⟩ else i)
      · intro m hm
        have hmr : m < k - 1 - i.val := Finset.mem_range.mp hm
        have hmk : i.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]
        omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : i.val + 1 + m1 < k := by have := Finset.mem_range.mp hm1; omega
        have h2 : i.val + 1 + m2 < k := by have := Finset.mem_range.mp hm2; omega
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        omega
      · intro j hj
        have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : i.val + 1 + (j.val - i.val - 1) < k := by omega
        simp only [dif_pos hmk]
        ext; dsimp only; omega
      · intro m hm
        have hmk : i.val + 1 + m < k := by have := Finset.mem_range.mp hm; omega
        simp only [dif_pos hmk]
        omega
    rw [hprod2]
    exact (t + i.val + 1).factorial_dvd_ascFactorial (k - 1 - i.val)

private lemma top_power {k r p : ℕ} (hr : 0 < r) (hp : p.Prime) (hk : 0 < k) (j : Fin k)
    (hmax : ∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    p ^ Nat.log p k ∣ r + j.val := by
  let q := p ^ Nat.log p k
  have hq : 0 < q := pow_pos hp.pos _
  have hle : q ≤ k := Nat.pow_log_le_self p hk.ne'
  let i : Fin k := ⟨q - 1 - (r-1) % q, by have := Nat.mod_lt (r-1) hq; omega⟩
  have hz : q ∣ r + i.val := by
    apply Nat.dvd_of_mod_eq_zero
    have he : r + i.val = (r-1) + (i.val+1) := by omega
    rw [he, Nat.add_mod, Nat.add_mod_mod]
    have hh : (r-1) % q + (i.val+1) = q := by
      dsimp [i]
      have := Nat.mod_lt (r-1) hq
      omega
    rw [hh, Nat.mod_self]
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr
    (((hp.pow_dvd_iff_le_factorization (by omega)).mp hz).trans (hmax i))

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

theorem at_length (k n : ℕ) (hk : 0 < k) (hn : k.factorial ≤ n)
    (h : SunRows.Cover k) :
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i) * r + (∑ i, a i * i.val) = n := by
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
  refine ⟨r,hr,a,fun i => ⟨(ha i).1, (ha i).2.trans (slotCap_dvd_W i)⟩,?_,hm,hz'⟩
  intro p hp hpk
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩, mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) hne
  have mx (i : Fin k) : (r+i.val).factorization p ≤ (r+j.val).factorization p :=
    hj i (mem_univ i)
  refine ⟨j,mx,mask p hp hpk j ?_⟩
  exact ((heq.add_right j.val).dvd_iff (Nat.gcd_dvd_left _ _)).mp
    ((Nat.gcd_dvd_right _ _).trans (top_power hr hp (by omega) j mx))

theorem from_cover {k : ℕ} (hk : 3 ≤ k)
    (rows : SunRows.Cover k) : ExactAt k := by
  apply exact_of_tail hk
  intro n hn
  obtain ⟨r,hr,a,ha,hm,_,hz⟩ := at_length k n (by omega) hn rows
  refine ⟨r,hr,fun i => a i*(r+i.val),
    fun i => Nat.mul_pos (ha i).1 (Nat.add_pos_left hr _), ?_,
    lift_coefficients (by omega) hr a ha hm⟩
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  exact hz

theorem from_blocks {k : ℕ} (hk : 3 ≤ k)
    (blocks : BlockAt k) : ExactAt k := by
  apply exact_of_tail hk
  intro n hn
  obtain ⟨r,hr,a,ha,hm,_,hz⟩ := blocks n hn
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

end SunExact

#print axioms SunExact.from_cover
#print axioms SunExact.from_blocks
