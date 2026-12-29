import SunRankBand

/-!
# A prime power bound for all free sites of an interval

If the global owner occurs inside the interval, there is no additional
factor at this prime. Otherwise the one local maximum costs at most k.
-/
open Finset SunLong SunStart
namespace SunRank

variable {k r p a L : ℕ} {J : ℕ → Fin k}

theorem prime_part (hr : 0 < r) (hp : p ∈ k.primesBelow) (mx : Maxima r J)
    (pos : 0 < L) (stop : a+L ≤ k) :
    p ^ (∏ i ∈ Ico a (a+L) \ occupied J, loss k r i).factorization p ≤
      p ^ (((L-1) / p^(k.factorization p)).factorial.factorization p) *
        (if (J p).val ∈ Ico a (a+L) then 1 else k) := by
  let I := Ico a (a+L)
  let S := I \ occupied J
  let g := fun i : ℕ => (loss k r i).factorization p
  have hk : 0 < k := by omega
  have prime := Nat.prime_of_mem_primesBelow hp
  have sub : S ⊆ I := sdiff_subset
  have valid (i : ℕ) (hi : i ∈ I) : i < k := (mem_Ico.mp hi).2.trans_le stop
  have maxo (i : ℕ) (hi : i ∈ I) :
      (r+i).factorization p ≤ (r+(J p).val).factorization p := mx p ⟨i,valid i hi⟩
  have hv : (∏ i ∈ S, loss k r i).factorization p = ∑ i ∈ S, g i :=
    Nat.factorization_prod_apply (fun i hi => loss_ne _ (valid i (sub hi)))
  rw [hv]
  split
  next own =>
    rw [Nat.mul_one]
    have hm := band hr prime stop own maxo S sub
    have hn : (J p).val ∉ S := fun h => (mem_sdiff.mp h).2
      (mem_image_of_mem (fun q => (J q).val) hp)
    rw [erase_eq_of_notMem hn] at hm
    exact Nat.pow_le_pow_right prime.pos hm
  next outside =>
    have ne : I.Nonempty := ⟨a,mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
    obtain ⟨j,hj,mj⟩ := exists_max_image I (fun i => (r+i).factorization p) ne
    have b := band hr prime stop hj mj S sub
    have e : (∑ i ∈ S, g i) ≤ (∑ i ∈ S.erase j, g i) + g j := by
      by_cases t : j ∈ S
      · exact (sum_erase_add S g t).symm.le
      · rw [erase_eq_of_notMem t]
        omega
    have last : p^(g j) ≤ k := by
      have le := loss_le hr (valid j hj) p
      refine (Nat.pow_le_pow_right prime.pos (le.trans (Nat.sub_le _ _))).trans ?_
      have cmp := distance hr prime (maxo j hj)
      have not : j ≠ (J p).val := fun eq => outside (eq ▸ hj)
      have v := valid j hj
      rcases lt_or_gt_of_ne not with t|t
      · exact (Nat.le_of_dvd (by omega : 0 < (J p).val-j) cmp.1).trans (by omega)
      · exact (Nat.le_of_dvd (by omega : 0 < j-(J p).val) cmp.2).trans (by omega)
    refine (Nat.pow_le_pow_right prime.pos e).trans ?_
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right prime.pos b) last

end SunRank
#print axioms SunRank.prime_part
