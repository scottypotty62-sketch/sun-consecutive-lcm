import SunRankPrime

/-!
# Product estimate for the free sites of one interval

The exponent of k counts only those primes whose global owner lies
outside the interval. Collisions between owners only improve the bound.
-/
open Finset SunLong SunStart
namespace SunRank

variable {k r a L : ℕ} {J : ℕ → Fin k}

theorem missing (I : Finset ℕ) (J : ℕ → Fin k) :
    (k.primesBelow.filter (fun p => (J p).val ∉ I)).card + (I ∩ occupied J).card ≤
      k.primeCounting' := by
  let inside := fun p => (J p).val ∈ I
  have sub : I ∩ occupied J ⊆ (k.primesBelow.filter inside).image (fun p => (J p).val) := by
    intro i hi
    obtain ⟨hm,h⟩ := mem_inter.mp hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hp,hm⟩)
  have bd := (card_le_card sub).trans card_image_le
  have e := card_filter_add_card_filter_not (s := k.primesBelow) inside
  rw [Nat.primesBelow_card_eq_primeCounting'] at e
  exact (Nat.add_le_add_left bd _).trans (by rw [Nat.add_comm];exact e.le)

theorem product (hr : 0 < r) (mx : Maxima r J) (pos : 0 < L) (stop : a+L ≤ k) :
    ∏ i ∈ Ico a (a+L) \ occupied J, loss k r i ≤
      E k L * k^(k.primeCounting' - (Ico a (a+L) ∩ occupied J).card) := by
  let I := Ico a (a+L)
  let S := I \ occupied J
  let W := ∏ i ∈ S, loss k r i
  let R := fun p : ℕ => p ^ (((L-1) / p^(k.factorization p)).factorial.factorization p)
  have hk : 0 < k := by omega
  have sub : S ⊆ range k := by
    intro i hi
    exact mem_range.mpr ((mem_Ico.mp (mem_sdiff.mp hi).1).2.trans_le stop)
  have hd : W ∣ (k-1).factorial :=
    (prod_dvd_prod_of_subset S (range k) (loss k r) sub).trans (all_losses k hr)
  have nz : W ≠ 0 := prod_ne_zero_iff.mpr (fun i hi => loss_ne r (mem_range.mp (sub hi)))
  have ps : W.primeFactors ⊆ k.primesBelow := by
    intro p hp
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hp
    have b := prime.dvd_factorial.mp (dvd.trans hd)
    exact Nat.mem_primesBelow.mpr ⟨by omega,prime⟩
  have eq : W = ∏ p ∈ k.primesBelow, p^W.factorization p := by
    refine (Nat.prod_primeFactors_pow_factorization nz).trans (Finset.prod_subset ps ?_)
    intro p _ out
    have hz : W.factorization p = 0 := Finsupp.notMem_support_iff.mp out
    rw [hz,pow_zero]
  have pr : W ≤ ∏ p ∈ k.primesBelow, R p * (if (J p).val ∈ I then 1 else k) := by
    apply le_trans eq.le
    exact prod_le_prod' (fun _ hp => prime_part hr hp mx pos stop)
  rw [prod_mul_distrib, prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const] at pr
  have left := missing I J
  exact pr.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk
    (Nat.le_sub_of_add_le left)))

end SunRank
#print axioms SunRank.product
