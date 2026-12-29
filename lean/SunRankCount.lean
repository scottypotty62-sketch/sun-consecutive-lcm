import SunRankProduct

/-!
# The order statistic at a block end

Suppose there were at most j sites of capacity D. The discarded sites
would all lose strictly more than t. Each owner outside the end can cost
one extra factor k, absorbed by one extra site since t is at least k.
-/
open Finset SunLong SunStart

namespace SunRank
variable {k r a L j D t : ℕ} {J : ℕ → Fin k}

theorem rank (hr : 0 < r) (mx : Maxima r J) (stop : a+L ≤ k)
    (abund : j + k.primeCounting' < L) (big : k ≤ t)
    (cut : E k L ≤ t^(L-k.primeCounting'-j)) (suff : D*t ≤ (k-1).factorial) :
    j < ((Ico a (a+L) \ occupied J).filter (fun i => D ≤ available k r i)).card := by
  let I := Ico a (a+L)
  let H := I ∩ occupied J
  let S := I \ occupied J
  let good := fun i => D ≤ available k r i
  let bad := S.filter (fun i => ¬good i)
  have pos : 0 < k := by omega
  have pt := pos.trans_le big
  have count : S.card + H.card = L := by
    rw [show S.card + H.card = I.card from card_sdiff_add_card_inter I (occupied J)]
    dsimp only [I]
    rw [Nat.card_Ico]
    omega
  have nb : H.card ≤ k.primeCounting' := le_trans (Nat.le_add_left _ _) (missing I J)
  have free : ∀ i ∈ S, i < k :=
    fun _ hi => (mem_Ico.mp (mem_sdiff.mp hi).1).2.trans_le stop
  have high : ∏ i ∈ S, loss k r i ≤ t^(S.card-j) := by
    have pt1 := product hr mx (by omega : 0 < L) stop
    have ex : L-k.primeCounting'-j+(k.primeCounting'-H.card) = S.card-j := by omega
    rw [← ex, pow_add]
    exact pt1.trans (Nat.mul_le_mul cut (Nat.pow_le_pow_left big _))
  change j < (S.filter good).card
  by_contra small
  have bec : (S.filter good).card + bad.card = S.card := card_filter_add_card_filter_not good
  have someBad : bad.Nonempty := card_pos.mp (by omega)
  have fail (i : ℕ) (hi : i ∈ bad) : t < loss k r i := by
    obtain ⟨u,v⟩ := mem_filter.mp hi
    have lt : available k r i < D := Nat.lt_of_not_le v
    have e : loss k r i * available k r i = (k-1).factorial :=
      Nat.div_mul_cancel (avail_dvd r (free i u))
    by_contra h
    have x := (Nat.mul_le_mul_right (available k r i) (Nat.le_of_not_lt h)).trans_lt
      (Nat.mul_lt_mul_of_pos_left lt pt)
    rw [e,mul_comm t D] at x
    exact x.not_ge suff
  have lt : t^bad.card < ∏ i ∈ bad, loss k r i := by
    rw [← prod_const]
    apply prod_lt_prod_of_nonempty (fun _ _ => pt) fail someBad
  have pn : 0 < ∏ i ∈ S, loss k r i :=
    prod_pos (fun i hi => Nat.pos_of_ne_zero (loss_ne r (free i hi)))
  have bd := Nat.le_of_dvd pn (prod_dvd_prod_of_subset bad S (loss k r) (filter_subset ..))
  exact lt.not_ge ((bd.trans high).trans (Nat.pow_le_pow_right pt (by omega)))

end SunRank
#print axioms SunRank.rank
