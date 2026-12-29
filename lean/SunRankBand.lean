import SunStrip
import SunLose

/-!
# The loss at a single prime along an interval

After removing an index j of maximal valuation, the distances to its
left and right bound all other losses. The retained set can be any
subset. Hence the same estimate works after removing occupied sites.
-/
open Finset SunLong
namespace SunRank
variable {k r p a L j : ℕ}

private theorem via_image {s t : Finset ℕ} {f g : ℕ → ℕ} (m : ℕ → ℕ)
    (inside : ∀ i ∈ s, m i ∈ t) (one : ∀ i ∈ s, ∀ j ∈ s, m i = m j → i = j)
    (bound : ∀ i ∈ s, f i ≤ g (m i)) :
    ∑ i ∈ s, f i ≤ ∑ i ∈ t, g i := by
  have sub : s.image m ⊆ t := by
    intro d hd
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
    exact inside i hi
  apply le_trans _ (Finset.sum_le_sum_of_subset (f := g) sub)
  rw [Finset.sum_image (show Set.InjOn m ↑s from fun x hx y hy => one x hx y hy)]
  exact sum_le_sum bound

theorem band (hr : 0 < r) (hp : p.Prime) (endAt : a+L ≤ k) (pos : j ∈ Ico a (a+L))
    (maxj : ∀ i ∈ Ico a (a+L), (r+i).factorization p ≤ (r+j).factorization p)
    (s : Finset ℕ) (inc : s ⊆ Ico a (a+L)) :
    ∑ i ∈ s.erase j, (loss k r i).factorization p ≤
      ((L-1)/p^(k.factorization p)).factorial.factorization p := by
  obtain ⟨jl,ju⟩ := mem_Ico.mp pos
  have h1 (i) (hi : i ∈ (s.erase j).filter (fun i => i < j)) :
      a ≤ i ∧ i < j ∧ i ∈ Ico a (a+L) := by
    obtain ⟨hm,h⟩ := mem_filter.mp hi
    exact ⟨(mem_Ico.mp (inc (mem_erase.mp hm).2)).1,h,inc (mem_erase.mp hm).2⟩
  have h2 (i) (hi : i ∈ (s.erase j).filter (fun i => ¬i < j)) :
      j < i ∧ i < a+L ∧ i ∈ Ico a (a+L) := by
    obtain ⟨hm,h⟩ := mem_filter.mp hi
    obtain ⟨ne,ht⟩ := mem_erase.mp hm
    exact ⟨by omega,(mem_Ico.mp (inc ht)).2,inc ht⟩
  have e := sum_distances hp (j-a) (a+L-1-j) (k.factorization p)
  rw [show j-a+(a+L-1-j) = L-1 by omega] at e
  rw [← sum_filter_add_sum_filter_not _ (fun i => i < j)]
  apply le_trans _ e
  apply Nat.add_le_add
  · apply via_image (fun i => j-i)
    · intro i hi
      obtain ⟨u,v,_⟩ := h1 i hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi y hy eq
      have t := (h1 i hi).2.1
      have u := (h1 y hy).2.1
      omega
    · intro i hi
      obtain ⟨_,v,h⟩ := h1 i hi
      have d := (distance hr hp (maxj i h)).1
      exact (loss_le hr (by omega : i < k) p).trans (Nat.sub_le_sub_right
        ((hp.pow_dvd_iff_le_factorization (by omega : j-i ≠ 0)).mp d) _)
  · apply via_image (fun i => i-j)
    · intro i hi
      obtain ⟨u,v,_⟩ := h2 i hi
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    · intro i hi y hy eq
      have t := (h2 i hi).1
      have u := (h2 y hy).1
      omega
    · intro i hi
      obtain ⟨u,v,h⟩ := h2 i hi
      have d := (distance hr hp (maxj i h)).2
      exact (loss_le hr (by omega : i < k) p).trans (Nat.sub_le_sub_right
        ((hp.pow_dvd_iff_le_factorization (by omega : i-j ≠ 0)).mp d) _)

end SunRank
#print axioms SunRank.band
