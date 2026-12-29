import LongSites

/-!
# Placing the reserved adjacent pairs

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
At most two starting positions are lost per forbidden site. Placing
half of the pairs on either side keeps enough sites for the descent.
-/

namespace SunLong

open Finset SunDigits SunTotals
set_option maxHeartbeats 650000

variable {k l : ℕ}

def span : List ℕ → List ℕ
  | [] => []
  | i::xs => i::(i+1)::span xs

theorem span_length (xs : List ℕ) : (span xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [span,List.length_cons,List.length_cons,List.length_cons,ih]
    omega

theorem span_append (xs ys : List ℕ) : span (xs++ys) = span xs ++ span ys := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp only [List.cons_append,span,ih]

theorem vacant (F : Finset ℕ) (u v : ℕ) (h : 2*F.card+1 < v-u) :
    ∃ i : ℕ, u ≤ i ∧ i+1 < v ∧ i ∉ F ∧ i+1 ∉ F := by
  let P := F.image (fun i => i-1)
  have a : P.card ≤ F.card := card_image_le
  have b := card_union_le F P
  have c : (F ∪ P).card < (Ico u (v-1)).card := by rw [Nat.card_Ico]; omega
  obtain ⟨i,hi,out⟩ := exists_mem_notMem_of_card_lt_card c
  obtain ⟨lo,hi⟩ := mem_Ico.mp hi
  refine ⟨i,lo,by omega,fun d => out (mem_union_left _ d),?_⟩
  intro d
  exact out (mem_union_right _ (mem_image.mpr ⟨i+1,d,by simp⟩))

theorem disjoint_starts (F : Finset ℕ) (u v m : ℕ) (h : 2*(F.card+2*m)+1 < v-u) :
    ∃ xs : List ℕ, xs.length=m ∧ (span xs).Nodup ∧
      ∀ i ∈ span xs, u ≤ i ∧ i < v ∧ i ∉ F := by
  induction m with
  | zero => exact ⟨[],rfl,List.nodup_nil,by simp [span]⟩
  | succ m ih =>
    obtain ⟨xs,len,ndp,allowed⟩ := ih (by omega)
    have a := List.toFinset_card_le (span xs)
    rw [span_length,len] at a
    have b := card_union_le F (span xs).toFinset
    obtain ⟨i,lo,hi,f,g⟩ := vacant (F ∪ (span xs).toFinset) u v (by omega)
    simp only [mem_union,List.mem_toFinset,not_or] at f g
    refine ⟨i::xs,by simp only [List.length_cons,len],?_,?_⟩
    · rw [span,List.nodup_cons,List.nodup_cons]
      refine ⟨?_,g.2,ndp⟩
      intro d
      rcases List.mem_cons.mp d with a|a
      · omega
      · exact f.2 a
    · intro j hj
      simp only [span,List.mem_cons] at hj
      rcases hj with rfl|rfl|mem
      · exact ⟨lo,by omega,f.1⟩
      · exact ⟨by omega,hi,g.1⟩
      · exact allowed j mem

/-- Turn an ordered nonempty list of starts into the ordinary digit interface. -/
theorem Scale.make_digits (h : Scale k l) (xs : List ℕ) (j : ℕ)
    (pos : 0 < xs.length) (total : j + xs.length = nd k l)
    (hi : ∀ i ∈ span xs, i < k) :
    ∃ ds : List Digit, ∃ z : ℕ,
      Ready k (common k) (radix l) z (radix l ^ j) ds ∧
      width ds * radix l = radix l ^ xs.length ∧
      (digitsAt (common k) (radix l) z (radix l ^ j) ds).map Slot.site = span xs := by
  induction xs generalizing j with
  | nil => simp at pos
  | cons i xs ih =>
    obtain ⟨lo,_,bound⟩ := h.radix_size
    have site := hi (i+1) (by simp [span])
    have div (a : ℕ) (ha : 0 < a) (hb : a < 2*radix l) :
        a * radix l ^ j ∣ common k := h.digit (by omega) ha hb
    by_cases tail : xs = []
    · subst xs
      exact ⟨[],i,⟨lo,bound,site.le,fun a ha hb => div a ha (by omega)⟩,
        by simp [width],rfl⟩
    · have live : 0 < xs.length := by
        by_contra hp
        exact tail (List.length_eq_zero_iff.mp (by omega))
      rw [List.length_cons] at total
      obtain ⟨ds,z,ready,size,sites⟩ := ih (j+1) live (by omega)
        (fun a ha => hi a (by simp only [span,List.mem_cons]; exact Or.inr (Or.inr ha)))
      rw [pow_succ'] at ready sites
      refine ⟨(radix l,i)::ds,z,⟨lo,site.le,div,ready⟩,?_,?_⟩
      · rw [width,List.length_cons,pow_succ',Nat.mul_assoc,size]
      · simp only [digitsAt,List.map_cons,sites,span]

def digitSlots (k l z : ℕ) (ds : List Digit) :=
  digitsAt (common k) (radix l) z 1 ds

def digitSites (k l z : ℕ) (ds : List Digit) :=
  (digitSlots k l z ds).map Slot.site

structure Reserved (k l : ℕ) (F : Finset ℕ) where
  ds : List Digit
  z : ℕ
  ready : Ready k (common k) (radix l) z 1 ds
  size : period k l = width ds * radix l
  unique : (digitSites k l z ds).Nodup
  free : ∀ i ∈ digitSites k l z ds, i < k ∧ i ∉ F
  P : Finset ℕ
  Q : Finset ℕ
  left_count : P.card ≤ nd k l + 1
  right_count : Q.card ≤ nd k l + 1
  left : ∀ i ∈ digitSites k l z ds, i < k/2 → i ∈ P
  right : ∀ i ∈ digitSites k l z ds, k/2 ≤ i → i ∈ Q

theorem Scale.has_reserved (h : Scale k l) (F : Finset ℕ) (hf : 25*F.card ≤ 4*k) :
    Nonempty (Reserved k l F) := by
  have a := (h.free F.card hf).1
  obtain ⟨xs,ax,nx,fx⟩ := disjoint_starts F 0 (k/2) ((nd k l+1)/2) (by omega)
  obtain ⟨ys,ay,ny,fy⟩ := disjoint_starts F (k/2) k (nd k l/2) (by omega)
  have len : (xs++ys).length = nd k l := by rw [List.length_append]; omega
  have fs (i) (hi : i ∈ span (xs++ys)) : i < k ∧ i ∉ F := by
    rw [span_append,List.mem_append] at hi
    rcases hi with u|u
    · obtain ⟨_,b,c⟩ := fx i u
      exact ⟨by omega,c⟩
    · exact (fy i u).2
  obtain ⟨ds,z,ready,size,sites⟩ := h.make_digits (xs++ys) 0
    (len.symm ▸ h.count.1) (by omega) (fun i u => (fs i u).1)
  rw [len] at size
  rw [pow_zero] at ready sites
  change digitSites k l z ds = span (xs++ys) at sites
  refine ⟨⟨ds,z,ready,size.symm,?_,sites.symm ▸ fs,(span xs).toFinset,(span ys).toFinset,
    ?_,?_,?_,?_⟩⟩
  · rw [sites,span_append,List.nodup_append]
    refine ⟨nx,ny,?_⟩
    intro x hx y hy
    have l₁ := (fx x hx).2.1
    have l₂ := (fy y hy).1
    omega
  · have e := List.toFinset_card_le (span xs)
    rw [span_length,ax] at e
    omega
  · have e := List.toFinset_card_le (span ys)
    rw [span_length,ay] at e
    omega
  · intro i hi lo
    rw [sites,span_append,List.mem_append] at hi
    exact List.mem_toFinset.mpr (hi.resolve_right (fun e => lo.not_ge (fy i e).1))
  · intro i hi lo
    rw [sites,span_append,List.mem_append] at hi
    exact List.mem_toFinset.mpr (hi.resolve_left (fun e => lo.not_gt (fx i e).2.1))

#print axioms SunLong.Scale.has_reserved
end SunLong
