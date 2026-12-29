import SunPick20
/-!
# Two exterior pairs after an early reservation

The first two and last two free sites are called the boundary.
Every surviving adjacent pair meets the boundary, and at least one
of the four boundary points was removed. This gives at most three
starts. Peeling the two surviving extremes leaves at most one start.
The resulting two spans are at least eleven and nine.
-/

namespace SunSpacing
open Finset
set_option maxHeartbeats 1800000

private theorem charge20 {A B : Finset ℕ} {l r : ℕ}
    (shape : ∀ i ∈ starts A, (i ≤ l ∧ i ∈ B) ∨ (r ≤ i+1 ∧ i+1 ∈ B))
    (ord : l+2 ≤ r) : (starts A).card ≤ B.card := by
  let f : ℕ → ℕ := fun i => if i ≤ l then i else i+1
  apply card_le_card_of_injOn f
  · intro i hi
    dsimp [f]
    split
    next h =>
      rcases shape i hi with g|g
      · exact g.2
      · rcases g with ⟨g,_⟩
        -- The ambiguous crossing does not occur when the middle has positive span.
        omega
    next h => exact ((shape i hi).resolve_left (fun e => h e.1)).2
  · intro i _ j _ eq
    dsimp [f] at eq
    split_ifs at eq <;> omega

theorem span20 {C : Finset ℕ} {p q l r : ℕ}
    (many : 8 ≤ C.card) (gap : l+2 ≤ r)
    (bounds : ∀ i ∈ C, p ≤ i ∧ i ≤ q)
    (inside : ∀ i ∈ C, i = p ∨ i = q ∨ (l ≤ i ∧ i ≤ r))
    (missing : ¬ (p ∈ C ∧ q ∈ C ∧ l ∈ C ∧ r ∈ C))
    (touch : ∀ i ∈ starts C, i ≤ l ∨ r ≤ i+1)
    {a b : ℕ} (ab : a < b) (first : a ∈ C) (last : b ∈ C) (ext : ∀ i ∈ C, a ≤ i ∧ i ≤ b)
    {D : Finset ℕ} (inner : ∀ i ∈ D, i ∈ C ∧ a < i ∧ i < b)
    (ample : 6 ≤ D.card) {u v : ℕ} (uv : u < v)
    (endD : ∀ i ∈ D, u ≤ i ∧ i ≤ v) : a+C.card+3 ≤ b ∧ u+D.card+3 ≤ v := by
  have no : ¬ ({p,q,l,r} : Finset ℕ) ⊆ C := by
    intro h
    exact missing ⟨h (by simp),h (by simp),h (by simp),h (by simp)⟩
  let X := ({p,q,l,r} : Finset ℕ) ∩ C
  have size : X.card ≤ 3 := by
    have h : X ⊂ ({p,q,l,r} : Finset ℕ) := by
      refine ⟨inter_subset_left,fun h => no ?_⟩
      exact h.trans inter_subset_right
    have top : ({p,q,l,r} : Finset ℕ).card ≤ 4 := by
      have a := card_insert_le p ({q,l,r} : Finset ℕ)
      have b := card_insert_le q ({l,r} : Finset ℕ)
      have c := card_insert_le l ({r} : Finset ℕ)
      rw [card_singleton] at c
      omega
    exact Nat.le_of_lt_succ ((card_lt_card h).trans_le top)
  have dec : (starts C).card ≤ X.card := by
    apply charge20 (l:=l) (r:=r) _ (by omega)
    intro i hi
    obtain ⟨ii,ij⟩ := mem_filter.mp hi
    rcases touch i hi with h|h
    · refine Or.inl ⟨h,mem_inter.mpr ⟨?_,ii⟩⟩
      have x := inside i ii
      simp only [mem_insert,mem_singleton]
      omega
    · refine Or.inr ⟨h,mem_inter.mpr ⟨?_,ij⟩⟩
      have x := inside (i+1) ij
      simp only [mem_insert,mem_singleton]
      omega
  have mark : ∀ i ∈ starts D, (i ≤ l ∧ i = l ∧ i ∈ D) ∨
      (r ≤ i+1 ∧ i+1 = r ∧ i+1 ∈ D) := by
    intro i hi
    obtain ⟨ii,ij⟩ := mem_filter.mp hi
    obtain ⟨left,lo,_⟩ := inner i ii
    obtain ⟨right,_,up⟩ := inner (i+1) ij
    have xl := inside i left
    have xr := inside (i+1) right
    have bl := bounds i left
    have br := bounds (i+1) right
    have ba := bounds a (by
      -- The first and last positions are supplied by the chosen extremes.
      exact first)
    have bb := bounds b last
    rcases touch i (mem_filter.mpr ⟨left,right⟩) with h|h
    · exact Or.inl ⟨h,by omega,ii⟩
    · exact Or.inr ⟨h,by omega,ij⟩
  have noBoth : ¬ (l ∈ D ∧ r ∈ D) := by
    rintro ⟨x,y⟩
    obtain ⟨lc,al,_⟩ := inner l x
    obtain ⟨rc,_,rb⟩ := inner r y
    have pa := inside a first
    have pb := inside b last
    have lo := bounds a first
    have up := bounds b last
    exact missing ⟨(show a=p by omega) ▸ first,(show b=q by omega) ▸ last,lc,rc⟩
  have sparse : (starts D).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    rcases mark x hx with ⟨_,eq,m⟩|⟨_,eq,m⟩ <;>
    rcases mark y hy with ⟨_,eq',n⟩|⟨_,eq',n⟩
    · omega
    · exact False.elim (noBoth ⟨eq ▸ m,eq' ▸ n⟩)
    · exact False.elim (noBoth ⟨eq' ▸ n,eq ▸ m⟩)
    · omega
  have big := adjacency21 ab.le ext
  have small := adjacency21 uv.le endD
  omega

#print axioms SunSpacing.span20
end SunSpacing
