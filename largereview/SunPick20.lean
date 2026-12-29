import SunPlace21Core

/-!
# Reserving the terminal pairs with twelve free sites

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
When the middle cannot furnish both pairs, choose a pair there if
possible. A second disjoint pair exists unless all starts gather
around the chosen one. In that case take the two outermost starts.
The surviving middle then contains no adjacent positions.
-/

namespace SunSpacing
open Finset
set_option maxHeartbeats 1200000

theorem pick20 {U V : Finset ℕ} (enough : 3 ≤ U.card)
    (sub : V ⊆ U) (thin : ∀ x ∈ V, ∀ y ∈ V, y ≤ x+1) :
    ∃ a ∈ U, ∃ b ∈ U, a+2 ≤ b ∧
      ∀ t ∈ V, (t ≤ a+1 ∧ a ≤ t+1) ∨ (t ≤ b+1 ∧ b ≤ t+1) := by
  have non : U.Nonempty := card_pos.mp (by omega)
  let l := U.min' non
  let u := U.max' non
  have hl : l ∈ U := min'_mem U non
  have hu : u ∈ U := max'_mem U non
  have lower : ∀ i ∈ U, l ≤ i := fun i hi => min'_le U i hi
  have upper : ∀ i ∈ U, i ≤ u := fun i hi => le_max' U i hi
  have far : l+2 ≤ u := by
    have size := card_le_card (s:=U) (t:=Icc l u)
      (fun i hi => mem_Icc.mpr ⟨lower _ hi,upper _ hi⟩)
    rw [Nat.card_Icc] at size
    omega
  by_cases ne : V.Nonempty
  · obtain ⟨x,hx⟩ := ne
    by_cases high : l+2 ≤ x
    · exact ⟨l,hl,x,sub hx,high,fun t ht => Or.inr ⟨thin x hx t ht,thin t ht x hx⟩⟩
    by_cases low : x+2 ≤ u
    · exact ⟨x,sub hx,u,hu,low,fun t ht => Or.inl ⟨thin x hx t ht,thin t ht x hx⟩⟩
    refine ⟨l,hl,u,hu,far,?_⟩
    intro t ht
    have lo := lower t (sub ht)
    have hi := upper t (sub ht)
    omega
  · exact ⟨l,hl,u,hu,far,fun t ht => False.elim (ne ⟨t,ht⟩)⟩

theorem ends20 {A : Finset ℕ} {a b : ℕ} (ha : a ∈ starts A)
    (hb : b ∈ starts A) (sep : a+2 ≤ b) : Fresh A (four a (b-a)) := by
  obtain ⟨a0,a1⟩ := mem_filter.mp ha
  obtain ⟨b0,b1⟩ := mem_filter.mp hb
  have eq : a+(b-a)=b := by omega
  refine ⟨?_,?_⟩
  · simp [four,eq]
    omega
  · intro i hi
    simp only [four,eq,List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption

theorem reserve20 {A B : Finset ℕ} (sub : B ⊆ A)
    (count : 3 ≤ (starts A).card) (thin : ∀ x ∈ starts B, ∀ y ∈ starts B, y ≤ x+1) :
    ∃ a D, 2 ≤ D ∧ Fresh A (four a D) ∧
      ¬ (∀ t ∈ four a D, t ∈ B) ∧
      ∀ t ∈ starts (A \ (four a D).toFinset), t ∉ B ∨ t+1 ∉ B := by
  have sub' : starts B ⊆ starts A := by
    intro i hi
    obtain ⟨p,q⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨sub p,sub q⟩
  obtain ⟨a,ha,b,hb,sep,cover⟩ := pick20 count sub' thin
  have eq : a+(b-a)=b := by omega
  refine ⟨a,b-a,by omega,ends20 ha hb sep,?_,?_⟩
  · intro all
    have ra : a ∈ starts B := mem_filter.mpr ⟨all _ (by simp [four]),all _ (by simp [four])⟩
    have rb : b ∈ starts B := mem_filter.mpr ⟨all _ (by simp [four,eq]),all _ (by simp [four,eq])⟩
    have h := thin a ra b rb
    omega
  · intro i hi
    by_contra! neg
    obtain ⟨l,u⟩ := mem_filter.mp hi
    have avoid := (mem_sdiff.mp l).2
    have avoid' := (mem_sdiff.mp u).2
    simp only [List.mem_toFinset,four,eq,List.mem_cons,List.not_mem_nil] at avoid avoid'
    have a := cover i (mem_filter.mpr neg)
    omega

#print axioms SunSpacing.reserve20
end SunSpacing
