import SunFill

/-!
# Separated adjacent pairs from a one-step intersection

For a finite set A inside an integer interval, its overlap with A+1
counts all possible starts of adjacent pairs. Taking the first and last
of these starts suffices. No matching algorithm is required.
-/

namespace SunSpacing
open Finset
set_option maxHeartbeats 1000000

def Fresh (A : Finset ℕ) (xs : List ℕ) : Prop :=
  xs.Nodup ∧ ∀ x ∈ xs, x ∈ A

theorem Fresh.perm {A : Finset ℕ} {xs ys : List ℕ} (h : Fresh A xs) (g : xs.Perm ys) :
    Fresh A ys :=
  ⟨g.nodup_iff.mp h.1,fun i hi => h.2 i (g.symm.subset hi)⟩

theorem Fresh.merge {A : Finset ℕ} {xs ys : List ℕ}
    (h : Fresh A xs) (g : Fresh (A \ xs.toFinset) ys) : Fresh A (xs++ys) := by
  refine ⟨List.nodup_append.mpr ⟨h.1,g.1,?_⟩,?_⟩
  · intro i hi j hj e
    subst j
    exact (Finset.mem_sdiff.mp (g.2 i hj)).2 (List.mem_toFinset.mpr hi)
  · intro i hi
    rcases List.mem_append.mp hi with l|r
    · exact h.2 _ l
    · exact (Finset.mem_sdiff.mp (g.2 i r)).1

theorem Fresh.weaken {A B : Finset ℕ} {xs : List ℕ}
    (h : Fresh A xs) (sub : A ⊆ B) : Fresh B xs :=
  ⟨h.1,fun i hi => sub (h.2 i hi)⟩

theorem Fresh.prefix {A : Finset ℕ} {xs ys : List ℕ}
    (h : Fresh A (xs++ys)) : Fresh A xs :=
  ⟨(List.nodup_append.mp h.1).1,fun i hi => h.2 i (List.mem_append_left _ hi)⟩

theorem Fresh.remaining {A : Finset ℕ} {xs : List ℕ} (h : Fresh A xs) :
    A.card ≤ (A \ xs.toFinset).card + xs.length := by
  rw [← List.toFinset_card_of_nodup h.1]
  exact Finset.card_le_card_sdiff_add_card

def Strip (k j : ℕ) (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, j ≤ a ∧ a+j < k

/-- The extreme pair has width at least the cardinality minus one. -/
theorem outside {A : Finset ℕ} (size : 2 ≤ A.card) :
    ∃ p q : ℕ, p < q ∧ Fresh A [p,q] ∧ p+A.card ≤ q+1 ∧
      ∀ i ∈ A \ [p,q].toFinset, p < i ∧ i < q := by
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let p := A.min' ne
  let q := A.max' ne
  have p₁ : p ∈ A := Finset.min'_mem _ _
  have q₁ : q ∈ A := Finset.max'_mem _ _
  have sub : A ⊆ Icc p q := fun i hi => mem_Icc.mpr ⟨min'_le A i hi,le_max' A i hi⟩
  have span := card_le_card sub
  rw [Nat.card_Icc] at span
  have pq : p < q := by omega
  refine ⟨p,q,pq,⟨by simp [pq.ne],?_⟩,by omega,?_⟩
  · intro i h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> assumption
  · intro i h
    obtain ⟨hi,no⟩ := mem_sdiff.mp h
    have range := mem_Icc.mp (sub hi)
    simp only [List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at no
    omega

def starts (A : Finset ℕ) : Finset ℕ := A.filter fun i => i+1 ∈ A

theorem startCount {k j : ℕ} {A : Finset ℕ} (room : 2*j ≤ k) (inStrip : Strip k j A) :
    2*A.card + 2*j ≤ k+1+(starts A).card := by
  let B := A.image Nat.succ
  have eq : A ∩ B = (starts A).image Nat.succ := by
    ext i
    constructor
    · intro h
      obtain ⟨ia,ib⟩ := mem_inter.mp h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ib
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,ia⟩,rfl⟩
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      obtain ⟨xa,sxa⟩ := mem_filter.mp hx
      exact mem_inter.mpr ⟨sxa,mem_image.mpr ⟨x,xa,rfl⟩⟩
  have sub : A ∪ B ⊆ Icc j (k-j) := by
    intro i hi
    apply mem_Icc.mpr
    rcases mem_union.mp hi with h|h
    · have g := inStrip _ h
      omega
    · obtain ⟨a,ha,rfl⟩ := mem_image.mp h
      have g := inStrip _ ha
      omega
  have size := card_le_card sub
  rw [Nat.card_Icc] at size
  have e := card_union_add_card_inter A B
  rw [eq,card_image_of_injective _ Nat.succ_injective,
    show B.card=A.card from card_image_of_injective _ Nat.succ_injective] at e
  omega

def four (p D : ℕ) : List ℕ := [p,p+1,p+D,p+D+1]

/-- D₀ need only be a lower bound. The standard choice is
2*(k/2-s-P-1), for at most P originally occupied sites. -/
theorem reserve {k s P D₀ : ℕ} {A : Finset ℕ}
    (length : 2 ≤ D₀) (wide : D₀+2*s+2*P+2 ≤ k)
    (count : k ≤ A.card+2*s+P) (interior : Strip k s A) :
    ∃ p D : ℕ, D₀ ≤ D ∧ D+2*s+2 ≤ k ∧ p+D+1 ≤ k-1 ∧ Fresh A (four p D) := by
  have e := startCount (by omega : 2*s ≤ k) interior
  obtain ⟨p,q,_,both,span,_⟩ := outside (show 2 ≤ (starts A).card by omega)
  obtain ⟨hp,hp'⟩ := mem_filter.mp (both.2 p (by simp))
  obtain ⟨hq,hq'⟩ := mem_filter.mp (both.2 q (by simp))
  have l := interior _ hp
  have u := interior _ hq'
  refine ⟨p,q-p,by omega,by omega,by omega,?_⟩
  rw [four,show p+(q-p)=q by omega]
  refine ⟨?_,?_⟩
  · simp
    omega
  · intro i hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> assumption

#print axioms SunSpacing.startCount
#print axioms SunSpacing.reserve
end SunSpacing
