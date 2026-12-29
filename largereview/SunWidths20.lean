import SunSpan20

/-!
# Adjacency and the first two widths

At most twenty sites, at least twelve of them free. Reserve the
terminal pairs in the middle when possible. In the other case use
the preceding boundary estimate.
-/

namespace SunSpacing
open Finset
set_option maxHeartbeats 1800000

def surrounds (p q : ℕ) (A : Finset ℕ) : Prop := ∀ i ∈ A, p < i ∧ i < q
def closed (p q : ℕ) (A : Finset ℕ) : Prop := ∀ i ∈ A, p ≤ i ∧ i ≤ q

theorem close20 {A : Finset ℕ} {p q : ℕ} (pq : p < q)
    (inside : surrounds p q (A \ [p,q].toFinset)) : closed p q A := by
  intro i hi
  by_cases n : i=p ∨ i=q
  · omega
  · have b := inside i (mem_sdiff.mpr ⟨hi,by simp;omega⟩)
    omega

theorem widths20 {A : Finset ℕ} (many : 12 ≤ A.card) (cap : ∀ i ∈ A, i ≤ 19) :
    ∃ t D, 2 ≤ D ∧ Fresh A (four t D) ∧
    let C := A \ (four t D).toFinset
    ∀ a b, a < b → a ∈ C → b ∈ C → closed a b C →
    let R := C \ [a,b].toFinset
    ∀ u v, u < v → closed u v R → a+A.card ≤ b+1 ∧ u+A.card ≤ v+3 := by
  obtain ⟨p,q,pq,first,width,inner⟩ := outside (by omega : 2 ≤ A.card)
  let F := A \ [p,q].toFinset
  have nf : A.card ≤ F.card+2 := first.remaining
  have bound := close20 pq inner
  obtain ⟨l,r,lr,second,width',inside⟩ := outside (by omega : 2 ≤ F.card)
  let B := F \ [l,r].toFinset
  have sb : B ⊆ A := (sdiff_subset (s:=F)).trans sdiff_subset
  have pl := (inner l (second.2 l (by simp))).1
  have rq := (inner r (second.2 r (by simp))).2
  have lp : l ∈ A := (mem_sdiff.mp (second.2 l (by simp))).1
  have rp : r ∈ A := (mem_sdiff.mp (second.2 r (by simp))).1
  have pp : p ∈ A := first.2 p (by simp)
  have qp : q ∈ A := first.2 q (by simp)
  have shape : ∀ i ∈ A, i=p ∨ i=q ∨ (l ≤ i ∧ i ≤ r) := by
    intro i hi
    by_cases d : i=p ∨ i=q
    · tauto
    · exact Or.inr (Or.inr (close20 lr inside i (mem_sdiff.mpr ⟨hi,by simp;omega⟩)))
  by_cases thin : ∀ x ∈ starts B, ∀ y ∈ starts B, y ≤ x+1
  · have full := adjacency21 (by decide : 0 ≤ 19) (A:=A)
      (fun i hi => ⟨Nat.zero_le _,cap i hi⟩)
    obtain ⟨t,D,lo,fin,no,left⟩ := reserve20 sb (by omega) thin
    refine ⟨t,D,lo,fin,?_⟩
    intro C a b ab ac bc ext R u v uv endR
    have nc : A.card ≤ C.card+4 := fin.remaining
    have sr : R ⊆ C := sdiff_subset
    have nr := card_le_card_sdiff_add_card (s:=C) (t:=[a,b].toFinset)
    have nr' := List.toFinset_card_le (l:=[a,b])
    change C.card ≤ R.card+[a,b].toFinset.card at nr
    change [a,b].toFinset.card ≤ 2 at nr'
    have sc : C ⊆ A := sdiff_subset
    have missing : ¬ (p ∈ C ∧ q ∈ C ∧ l ∈ C ∧ r ∈ C) := by
      rintro ⟨x,y,x',y'⟩
      apply no
      intro i hi
      have away : i ∉ C := fun ci => (mem_sdiff.mp ci).2 (List.mem_toFinset.mpr hi)
      have ip : i ≠ p := fun e => away (e.symm ▸ x)
      have iq : i ≠ q := fun e => away (e.symm ▸ y)
      have il : i ≠ l := fun e => away (e.symm ▸ x')
      have ir : i ≠ r := fun e => away (e.symm ▸ y')
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨fin.2 _ hi,by simp [ip,iq]⟩,by simp [il,ir]⟩
    have touch : ∀ i ∈ starts C, i ≤ l ∨ r ≤ i+1 := by
      intro i hi
      by_contra! bad
      obtain ⟨x,y⟩ := mem_filter.mp hi
      apply (left i hi).elim
      · intro h
        exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sc x,by simp;omega⟩,by simp;omega⟩)
      · intro h
        exact h (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨sc y,by simp;omega⟩,by simp;omega⟩)
    have peel : ∀ i ∈ R, i ∈ C ∧ a < i ∧ i < b := by
      intro i hi
      obtain ⟨x,y⟩ := mem_sdiff.mp hi
      have e := ext i x
      simp at y
      exact ⟨x,by omega⟩
    have spans := span20 (by omega : 8 ≤ C.card) (by omega : l+2 ≤ r)
      (fun i hi => bound i (sc hi)) (fun i hi => shape i (sc hi))
      missing touch ab ac bc ext peel (by omega) uv endR
    omega
  · push Not at thin
    obtain ⟨x,hx,y,hy,d⟩ := thin
    have take := ends20 hx hy (by omega)
    refine ⟨x,y-x,by omega,take.weaken sb,?_⟩
    intro C a b ab _ _ ext R u v uv endR
    have keep : ∀ i ∈ A, (i=p ∨ i=q ∨ i=l ∨ i=r) → i ∈ C := by
      intro i hi he
      refine mem_sdiff.mpr ⟨hi,?_⟩
      intro mem
      obtain ⟨lo,up⟩ := inside i (take.2 i (List.mem_toFinset.mp mem))
      omega
    have left := ext p (keep _ pp (by simp))
    have right := ext q (keep _ qp (by simp))
    have lR : l ∈ R := mem_sdiff.mpr ⟨keep _ lp (by simp),by simp;omega⟩
    have rR : r ∈ R := mem_sdiff.mpr ⟨keep _ rp (by simp),by simp;omega⟩
    have lo := endR l lR
    have up := endR r rR
    omega

#print axioms SunSpacing.widths20
end SunSpacing
