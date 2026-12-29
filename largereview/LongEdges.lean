import LongAdjacent

/-!
# Two sets of exterior sites for the descent

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
There are enough sites at each end even after excluding the most
expensive sites, the reserved pairs and all already protected sites.
-/

namespace SunLong

open Finset
set_option maxHeartbeats 600000

variable {k l r : ℕ} {F P Q : Finset ℕ}

def Safe (r : ℕ) (d : Reserved k l F) (i : ℕ) :=
  i < k ∧ i ∉ F ∧ i ∉ digitSites k l d.z d.ds ∧ i ∉ expensive k l r

structure Sides (r : ℕ) (d : Reserved k l F) (P Q : Finset ℕ) : Prop where
  low : ∀ i ∈ P, Safe r d i ∧ 100*i ≤ 49*k
  high : ∀ i ∈ Q, Safe r d i ∧ 51*k ≤ 100*i

theorem Sides.reduce {d : Reserved k l F} (s : Sides r d P Q) (i j : ℕ) :
    Sides r d (P.erase i) (Q.erase j) :=
  ⟨fun x hx => s.low x (mem_of_mem_erase hx),
   fun y hy => s.high y (mem_of_mem_erase hy)⟩

theorem Scale.has_sides (h : Scale k l) (hr : 0 < r) (hf : 25*F.card ≤ 4*k)
    (d : Reserved k l F) :
    ∃ P Q : Finset ℕ, reserve k ≤ P.card ∧ reserve k ≤ Q.card ∧ Sides r d P Q := by
  let B := F ∪ expensive k l r
  let P := range (edge k) \ (B ∪ d.P)
  let Q := Ico (k-edge k) k \ (B ∪ d.Q)
  have n := h.few hr
  have v := (h.free F.card hf).2
  have b : B.card ≤ F.card + k/42 := (card_union_le ..).trans (Nat.add_le_add_left n _)
  have bound {E : Finset ℕ} (e : E.card ≤ nd k l+1) :
      (B ∪ E).card + reserve k ≤ edge k := by
    have w := card_union_le B E
    omega
  have small : edge k ≤ k/2 := by unfold edge; omega
  refine ⟨P,Q,?_,?_,⟨?_,?_⟩⟩
  · refine le_trans ?_ (le_card_sdiff ..)
    rw [card_range]
    have z := bound d.left_count
    omega
  · refine le_trans ?_ (le_card_sdiff ..)
    rw [Nat.card_Ico]
    have z := bound d.right_count
    omega
  · intro i hi
    simp only [P,B,mem_sdiff,mem_range,mem_union,not_or] at hi
    obtain ⟨a,⟨c,e⟩,f⟩ := hi
    have a' : i < k/2 := a.trans_le small
    refine ⟨⟨by omega,c,fun g => f (d.left i g a'),e⟩,?_⟩
    unfold edge at a
    omega
  · intro i hi
    simp only [Q,B,mem_sdiff,mem_Ico,mem_union,not_or] at hi
    obtain ⟨⟨a,t⟩,⟨c,e⟩,f⟩ := hi
    have a' : k/2 ≤ i := by omega
    refine ⟨⟨t,c,fun g => f (d.right i g a'),e⟩,?_⟩
    unfold edge at a
    omega

#print axioms SunLong.Scale.has_sides
end SunLong
