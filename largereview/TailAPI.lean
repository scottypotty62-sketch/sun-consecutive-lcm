import LongSites

/-!
# An interface for the ranked exterior sites

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
At rank j it suffices to have j+1 sites in each end at the requested
capacity. The previous choices can have removed at most j of them.
-/

namespace SunTail

def Enough (k L s r : ℕ) (F : Finset ℕ) (D : ℕ → ℕ) : Prop :=
  ∀ j : ℕ, j < s →
    j < ((Finset.range L \ F).filter (fun i => D j ≤ SunLong.available k r i)).card ∧
    j < ((Finset.Ico (k-L) k \ F).filter (fun i => D j ≤ SunLong.available k r i)).card

theorem enough_zero (k L r : ℕ) (F : Finset ℕ) (D : ℕ → ℕ) : Enough k L 0 r F D :=
  fun _ hj => False.elim (Nat.not_lt_zero _ hj)

#print axioms SunTail.enough_zero
end SunTail
