import SunWindow

/-!
# An internal owner of 3

At any site with both neighbors nine places away inside the block,
ownership of the highest power of 3 forces divisibility by 27.
In particular this applies to the central three sites at length 21.
-/

namespace SunAdjust
open SunStart SunMiddle

def innerMask (K i : ℕ) (x : Cell) : Bool :=
  firstMask K i x &&
    decide (x.p = 3 → 9 ≤ i → i+9 ≤ K → ¬ x.u ∣ 27)

theorem both_sides {k r : ℕ} {J : ℕ → Fin k} {i : Fin k}
    (hr : 0 < r) (mx : Maxima r J) (owner : J 3 = i)
    (lo : 9 ≤ i.val) (hi : i.val+9 ≤ k-1) : 27 ∣ r+i.val := by
  have h3 : Nat.Prime 3 := by decide
  have hk := i.isLt
  have d : 9 ∣ r+i.val := by
    rw [← owner]
    exact gets_power (a:=2) hr h3 mx (by change 9 ≤ k;omega)
  have any (j : Fin k) (h : 27 ∣ r + j.val) : 27 ∣ r+i.val := by
    rw [← owner]
    exact gets_from (a:=3) hr h3 mx j h
  have one : 27 ∣ r+(i.val-9) ∨ 27 ∣ r+i.val ∨ 27 ∣ r+(i.val+9) := by omega
  rcases one with a|a|a
  · exact any ⟨i.val-9,by omega⟩ a
  · exact a
  · exact any ⟨i.val+9,by omega⟩ a

theorem inner_ok {k r : ℕ} {J : ℕ → Fin k} {x : Cell} {i : Fin k}
    (hr : 0 < r) (mx : Maxima r J)
    (pref : Pref r (deviation (k-1)) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (r+i.val)) :
    innerMask (k-1) i.val x = true := by
  simp only [innerMask, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨first_ok hr mx pref prime owner cell, ?_⟩
  intro eq lo hi d
  rw [eq] at owner
  exact cell.2.2 (d.trans (both_sides hr mx owner lo hi))

end SunAdjust
#print axioms SunAdjust.inner_ok
