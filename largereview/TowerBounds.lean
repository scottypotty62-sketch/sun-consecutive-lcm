import TowerPack

/-!
# Factorial and exponent bounds starting at 32768

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Both bounds increase by at most a factor of two in the next block.
-/

namespace SunTower

set_option maxHeartbeats 350000
set_option maxRecDepth 6000


/-- Moving one dyadic block grows the final center by at most a factor two. -/
theorem q_four {s : ℕ} (h : 44 ≤ s) : q (s+4) ≤ 2 * q s := by
  have a := spaced (s+4) (by omega)
  have b := spaced (s+5) (by omega)
  have c := spaced (s+6) (by omega)
  have d := spaced (s+7) (by omega)
  rw [← q_double (by omega : 19 ≤ s)]
  have move (j : ℕ) (h : q j+51 ≤ q (j+1)) : q j ≤ q (j+1) :=
    (Nat.le_add_right (q j) _).trans h
  exact (move _ a).trans ((move _ b).trans ((move _ c).trans (move _ d)))

def cost (l : ℕ) := 2570+((q (4*(l+1))+25)+(q (4*(l+1))+25))+2*(l+1)

theorem cost_bound (l : ℕ) (hl : 15 ≤ l) : 2*(cost l+1) ≤ 2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have h := q_four (s:=4*(n+1)) (by omega)
    rw [pow_succ]
    unfold cost at *
    rw [show 4*(n+1+1) = 4*(n+1)+4 by omega]
    omega

/-- The same doubling argument also controls the product size. -/
theorem exponent_bound (l : ℕ) (hl : 15 ≤ l) :
    4*(l+1)*(4*(l+1)+67)*20 ≤ 7*2^l := by
  induction l, hl using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    have twice (e : ℕ) (he : 64 ≤ e) : (e+4)*(e+4+67) ≤ e*(e+67)*2 := by
      rw [show (e+4)*(e+4+67) = e*e + 75*e + 284 by ring,
          show e*(e+67)*2 = 2*(e*e) + 134*e by ring]
      omega
    have d := twice (4*(n+1)) (by omega)
    rw [pow_succ, show 4*(n+1+1) = 4*(n+1)+4 by omega]
    refine (Nat.mul_le_mul_right 20 d).trans ?_
    rw [Nat.mul_right_comm _ 2 20, ← Nat.mul_assoc 7]
    exact Nat.mul_le_mul_right _ ih

#print axioms SunTower.cost_bound
#print axioms SunTower.exponent_bound
end SunTower
