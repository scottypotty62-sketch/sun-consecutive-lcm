import TowerPrefix

/-!
# Packing the disjoint factor intervals

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
After the 44th rung all sixteen factors lie in a fresh interval, so the
remaining product has a factorial bound with two copies of that interval.
-/

namespace SunTower

set_option maxHeartbeats 350000
set_option maxRecDepth 6000

theorem grow {A n m : ℕ} (h : A ∣ n.factorial) (lt : n < m) :
    A*m ∣ m.factorial := by
  cases m with
  | zero => omega
  | succ b =>
    rw [Nat.factorial_succ, Nat.mul_comm]
    exact Nat.mul_dvd_mul_left _ (h.trans (Nat.factorial_dvd_factorial (by omega)))

theorem split_square {z a : ℕ} (h : a ≤ z) : z^2-a^2 = (z-a)*(z+a) := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  apply Nat.sub_eq_of_eq_add
  ring

theorem rearrange (A a b c d e f g h i j k l m n o p : ℕ) :
    A * ((g*j)*(f*k)*(c*n)*(b*o) * ((h*i)*(e*l)*(d*m)*(a*p))) =
    A*a*b*c*d*e*f*g*h*i*j*k*l*m*n*o*p := by ring

/-- The factor intervals have width 50, including both end points. -/
theorem interval {z n : ℕ} (h : n+26 ≤ z) :
    n.factorial * (up z * dn z) ∣ (z+25).factorial := by
  unfold up dn
  rw [split_square (show 5 ≤ z by omega), split_square (show 14 ≤ z by omega),
    split_square (show 23 ≤ z by omega), split_square (show 24 ≤ z by omega),
    split_square (show 2 ≤ z by omega), split_square (show 16 ≤ z by omega),
    split_square (show 21 ≤ z by omega), split_square (show 25 ≤ z by omega)]
  rw [rearrange]
  refine grow (n:=z+24) ?_ (by omega)
  refine grow (n:=z+23) ?_ (by omega)
  refine grow (n:=z+21) ?_ (by omega)
  refine grow (n:=z+16) ?_ (by omega)
  refine grow (n:=z+14) ?_ (by omega)
  refine grow (n:=z+5) ?_ (by omega)
  refine grow (n:=z+2) ?_ (by omega)
  refine grow (n:=z-2) ?_ (by omega)
  refine grow (n:=z-5) ?_ (by omega)
  refine grow (n:=z-14) ?_ (by omega)
  refine grow (n:=z-16) ?_ (by omega)
  refine grow (n:=z-21) ?_ (by omega)
  refine grow (n:=z-23) ?_ (by omega)
  refine grow (n:=z-24) ?_ (by omega)
  refine grow (n:=z-25) ?_ (by omega)
  refine grow (n:=n) ?_ (by omega)
  exact dvd_refl _

theorem step_rearrange {A B c d : ℕ} (a b : ℕ) (h : A*B ∣ c*(d*d)) :
    A*a*a*(B*b*b) ∣ c*(d*(a*b)*(d*(a*b))) := by
  rw [show A*a*a*(B*b*b) = A*B*((a*b)*(a*b)) by ring,
      show c*(d*(a*b)*(d*(a*b))) = c*(d*d)*((a*b)*(a*b)) by ring]
  exact Nat.mul_dvd_mul_right h _

/-- The two products from index 45 onwards fit inside two factorials. -/
theorem packed (e : ℕ) (he : 44 ≤ e) :
    U e * V e ∣ (Nat.factorial 2570) * ((q e + 25).factorial * (q e + 25).factorial) := by
  induction e, he using Nat.le_induction with
  | base => exact start_packed.trans (Nat.dvd_mul_right ..)
  | succ n hn ih =>
    have sep := spaced n hn
    have grow₁ : (q n+25).factorial * (u (n+1)*v (n+1)) ∣ (q (n+1)+25).factorial := by
      simp only [u,v,if_neg (show ¬ n+1 ≤ 18 by omega)]
      exact interval (by omega)
    rw [U_right,V_right]
    refine dvd_trans ?_ (Nat.mul_dvd_mul_left (Nat.factorial 2570) (Nat.mul_dvd_mul grow₁ grow₁))
    exact step_rearrange _ _ ih

theorem twos (t : ℕ) : 2^t ∣ (2*t).factorial := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ, Nat.mul_succ]
    have dd : 2 ∣ 2*t+2 := ⟨t+1, by omega⟩
    exact (Nat.mul_dvd_mul_left _ dd).trans (grow ih (by omega))

theorem budget (e t : ℕ) (he : 44 ≤ e) :
    U e * V e * 2^t ∣ (2570+((q e+25)+(q e+25))+2*t).factorial := by
  have pair := Nat.factorial_mul_factorial_dvd_factorial_add (q e+25) (q e+25)
  have full := (packed e he).trans ((Nat.mul_dvd_mul_left _ pair).trans
    (Nat.factorial_mul_factorial_dvd_factorial_add ..))
  exact (Nat.mul_dvd_mul full (twos t)).trans (Nat.factorial_mul_factorial_dvd_factorial_add ..)

#print axioms SunTower.budget
end SunTower
