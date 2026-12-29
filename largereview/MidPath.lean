import MidScalar

/-!
# A uniform scalar certificate within each band

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Use the same low-precision net throughout the exterior and for the
final nested steps. The intermediate nested steps have a second,
higher-precision option. Each proof works for every smaller cap.
-/

namespace SunMid
open SunTail
set_option maxHeartbeats 800000

abbrev Path (k G : ℕ) (b : Band) := Scalar k G (2^78) b.s b.g b.J (need k b)

variable {k G i A : ℕ} {b : Band}

theorem slow_path (h : Bounds k b) (low : Low k G) (n : ℕ)
    (start : b.s ≤ i) (room : i+n ≤ b.s+b.J)
    (cost : A*2^(k-1+b.w) ≤ M k) (amt : A < 2^(65+16*n)) : Path k G b i A := by
  induction n generalizing i A with
  | zero =>
    exact Scalar.done (final_cap h.limit amt)
  | succ n ih =>
    by_cases endNow : A < 2^65
    · exact Scalar.done (final_cap h.limit endNow)
    obtain ⟨U,V,cu,cv,net⟩ := low
    have step : Step k b.s b.g i A 212497 V 2 :=
      inner_step h i start (by decide) (by omega) (by omega)
    have gain : 2*2^16 ≤ 212497 := by decide
    refine Scalar.step (by omega) net step ?_ ?_
    · rw [need,if_neg start.not_gt]
      exact power_fit cost (cu.trans (Nat.pow_le_pow_right (by decide) h.exp))
    · rw [show 65+16*(n+1)=65+16*n+16 by omega] at amt
      exact ih (by omega) (by omega) (retain gain cost) (shorten gain amt)

theorem fast_path (h : Bounds k b) (low : Low k G) (high : High k G b) (n : ℕ)
    (start : b.s ≤ i) (room : i+n+b.lo ≤ b.s+b.J)
    (cost : A*2^(k-1+b.w) ≤ M k) (amt : A < 2^(b.w+4+(b.e-1)*n)) :
    Path k G b i A := by
  have last (j a : ℕ) (st : b.s ≤ j) (rm : j+b.lo ≤ b.s+b.J)
      (c : a*2^(k-1+b.w) ≤ M k) (tiny : a < 2^(b.w+4)) : Path k G b j a :=
    slow_path h low b.lo st rm c (tiny.trans_le (Nat.pow_le_pow_right (by decide) h.slow))
  induction n generalizing i A with
  | zero =>
    rw [Nat.mul_zero,Nat.add_zero] at amt
    exact last i A start room cost amt
  | succ n ih =>
    by_cases stop : A < 2^(b.w+4)
    · exact last i A start (by omega) cost stop
    obtain ⟨U,V,cu,cv,net⟩ := high
    have eh := h.precise
    have wh := h.big
    have x : 65536 ≤ 2^b.e :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show 16 ≤ b.e by omega)
    have cap : 2*2^b.e ≤ A := by
      rw [← pow_succ']
      exact (Nat.pow_le_pow_right (by decide) (by omega : b.e+1 ≤ b.w+4)).trans (le_of_not_gt stop)
    have minV : 16*V ≤ A := by
      rw [show 16*V = V*2^4 by ring]
      exact (Nat.mul_le_mul_right _ cv).trans ((pow_add 2 b.w 4).symm.le.trans (le_of_not_gt stop))
    have gain : 2*2^(b.e-1) ≤ 2^b.e := (double_power _ (by omega)).le
    refine Scalar.step (by omega) net (inner_step h i start x cap minV) ?_ ?_
    · rw [need,if_neg start.not_gt]
      exact power_fit cost cu
    · rw [Nat.mul_succ,← Nat.add_assoc] at amt
      exact ih (by omega) (by omega) (retain gain cost) (shorten gain amt)

theorem transition (h : Bounds k b) (low : Low k G) (high : High k G b)
    (bound : A * 2^b.B ≤ M k) : Path k G b b.s A := by
  have cap := (Nat.mul_le_mul_left A
    (Nat.pow_le_pow_right (by decide : 0 < 2) h.enough)).trans bound
  have amt : A < 2^(b.w+4+(b.e-1)*b.hi) := by
    have e := bound.trans_lt (h.budget.trans_le (Nat.pow_le_pow_right (by decide) h.fast))
    rw [pow_add 2 b.B,Nat.mul_comm (2^b.B)] at e
    exact Nat.lt_of_mul_lt_mul_right e
  exact fast_path h low high b.hi le_rfl (by unfold Band.J; omega) cap amt

theorem outer_path (h : Bounds k b) (low : Low k G) (high : High k G b)
    (n : ℕ) (pos : i+n+1=b.s) (bound : A * 2^(b.R+13*i) ≤ M k) :
    Path k G b i A := by
  have first {a j : ℕ} (start : j < b.s) (c : a * 2^(b.R+13*j) ≤ M k)
      (u : ℕ) (h₁ : u ≤ 2^78) : a*u ≤ need k b j := by
    rw [need,if_pos start]
    refine power_fit (v:=78) ?_ h₁
    have z := h.save
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))).trans c
  induction n generalizing i A with
  | zero =>
    by_cases small : A < 2^65
    · exact Scalar.done (final_cap h.limit small)
    obtain ⟨U,V,cu,cv,net⟩ := low
    have z : i < b.s := by omega
    have step := outer_step k b i z (le_of_not_gt small) cv (by decide : 2 ≤ 2048)
      le_rfl (by rw [if_neg (by omega : ¬ i+1 < b.s)]; exact h.trans)
    refine Scalar.step (by omega) net step (first z bound U cu) ?_
    have cost := hold (by decide : 2048*2^6 ≤ 212497) bound
    rw [show b.R+13*i+6=b.B by unfold Band.B; omega] at cost
    rw [show i+1=b.s by omega]
    exact transition h ⟨U,V,cu,cv,net⟩ high cost
  | succ n ih =>
    by_cases small : A < 2^65
    · exact Scalar.done (final_cap h.limit small)
    obtain ⟨U,V,cu,cv,net⟩ := low
    have z : i < b.s := by omega
    have step := outer_step k b i z (le_of_not_gt small) cv (by decide : 2 ≤ 16)
      (by decide) (by rw [if_pos (by omega : i+1 < b.s)]; decide)
    refine Scalar.step (by omega) net step (first z bound U cu) ?_
    have cost := hold (by decide : 16*2^13 ≤ 212497) bound
    rw [show b.R+13*i+13=b.R+13*(i+1) by omega] at cost
    exact ih (by omega) cost

theorem full_path (h : Bounds k b) (low : Low k G) (high : High k G b)
    (size : A*2^b.R ≤ M k) : Path k G b 0 A :=
  outer_path h low high (b.s-1) (by have := h.outer; omega) size

#print axioms SunMid.full_path
end SunMid
