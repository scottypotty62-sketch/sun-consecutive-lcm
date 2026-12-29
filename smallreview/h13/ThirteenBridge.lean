import ThirteenSound
import SunReflect

/-!
# From the interval-free certificate to the mixed-slope test at length 13

The starting modulus varies among grids. The p-power guard is verified
for arbitrary such moduli. Reflection uses SunRows.reflect, which reverses
all coefficients and changes the starting residue.
-/

open Finset SunRows
namespace SunThirteen

private def marker (p : Nat) : Nat :=
  if p = 2 then 1024 else if p = 3 then 243 else if p = 5 then 25 else p

private theorem caps : ∀ i : Fin 13, cap i.val = Cap i := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem parts : ∀ i p : Fin 13, p.val.Prime →
    p.val ^ (Cap i).factorization p.val ∣ (cap i.val).gcd (marker p.val) := by
  decide +kernel

private theorem primes : ∀ p : Fin 13, p.val.Prime →
    p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 11 := by
  decide +kernel

theorem guards (P r : Nat) : Guard P r (fun i : Fin 13 => need P r i.val) := by
  intro p hp lt i d
  apply (parts i ⟨p, lt⟩ hp).trans
  change (cap i.val).gcd (marker p) ∣ need P r i.val
  have a : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 := primes ⟨p,lt⟩ hp
  rcases a with rfl|rfl|rfl|rfl|rfl
  · rw [show 2 ^ Nat.log 2 13 = 8 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 1024 ∣ need P r i.val
    simp only [need, h, if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _
  · rw [show 3 ^ Nat.log 3 13 = 9 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 243 ∣ need P r i.val
    simp only [need, h, if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  · rw [show 5 ^ Nat.log 5 13 = 5 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 25 ∣ need P r i.val
    simp only [need, h, if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · rw [show 7 ^ Nat.log 7 13 = 7 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 7 ∣ need P r i.val
    simp only [need, h, if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · rw [show 11 ^ Nat.log 11 13 = 11 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 11 ∣ need P r i.val
    simp only [need, h, if_true]
    exact dvd_mul_left _ _

theorem asFin {p r i n s w : Nat} (h : Coeffs p r i n s w) :
    ∃ a : Fin n → Nat, (∀ j, legal p r (i+j.val) (a j) = true) ∧
      (∑ j, a j) = s ∧ (∑ j, (i+j.val)*a j) = w := by
  induction h with
  | nil => exact ⟨Fin.elim0, fun j => Fin.elim0 j, by simp, by simp⟩
  | @cons i c n s w hc _ ih =>
    obtain ⟨a, ha, hs, hw⟩ := ih
    refine ⟨Fin.cons c a, ?_, ?_, ?_⟩
    · intro j
      refine Fin.cases ?_ (fun t => ?_) j
      · simpa using hc
      · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha t
    · simp [Fin.sum_univ_succ, hs]
    · rw [Fin.sum_univ_succ]
      simpa only [Fin.val_zero, Fin.val_succ, Fin.cons_zero, Fin.cons_succ, Nat.add_zero,
        Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using congrArg (i*c + ·) hw

theorem covered_hit {z v : Nat} (eq : z ≡ 7*v [MOD 81259200]) (h : Covered v) :
    Hit 13 81259200 z := by
  obtain ⟨p,r,s,w,hr,cert,bound,period,phase⟩ := h
  have dv : s*p ∣ 81259200 := Nat.dvd_of_mod_eq_zero period
  have bound' : s ≤ (13-1).factorial := bound
  refine SunRows.hit (P := p) (R := r) (S := s) (Z := w) (d := fun i => need p r i.val)
    ⟨by omega, hr, guards p r, bound', dv⟩ ?_ ((eq.of_dvd dv).trans phase)
  obtain ⟨a, ha, hs, hw⟩ := asFin cert
  refine ⟨a, ?_, hs, ?_⟩
  · intro j
    have h := ha j
    simp only [legal, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [← caps]
    exact ⟨h.1.1, Nat.dvd_of_mod_eq_zero h.1.2, Nat.dvd_of_mod_eq_zero h.2⟩
  · simpa only [Nat.zero_add, Nat.mul_comm] using hw

theorem cover_of_complete (all : Complete) : Cover 13 := by
  refine ⟨81259200, by decide, ?_⟩
  intro z _
  let v := z*69650743%81259200
  have hi : v < 81259200 := Nat.mod_lt _ (by decide)
  have eq : z ≡ 7*v [MOD 81259200] := by unfold Nat.ModEq; dsimp [v]; omega
  rcases complete_ok all v hi with h | ⟨u,hu,e⟩
  · exact covered_hit eq h
  · apply SunRows.reflect (covered_hit (Nat.ModEq.refl _) hu)
    apply Nat.dvd_of_mod_eq_zero
    unfold Nat.ModEq at eq
    omega

#print axioms SunThirteen.cover_of_complete
end SunThirteen
