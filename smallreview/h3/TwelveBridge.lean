import TwelveSound
import SunRows

/-!
# From the length-twelve certificate to the mixed-slope reduction

For a fixed starting residue modulo 120, the largest p-power at a position
can be needed only when gcd(120,p^(floor(log_p(12)))) divides r+i.
The tested factors of the factorial cap impose exactly this contingency.
-/

open Finset SunRows SunSupports
namespace SunTwelve

private def marker (p : Nat) : Nat :=
  if p = 2 then 256 else if p = 3 then 81 else if p = 5 then 25 else 77

private theorem caps : ∀ i : Fin 12, cap i.val = Cap i := by decide +kernel

set_option maxHeartbeats 2500000 in
private theorem parts : ∀ i p : Fin 12, p.val.Prime →
    p.val ^ (Cap i).factorization p.val ∣ (cap i.val).gcd (marker p.val) := by
  decide +kernel

theorem guards (r : Nat) : Guard 120 r (fun i : Fin 12 => need r i.val) := by
  intro p hp lt i d
  apply (parts i ⟨p, lt⟩ hp).trans
  change (cap i.val).gcd (marker p) ∣ need r i.val
  by_cases e : p = 2
  · subst p
    have h : (r+i.val)%8 = 0 := Nat.mod_eq_zero_of_dvd
      ((by decide +kernel : 8 ∣ Nat.gcd 120 (2 ^ Nat.log 2 12)).trans d)
    simp only [need, marker, h, if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _
  by_cases f : p = 3
  · subst p
    have h : (r+i.val)%3 = 0 := Nat.mod_eq_zero_of_dvd
      ((by decide +kernel : 3 ∣ Nat.gcd 120 (3 ^ Nat.log 3 12)).trans d)
    simp only [need, marker, h, if_true, if_neg e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  by_cases g : p = 5
  · subst p
    have h : (r+i.val)%5 = 0 := Nat.mod_eq_zero_of_dvd
      ((by decide +kernel : 5 ∣ Nat.gcd 120 (5 ^ Nat.log 5 12)).trans d)
    simp only [need, marker, h, if_true, if_neg e, if_neg f]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  simp only [need, marker, if_neg e, if_neg f, if_neg g]
  exact dvd_mul_left _ _

theorem asFin {r i n s w : Nat} (h : Coeffs r i n s w) :
    ∃ a : Fin n → Nat, (∀ j, legal r (i+j.val) (a j) = true) ∧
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

theorem covered_hit {z v : Nat} (eq : z ≡ 7*v [MOD 19800000]) (h : Covered v) :
    Hit 12 19800000 z := by
  obtain ⟨r, s, w, hr, cert, bound, period, phase⟩ := h
  have dv : s*120 ∣ 19800000 := Nat.dvd_of_mod_eq_zero period
  have bound' : s ≤ (12-1).factorial := bound
  refine SunRows.hit (P := 120) (R := r) (S := s) (Z := w) (d := fun i => need r i.val)
    ⟨by decide, hr, guards r, bound', dv⟩ ?_ ((eq.of_dvd dv).trans phase)
  obtain ⟨a, ha, hs, hw⟩ := asFin cert
  refine ⟨a, ?_, hs, ?_⟩
  · intro j
    have h := ha j
    simp only [legal, Nat.zero_add, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [← caps]
    exact ⟨h.1.1, Nat.dvd_of_mod_eq_zero h.1.2, Nat.dvd_of_mod_eq_zero h.2⟩
  · simpa only [Nat.zero_add, Nat.mul_comm] using hw

theorem cover_of_complete (all : Complete) : Cover 12 := by
  refine ⟨19800000, by decide, ?_⟩
  intro z _
  let v := z*5657143%19800000
  have hi : v < 19800000 := Nat.mod_lt _ (by decide)
  rcases complete_ok all v hi with h | h
  · exact covered_hit (by unfold Nat.ModEq; dsimp [v]; omega) h
  · exact covered_hit (by unfold Nat.ModEq; dsimp [v]; omega) h

#print axioms SunTwelve.cover_of_complete
end SunTwelve
