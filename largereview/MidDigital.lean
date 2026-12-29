import MidScalar
import SunCensus

/-!
# One radix system for lengths 301 to 4095

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
All thirteen radices equal 64. Every required digit, even at the
highest place, divides 150! and so divides the common modulus.
-/

namespace SunMid
open SunTail

set_option maxHeartbeats 650000

def digits := List.replicate 12 (64 : ℕ)

theorem total : digits.prod*64=2^78 := by decide +kernel

theorem base_factorial {k : ℕ} (hk : 301 ≤ k) :
    (Nat.factorial 150) ∣ SunExact.G k :=
  (Nat.factorial_dvd_factorial (by omega : 150 ≤ (k-1)/2)).trans (common_le_G (by omega))

theorem check : ∀ a : Fin 128, 0 < a.val → (Nat.factorial 150) % (a.val*64^12) = 0 := by
  decide +kernel

theorem digit_ok {k : ℕ} (hk : 301 ≤ k)
    (a j : ℕ) (h : 0 < a) (ah : a < 128) (jh : j ≤ 12) : a*64^j ∣ SunExact.G k := by
  have d : a*64^12 ∣ Nat.factorial 150 := Nat.dvd_of_mod_eq_zero (check ⟨a,ah⟩ h)
  exact (mul_dvd_mul_left a (pow_dvd_pow 64 jh)).trans (d.trans (base_factorial hk))

theorem prefix_place {k : ℕ} (hk : 301 ≤ k) (j n : ℕ) (h : j+n=12) :
    Radices k (SunExact.G k) 64 (64^j) (List.replicate n 64) := by
  induction n generalizing j with
  | zero =>
    rw [List.replicate_zero,Radices]
    exact ⟨by decide, by omega, fun a ha hb => digit_ok hk a j ha (by omega) (by omega)⟩
  | succ n ih =>
    rw [List.replicate_succ,Radices]
    refine ⟨by decide, fun a ha hb => digit_ok hk a j ha hb (by omega),?_⟩
    rw [← pow_succ']
    exact ih (j+1) (by omega)

theorem places {k : ℕ} (hk : 301 ≤ k) :
    Radices k (SunExact.G k) 64 1 digits :=
  prefix_place hk 0 12 rfl

#print axioms SunMid.places
end SunMid
