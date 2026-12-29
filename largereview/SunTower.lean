import TowerBounds
import DyadicNets

/-!
# Uniform divisor nets above 4096

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
In the three smallest blocks use the individual dyadic certificates.
Larger blocks use the integer recursion and disjoint-interval packing.
-/

namespace SunTower

set_option maxHeartbeats 350000
set_option maxRecDepth 6000
open SunNets

def Good (k t A B : ℕ) : Prop :=
  let X := 2^(4*t)
  X ≤ B ∧ B ≤ A ∧ A^20 ≤ 2^(7*k) ∧ A*B*2^t ∣ ((k-1)/2).factorial ∧
    ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) →
      Cover X B ((X+1)*A*2^t*m) (A*B*2^t*m)

theorem good_mono {k K t A B : ℕ} (hk : K ≤ k) (h : Good K t A B) : Good k t A B := by
  obtain ⟨a,b,c,d,f⟩ := h
  exact ⟨a,b,c.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    d.trans (Nat.factorial_dvd_factorial (by omega)), f⟩

theorem good_large {k l : ℕ} (hl : 15 ≤ l) (hk : 2^l ≤ k) :
    Good k (l+1) (U (4*(l+1))) (V (4*(l+1))) := by
  let e := 4*(l+1)
  obtain ⟨a,b,c⟩ := size e
  refine ⟨a, b, ?_, ?_, ?_⟩
  · refine (Nat.pow_le_pow_left c 20).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide)
      ((exponent_bound l hl).trans (Nat.mul_le_mul_left 7 hk))
  · have le : cost l ≤ (k-1)/2 := by
      have h := cost_bound l hl
      omega
    exact (budget e (l+1) (by unfold e; omega)).trans (Nat.factorial_dvd_factorial le)
  · intro m hm smooth
    exact SunLadder.universal (u:=u) (v:=v) (e:=e) (fun i hi _ =>
      (all_bounds i hi).1) hm smooth

theorem good_dyadic {K t : ℕ} {xs : List ℕ} (h : SunDyadic.Certified K t xs) :
    ∃ A B, Good K t A B := ⟨SunDyadic.upper xs, SunDyadic.lower xs, h⟩

theorem blocks (l : ℕ) (hl : 12 ≤ l) : ∃ A B, Good (2^l) (l+1) A B := by
  by_cases h : 15 ≤ l
  · exact ⟨_,_,good_large h le_rfl⟩
  · have cases : l = 12 ∨ l = 13 ∨ l = 14 := by omega
    rcases cases with rfl|rfl|rfl
    · exact good_dyadic SunDyadic.block4096
    · exact good_dyadic SunDyadic.block8192
    · exact good_dyadic SunDyadic.block16384

/-- A divisor net, including factorial budget and size, for every large length.
The caller may select the dyadic block using only the given lower bounds. -/
theorem certified {k ell : ℕ} (he : 12 ≤ ell) (hk : 2^ell ≤ k) :
    let t := ell+1
    let X := 2^(4*t)
    ∃ U V : ℕ, X ≤ V ∧ V ≤ U ∧ U^20 ≤ 2^(7*k) ∧ U*V*2^t ∣ ((k-1)/2).factorial ∧
      ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) →
        Cover X V ((X+1)*U*2^t*m) (U*V*2^t*m) := by
  obtain ⟨A,B,h⟩ := blocks ell he
  exact ⟨A,B,good_mono hk h⟩

#print axioms SunTower.certified
end SunTower
