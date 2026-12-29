import UnboundedNets

/-!
# Infinite ladder using an eight-step integer sequence

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
This is a variant of the construction in Sections 11 and 11b of the
preprint on the LCM question of Zhi-Wei Sun. The eight seeds double
every eight indices. This keeps all estimates in natural numbers.
-/

namespace SunTower

set_option maxHeartbeats 2000000

/-- Induction with stride eight. -/
theorem byEight (b : ℕ) (P : ℕ → Prop)
    (init : ∀ n, b ≤ n → n < b+8 → P n)
    (next : ∀ n, b ≤ n → P n → P (n+8)) (n : ℕ) (hn : b ≤ n) : P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn' : n < b+8
    · exact init n hn hn'
    · have h₁ : b ≤ n-8 := by omega
      have h₂ := next (n-8) h₁ (ih (n-8) (by omega) h₁)
      rwa [Nat.sub_add_cancel (by omega : 8 ≤ n)] at h₂

def seat : ℕ → ℕ
  | 0 => 76
  | 1 => 83
  | 2 => 90
  | 3 => 98
  | 4 => 107
  | 5 => 117
  | 6 => 127
  | 7 => 139
  | n+8 => 2 * seat n

/-- The centers used from index 19 onward. -/
def q (s : ℕ) := seat (s-19)

theorem q_double {s : ℕ} (hs : 19 ≤ s) : q (s+8) = 2*q s := by
  unfold q
  rw [show s+8-19 = s-19+8 by omega, seat]

theorem spaced (s : ℕ) (hs : 44 ≤ s) : q s + 51 ≤ q (s+1) := by
  refine byEight 44 (fun n => q n + 51 ≤ q (n+1)) ?_ ?_ s hs
  · have base : ∀ i : Fin 8, q (44+i.val) + 51 ≤ q (44+i.val+1) := by decide +kernel
    intro n h₁ h₂
    have h := base ⟨n-44, by omega⟩
    simpa only [Nat.add_sub_cancel' h₁] using h
  · intro n hn ih
    rw [show n+8+1 = n+1+8 by omega, q_double (s:=n) (by omega),
      q_double (s:=n+1) (by omega)]
    omega

def C : ℕ := 1210809600

def up (z : ℕ) : ℕ := (z^2-5^2)*(z^2-14^2)*(z^2-23^2)*(z^2-24^2)
def dn (z : ℕ) : ℕ := (z^2-2^2)*(z^2-16^2)*(z^2-21^2)*(z^2-25^2)

theorem offset (z : ℕ) (hz : 25 ≤ z) : up z = dn z + C := by
  have e (a : ℕ) (ha : a ≤ 25) : ((z^2-a^2 : ℕ) : ℤ) = (z : ℤ)^2 - (a : ℤ)^2 := by
    rw [Nat.cast_sub (Nat.pow_le_pow_left (le_trans ha hz) _)]
    push_cast
    rfl
  apply Int.ofNat_injective
  change ((up z : ℕ) : ℤ) = ((dn z + C : ℕ) : ℤ)
  unfold up dn C
  simp only [Nat.cast_mul,Nat.cast_add]
  rw [e 5 (by decide), e 14 (by decide), e 23 (by decide), e 24 (by decide),
      e 2 (by decide), e 16 (by decide), e 21 (by decide), e 25 (by decide)]
  exact SunLadder.gap z

theorem up_le (z : ℕ) : up z ≤ z^8 := by
  calc
    up z ≤ z^2*z^2*z^2*z^2 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le ..)
        (Nat.sub_le ..)) (Nat.sub_le ..)) (Nat.sub_le ..)
    _ = z^8 := by ring

theorem dn_double (z : ℕ) : 256*dn z ≤ dn (2*z) := by
  have e (a : ℕ) : 4*(z^2-a^2) ≤ (2*z)^2-a^2 := by
    rw [mul_pow]
    omega
  calc
    256*dn z = (4*(z^2-2^2))*(4*(z^2-16^2))*(4*(z^2-21^2))*(4*(z^2-25^2)) := by
      unfold dn
      ring
    _ ≤ dn (2*z) := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
      (e 2) (e 16)) (e 21)) (e 25)

/-- Bounds for every big ratio pair, including the start of the ladder. -/
theorem seed_bounds (s : ℕ) (hs : 19 ≤ s) :
    25 ≤ q s ∧ 2^s*C ≤ dn (q s) ∧ q s ^ 8 ≤ 2*2^s*C := by
  refine byEight 19 (fun n => 25 ≤ q n ∧ 2^n*C ≤ dn (q n) ∧ q n ^ 8 ≤ 2*2^n*C) ?_ ?_ s hs
  · have base : ∀ i : Fin 8, 25 ≤ q (19+i.val) ∧ 2^(19+i.val)*C ≤ dn (q (19+i.val)) ∧
        q (19+i.val) ^ 8 ≤ 2*2^(19+i.val)*C := by decide +kernel
    intro n h₁ h₂
    have h := base ⟨n-19, by omega⟩
    simpa only [Nat.add_sub_cancel' h₁] using h
  · intro n hn ih
    obtain ⟨a,b,c⟩ := ih
    rw [q_double hn, pow_add, mul_pow]
    refine ⟨by omega, ?_, ?_⟩
    · calc
        _ = 256*(2^n*C) := by ring
        _ ≤ 256*dn (q n) := Nat.mul_le_mul_left _ b
        _ ≤ _ := dn_double _
    · calc
        _ ≤ 2^8*(2*2^n*C) := Nat.mul_le_mul_left _ c
        _ = _ := by ring


/-- The first eighteen choices come from the ordinary square construction.
The entry at zero is unused. -/
def x (s : ℕ) : ℕ :=
  [2,2,3,3,5,6,9,12,17,23,33,46,65,91,129,182,257,363,513].getD s 0

def u (s : ℕ) := if s ≤ 18 then (x s)^2 else up (q s)
def v (s : ℕ) := if s ≤ 18 then (x s)^2 - 1 else dn (q s)

theorem all_bounds (s : ℕ) (hs : 0 < s) :
    SunLadder.Band (2^s) (u s) (v s) ∧ 2^s ≤ v s ∧ v s ≤ u s ∧ u s ≤ 2^(s+33) := by
  have hp : 0 < 2^s := Nat.pow_pos (by decide)
  by_cases h : s ≤ 18
  · have init : ∀ i : Fin 19, 0 < i.val →
        u i.val = v i.val + 1 ∧ 2^i.val ≤ v i.val ∧ v i.val ≤ 2*2^i.val ∧
        u i.val ≤ 2^(i.val+33) := by decide +kernel
    obtain ⟨a,b,c,d⟩ := init ⟨s,by omega⟩ hs
    exact ⟨⟨hp.trans_le b, 1, a, by rw [Nat.mul_one]; exact b,
      by rw [Nat.mul_one]; exact c⟩, b, a ▸ (Nat.le_succ _), d⟩
  · simp only [u,v,if_neg h]
    obtain ⟨ql,b,ub⟩ := seed_bounds s (by omega)
    have a := offset _ ql
    have c := (up_le _).trans ub
    have e : 2^s ≤ dn (q s) := le_trans (by unfold C; omega : 2^s ≤ 2^s*C) b
    have d : dn (q s) ≤ up (q s) := by omega
    refine ⟨⟨hp.trans_le e, C, a, b, d.trans c⟩, e, d, c.trans ?_⟩
    rw [pow_add]
    calc
      _ = 2^s*(2*C) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ (by decide)

theorem prod_right (w : ℕ → ℕ) (s n : ℕ) :
    SunLadder.prod w s (n+1) = SunLadder.prod w s n * w (s+n+1) * w (s+n+1) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    change SunLadder.prod w (s+1) (n+1) * w (s+1) * w (s+1) =
      SunLadder.prod w (s+1) n * w (s+1) * w (s+1) * w (s+(n+1)+1) * w (s+(n+1)+1)
    rw [ih,show s+1+n+1 = s+(n+1)+1 by omega]
    ac_rfl

def U (e : ℕ) := SunLadder.prod u 0 e
def V (e : ℕ) := SunLadder.prod v 0 e

theorem U_right (e : ℕ) : U (e+1) = U e * u (e+1) * u (e+1) := by
  simp only [U,prod_right,Nat.zero_add]

theorem V_right (e : ℕ) : V (e+1) = V e * v (e+1) * v (e+1) := by
  simp only [V,prod_right,Nat.zero_add]

theorem size (e : ℕ) : 2^e ≤ V e ∧ V e ≤ U e ∧ U e ≤ 2^(e*(e+67)) := by
  induction e with
  | zero => decide +kernel
  | succ e ih =>
    obtain ⟨a,b,c⟩ := ih
    obtain ⟨_,d,f,g⟩ := all_bounds (e+1) (by omega)
    have epos : 1 ≤ V e := le_trans (Nat.pow_pos (by decide : 0 < 2)) a
    have vpos : 1 ≤ v (e+1) := le_trans (Nat.pow_pos (by decide : 0 < 2)) d
    rw [V_right,U_right]
    refine ⟨?_, Nat.mul_le_mul (Nat.mul_le_mul b f) f, ?_⟩
    · have lo := Nat.mul_le_mul (Nat.mul_le_mul epos vpos) d
      simpa only [Nat.one_mul] using lo
    · calc
        _ ≤ 2^(e*(e+67)) * 2^(e+1+33) * 2^(e+1+33) := Nat.mul_le_mul (Nat.mul_le_mul c g) g
        _ = _ := by rw [← pow_add,← pow_add]; congr 1; ring

#print axioms SunTower.all_bounds
#print axioms SunTower.size
#print axioms SunTower.spaced

end SunTower
