import Mathlib.Tactic.Ring

/-!
# Exact correction of two moments by reserved pairs

For Scott Patterson (@scottypotty62-sketch), developed with OpenAI Codex.
Companion to Section 9 of the working preprint on Zhi-Wei Sun's question
https://mathoverflow.net/questions/507228.

The prefix of the list is in order from least to most significant.
Each pair (b,i) gives a radix and the left index of a pair of adjacent sites.
The final radix z and left index j are supplied separately. P is the place
value of the first digit, G the shared divisor and k the length of the block.

The result concerns the arithmetic of the pairs. One has to reserve disjoint
pairs, prove the divisibility tests and reach a small residual to apply it.
It does not settle the full construction or the LCM question by itself.
-/

namespace SunDigits

abbrev Digit := ℕ × ℕ

/-- Product of the radices strictly before the final digit. -/
def width : List Digit → ℕ
  | [] => 1
  | (b, _) :: ds => b * width ds

/-- Conditions only on the sites, radices and short lists of divisors.
The last digit uses the shorter list 1 through z. -/
def Ready (k G z j : ℕ) : ℕ → List Digit → Prop
  | P, [] => 2 ≤ z ∧ z < k ∧ j + 1 ≤ k ∧
      ∀ a : ℕ, 0 < a → a ≤ z → a * P ∣ G
  | P, (b, i) :: ds => 2 ≤ b ∧ i + 1 ≤ k ∧
      (∀ a : ℕ, 0 < a → a < 2*b → a * P ∣ G) ∧
      Ready k G z j (b*P) ds

/-- Relative to entries (b*P,P), the new actual entries x and y give
increments e and v in total mass and first moment. -/
def Place (G P b i e v : ℕ) : Prop :=
  ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ∣ G ∧ y ∣ G ∧
    x + y = (b+1)*P + e ∧ i*x + (i+1)*y = (i*b+(i+1))*P + v

/-- Sum the *actual* increments across all reserved pairs. -/
def Reach (G z j : ℕ) : ℕ → List Digit → ℕ → ℕ → Prop
  | P, [], R, V => Place G P z j R V
  | P, (b, i) :: ds, R, V =>
      ∃ a v r w : ℕ, Place G P b i a v ∧ Reach G z j (b*P) ds r w ∧
        R = a + r ∧ V = v + w

private theorem place {G P b e u : ℕ} (i : ℕ) (hP : 0 < P)
    (hu : u < b) (h₁ : (b-u)*P ∣ G) (h₂ : (1+u+e)*P ∣ G) :
    Place G P b i (e*P) (((i+1)*e+u)*P) := by
  refine ⟨(b-u)*P, (1+u+e)*P, Nat.mul_pos (by omega) hP, Nat.mul_pos (by omega) hP,
    h₁, h₂, ?_, ?_⟩
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring
  · conv => rhs; rw [show b = (b-u)+u by omega]
    ring

private theorem last_lt {G k z j P : ℕ} {ds : List Digit}
    (h : Ready k G z j P ds) : z < k := by
  induction ds generalizing P with
  | nil => exact h.2.1
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    exact ih (P := b*P) h.2.2.2

/-- For each residual mass R with zero last digit, we can vary the
moment independently through a full interval of width T = width ds * z.
The offset Y depends on R but is at most k*R. -/
theorem window {k G z j P R : ℕ} {ds : List Digit} (hP : 0 < P)
    (h : Ready k G z j P ds) (hr : R < width ds) :
    ∃ Y : ℕ, Y ≤ k*R ∧ ∀ u : ℕ, u < width ds * z →
      Reach G z j P ds (R*P) ((Y+u)*P) := by
  induction ds generalizing P R with
  | nil =>
    simp only [width, Nat.one_mul] at hr ⊢
    obtain rfl : R = 0 := by omega
    obtain ⟨_, _, _, hdiv⟩ := h
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro u hu
    simpa only [Reach, Nat.mul_zero, Nat.zero_add, Nat.add_zero] using
      place (G := G) (P := P) (e := 0) j hP hu
        (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨hb, hi, hdiv, htail⟩ := h
    have bp : 0 < b := by omega
    simp only [width] at hr ⊢
    have hr' : R / b < width ds := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm]; exact hr)
    obtain ⟨Y, hy, fill⟩ := ih (Nat.mul_pos bp hP) htail hr'
    refine ⟨(i+1)*(R%b)+b*Y, ?_, ?_⟩
    · calc
        _ ≤ k*(R%b)+b*(k*(R/b)) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ hi) (Nat.mul_le_mul_left _ hy)
        _ = k * (R%b + b*(R/b)) := by ring
        _ = k * R := by rw [Nat.mod_add_div]
    intro u hu
    have hu' : u / b < width ds * z := (Nat.div_lt_iff_lt_mul bp).2 (by
      rw [Nat.mul_comm _ b, ← Nat.mul_assoc]; exact hu)
    have eur := Nat.mod_lt R bp
    have eu := Nat.mod_lt u bp
    have top := place (G := G) (P := P) (e := R % b) i hP eu
      (hdiv _ (by omega) (by omega)) (hdiv _ (by omega) (by omega))
    refine ⟨_, _, _, _, top, fill _ hu', ?_, ?_⟩
    · calc
        R*P = (R%b + b*(R/b))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring
    · calc
        _ = ((i+1)*(R%b)+b*Y+(u%b+b*(u/b)))*P := by rw [Nat.mod_add_div]
        _ = _ := by ring

/-- Every target in the interval [k*R, T) is possible whenever R has
zero final digit. No choice of offset is part of the hypotheses. -/
theorem interval {k G z j R V : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (hr : R < width ds)
    (lo : k*R ≤ V) (hi : V < width ds * z) :
    Reach G z j 1 ds R V := by
  obtain ⟨Y, hy, fill⟩ := window (by decide : 0 < 1) h hr
  have good := fill (V-Y) (by omega)
  rw [Nat.mul_one, Nat.mul_one, Nat.add_sub_of_le (hy.trans lo)] at good
  exact good

/-- The Section 9 stopping test suffices to absorb both residuals. -/
theorem correction {k G z j R B T : ℕ} {ds : List Digit}
    (h : Ready k G z j 1 ds) (ht : T = width ds * z)
    (stop : 2*k*R + 2 ≤ T) (moment : B ≤ k*R) :
    Reach G z j 1 ds R (T/2+B) := by
  rw [Nat.mul_assoc] at stop
  apply interval h
  · by_contra hn
    have lower := Nat.mul_le_mul (Nat.le_of_not_lt hn) (Nat.le_of_lt (last_lt h))
    rw [Nat.mul_comm R k] at lower
    omega
  · omega
  · omega

#print axioms SunDigits.window
#print axioms SunDigits.interval
#print axioms SunDigits.correction

end SunDigits
