import SunBalance

/-!
# From integer divisor chains to affine nets

Each leaf is one positive divisor. The join condition is the integer gap
test X(v-u) ≤ u, written without subtraction. Endpoints may overlap.
The chains need not include every divisor or be perfectly sorted.
-/

namespace SunAffine
set_option maxHeartbeats 1000000

inductive Chain (F X : ℕ) : ℕ → ℕ → Prop where
  | leaf {d : ℕ} (pos : 0 < d) (dvd : d ∣ F) : Chain F X d d
  | join {a b c d : ℕ} (first : Chain F X a b) (last : Chain F X c d)
      (link : X*c ≤ (X+1)*b) : Chain F X a d

theorem Chain.round {F X u v : ℕ} (path : Chain F X u v)
    (z : ℚ) (lo : u ≤ z) (hi : (X : ℚ)*z ≤ (X+1 : ℚ)*v) :
    ∃ x : ℕ, 0 < x ∧ x ∣ F ∧ (x : ℚ) ≤ z ∧ (X+1 : ℚ)*(z-x) ≤ z := by
  induction path with
  | @leaf d pos dvd =>
    exact ⟨d,pos,dvd,lo,by linarith only [hi]⟩
  | @join a b c d _ _ link left right =>
    by_cases inR : (c : ℚ) ≤ z
    · exact right inR hi
    · apply left lo
      have step : (X : ℚ)*c ≤ (X+1 : ℚ)*b := by exact_mod_cast link
      exact (mul_le_mul_of_nonneg_left (le_of_not_ge inR) (Nat.cast_nonneg X)).trans step

private theorem majorant {m : Step} {X : ℕ} {z v : ℚ} (hb : 0 ≤ m.b)
    (hz : 0 ≤ z) (h : z ≤ v) (endpt : v ≤ (X+1 : ℚ)*shortfall m v) :
    z ≤ (X+1 : ℚ)*shortfall m z := by
  unfold shortfall at *
  by_cases slope : 0 ≤ 1-(X+1 : ℚ)*m.a
  · have e := mul_le_mul_of_nonneg_left h slope
    linarith only [endpt,e]
  · have e := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge slope) hz
    have b := mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℚ) X) zero_le_one) hb
    linarith only [e,b]

/-- A finite band over which an affine downward error bound works. The
first constructor handles one relative gap bound, the second chains bands. -/
inductive Bands (m : Step) (s : Site) : ℚ → ℚ → Prop where
  | one {X u v : ℕ} {l h : ℚ} (path : Chain s.F X u v) (start : u ≤ l)
      (stop : (X : ℚ)*h ≤ (X+1 : ℚ)*v) (test : h ≤ (X+1 : ℚ)*shortfall m h) :
      Bands m s l h
  | join {a b c d : ℚ} (low : Bands m s a b) (high : Bands m s c d)
      (overlap : c ≤ b) : Bands m s a d

theorem Bands.round {m : Step} {s : Site} {l h : ℚ}
    (rows : Bands m s l h) (hb : 0 ≤ m.b)
    (z : ℚ) (lo : l ≤ z) (hi : z ≤ h) :
    ∃ x : ℕ, 0 < x ∧ x ∣ s.F ∧ (x : ℚ) ≤ z ∧ z-x ≤ shortfall m z := by
  induction rows with
  | @one X u v l h path start stop test =>
    have cover := (mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg X)).trans stop
    obtain ⟨x,pos,dvd,lower,upper⟩ := path.round z (start.trans lo) cover
    have hz := (Nat.cast_nonneg u).trans (start.trans lo)
    have hx := add_pos_of_nonneg_of_pos (Nat.cast_nonneg (α := ℚ) X) zero_lt_one
    exact ⟨x,pos,dvd,lower,le_of_mul_le_mul_left (upper.trans (majorant hb hz hi test)) hx⟩
  | @join a b c d _ _ overlap left right =>
    rcases le_total z b with h | h
    · exact left lo h
    · exact right (overlap.trans h) hi

theorem Bands.net {m : Step} {s : Site}
    (rows : Bands m s s.lo s.hi) (hb : 0 ≤ m.b) : Net m s :=
  fun z h => rows.round hb z h.1 h.2

#print axioms SunAffine.Chain.round
#print axioms SunAffine.Bands.net
end SunAffine
