import DivisorNets

/-!
# A ratio ladder of arbitrary length

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
This proves the iteration in Section 11 of the LCM preprint and the
constant-difference polynomial identity from MacLeod cited there.
It separates the interval argument from the size and packing estimates.
-/

namespace SunLadder
open SunNets

/-- MacLeod's symmetric identity, in the orientation used in the proof. -/
theorem gap (z : ℤ) :
    (z^2-5^2)*(z^2-14^2)*(z^2-23^2)*(z^2-24^2) =
    (z^2-2^2)*(z^2-16^2)*(z^2-21^2)*(z^2-25^2) + 1210809600 := by
  ring

/-- A band for one ratio. This expresses the inequalities without
division. The three inequalities on u = v + d use a positive gap d. -/
def Band (p u v : ℕ) : Prop :=
  0 < v ∧ ∃ d, u = v+d ∧ p*d ≤ v ∧ v ≤ 2*p*d

private lemma join {p u v X V W : ℕ} (hp : 0 < p) (g : Band p u v)
    (ready : (p+1)*(X*V) ≤ p*W) : X*(V*u) ≤ W*v := by
  obtain ⟨hv,d,rfl,lo,hi⟩ := g
  apply Nat.le_of_mul_le_mul_left _ hp
  calc
    p*(X*(V*(v+d))) = (p*v+p*d)*(X*V) := by ring
    _ ≤ (p*v+v)*(X*V) := Nat.mul_le_mul_right _ (Nat.add_le_add_left lo _)
    _ = v*((p+1)*(X*V)) := by ring
    _ ≤ v*(p*W) := Nat.mul_le_mul_left _ ready
    _ = p*(W*v) := by ac_rfl

private lemma twice {p u v X V W : ℕ} (g : Band p u v)
    (ready : (p+1)*(X*V) ≤ p*W) :
    (p+2)*(X*(V*v*v)) ≤ p*(W*u*u) := by
  obtain ⟨hv,d,rfl,lo,hi⟩ := g
  have gain : (p+1)*(v*v) ≤ p*((v+d)*(v+d)) := by
    calc
      (p+1)*(v*v) = p*(v*v)+v*v := by ring
      _ ≤ p*(v*v)+(2*p*d)*v := Nat.add_le_add_left (Nat.mul_le_mul_right _ hi) _
      _ ≤ p*(v*v)+(2*p*d)*v+p*(d*d) := Nat.le_add_right _ _
      _ = p*((v+d)*(v+d)) := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < p+1 by omega)
  calc
    (p+1)*((p+2)*(X*(V*v*v))) = ((p+1)*(X*V))*((p+2)*(v*v)) := by ac_rfl
    _ ≤ (p*W)*((p+2)*(v*v)) := Nat.mul_le_mul_right _ ready
    _ = W*((p*(p+2))*(v*v)) := by ac_rfl
    _ ≤ W*((p*(p+2)+1)*(v*v)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
    _ = (W*(p+1))*((p+1)*(v*v)) := by ring
    _ ≤ (W*(p+1))*(p*((v+d)*(v+d))) := Nat.mul_le_mul_left _ gain
    _ = (p+1)*(p*(W*(v+d)*(v+d))) := by ac_rfl

/-- Product of the two copies for each index from s+1 up to s+n. -/
def prod (w : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | s, n+1 => prod w (s+1) n * w (s+1) * w (s+1)

def ladder (u v : ℕ → ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | _, 0 => []
  | s, n+1 => (u (s+1),v (s+1)) :: (u (s+1),v (s+1)) :: ladder u v (s+1) n

theorem build {e : ℕ} {u v : ℕ → ℕ}
    (bands : ∀ i, 0 < i → i ≤ e → Band (2^i) (u i) (v i))
    (s n : ℕ) (total : s+n=e) :
    Chain (2^e) (ladder u v s n) (prod u s n) (prod v s n) ∧
      (2^s+1)*(2^e*prod v s n) ≤ 2^s*((2^e+1)*prod u s n) := by
  induction n generalizing s with
  | zero =>
    rw [Nat.add_zero] at total
    subst s
    exact ⟨⟨rfl,rfl⟩,by simp only [prod, Nat.mul_one]; exact le_of_eq (Nat.mul_comm _ _)⟩
  | succ n ih =>
    obtain ⟨hchain,ready⟩ := ih (s+1) (by omega)
    have g := bands (s+1) (by omega) (by omega)
    have first := join (Nat.pow_pos (by decide)) g ready
    have le : v (s+1) ≤ u (s+1) := by
      obtain ⟨_,d,eq,_⟩ := g
      exact eq ▸ Nat.le_add_right _ _
    have second : 2^e*(prod v (s+1) n*v (s+1)*u (s+1)) ≤
        ((2^e+1)*(prod u (s+1) n*u (s+1)))*v (s+1) := by
      calc
        _ = 2^e*(prod v (s+1) n*u (s+1))*v (s+1) := by ac_rfl
        _ ≤ ((2^e+1)*prod u (s+1) n*v (s+1))*u (s+1) := Nat.mul_le_mul first le
        _ = _ := by ac_rfl
    refine ⟨⟨_,_,⟨_,_,hchain,g.1,le,first,rfl,rfl⟩,g.1,le,second,rfl,rfl⟩,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 2)
    have gain := twice g ready
    rw [Nat.pow_succ] at gain
    simp only [prod]
    convert gain using 1 <;> ring

/-- The final net, including the extra power of two and any factor m
whose prime divisors are at most that power of two. -/
theorem universal {e t m : ℕ} {u v : ℕ → ℕ}
    (bands : ∀ i, 0 < i → i ≤ e → Band (2^i) (u i) (v i))
    (pos : 0 < m) (small : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t) :
    let U := prod u 0 e
    let V := prod v 0 e
    Cover (2^e) V ((2^e+1)*U*2^t*m) (U*V*2^t*m) := by
  obtain ⟨list,wide⟩ := build bands 0 e (Nat.zero_add _)
  refine ratio (Nat.pow_pos (by decide)) list ?_ pos small
  rw [Nat.pow_zero, Nat.one_mul] at wide
  calc
    _ = (1+1)*(2^e*prod v 0 e) := by ring
    _ ≤ _ := wide

#print axioms SunLadder.gap
#print axioms SunLadder.universal

end SunLadder
