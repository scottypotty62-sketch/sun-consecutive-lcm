import SunCell
/-!
# Plausible owners after rescaling

All predicates are necessary conditions for the true owner at a given
site. The lower power of the field must divide the scaled distance from
the anchor. If its upper test divides both this distance and the scaled
power H, then it would divide the anchor too.
-/
namespace SunAdjust
open SunStart SunMiddle
set_option maxHeartbeats 1200000

def firstMask (K i : ℕ) (x : Cell) : Bool :=
  let H := x.p^x.a
  decide (¬x.u ∣ H ∧ (H < deviation K i → ¬x.u ∣ x.p*H))

def secondMask (K m j i : ℕ) (x : Cell) : Bool :=
  let H := x.p^x.a
  if i = j then
    decide (¬x.u ∣ m*H ∧ (H ≤ max j (K-j) → ¬x.u ∣ m*(x.p*H)))
  else
    decide (x.p^x.b ∣ m*gap i j ∧ ¬(x.u ∣ m*H ∧ x.u ∣ m*gap i j))

theorem gap_dvd {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (hj : a ∣ m*(r+j)) :
    a ∣ m*gap i j := by
  unfold gap
  rw [Nat.mul_add]
  apply dvd_add
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hi hj
  · simpa only [← Nat.mul_sub,Nat.add_sub_add_left] using Nat.dvd_sub hj hi

theorem gap_back {m a i j r : ℕ} (hi : a ∣ m*(r+i)) (d : a ∣ m*gap i j) :
    a ∣ m*(r+j) := by
  by_cases ord : i ≤ j
  · rw [show gap i j = j-i by unfold gap;omega] at d
    rw [show r+j = (r+i)+(j-i) by omega,Nat.mul_add]
    exact dvd_add hi d
  · rw [show gap i j = i-j by unfold gap;omega] at d
    rw [show r+i = (r+j)+(i-j) by omega,Nat.mul_add] at hi
    exact (Nat.dvd_add_iff_left d).mpr hi

variable {k r m y : ℕ} {J : ℕ → Fin k} {x : Cell} {i j : Fin k}

theorem first_ok (hr : 0 < r) (mx : Maxima r J)
    (pref : Pref r (deviation (k-1)) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (r+i.val)) :
    firstMask (k-1) i.val x = true := by
  subst i
  obtain ⟨le,_,bad⟩ := cell
  exact decide_eq_true (And.intro
    (fun d => bad (dvd_trans d (gets_power hr prime mx le)))
    (fun b d => bad (dvd_trans d (center_more hr prime mx pref le b))))

theorem lower_at (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (m*(r+j.val))) :
    x.p^x.b ∣ m*gap i.val j.val := by
  have dd := cell.2.1
  apply gap_dvd _ dd
  apply (prime.pow_dvd_iff_le_factorization (Nat.mul_pos hm (Nat.add_pos_left hr i.val)).ne').mpr
  have hl := (prime.pow_dvd_iff_le_factorization (Nat.mul_pos hm (Nat.add_pos_left hr j.val)).ne').mp dd
  rw [Nat.factorization_mul hm.ne' (Nat.add_pos_left hr j.val).ne',Finsupp.add_apply] at hl
  rw [Nat.factorization_mul hm.ne' (Nat.add_pos_left hr i.val).ne',Finsupp.add_apply,← owner]
  exact hl.trans (Nat.add_le_add_left (mx x.p j) _)

theorem second_ok (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    (pref : Pref r (against j.val) J) (prime : x.p.Prime)
    (owner : J x.p = i) (cell : x.good k (m*(r+j.val))) :
    secondMask (k-1) m j.val i.val x = true := by
  have all := lower_at hr hm mx prime owner cell
  subst i
  obtain ⟨le,_,bad⟩ := cell
  have hi := Nat.mul_dvd_mul_left m (gets_power hr prime mx le)
  unfold secondMask
  dsimp only
  split
  next eq =>
    have e := Fin.ext eq
    subst j
    exact decide_eq_true (And.intro (fun d => bad (dvd_trans d hi))
      (fun b d => bad (dvd_trans d (Nat.mul_dvd_mul_left m (against_more hr prime mx pref le b)))))
  next => exact decide_eq_true (And.intro all (fun t => bad (gap_back (t.1.trans hi) t.2)))

end SunAdjust
#print axioms SunAdjust.first_ok
#print axioms SunAdjust.second_ok
