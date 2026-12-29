import SunProfileSound

/-!
# Applying a profile to an affine allowance

Only one inequality is needed on each intersected dyadic interval,
at its largest possible target. Any larger modulus divisible by the
profile modulus is also allowed.
-/

namespace SunProfile
open SunAffine
set_option maxHeartbeats 1300000

def checks (p : Grid) (a b h : ℚ) (j : ℕ) : ℕ → Bool
  | 0 =>
    let v := min (2^(j+1)) h
    decide (v ≤ ((ratio p j : ℚ)+1)*(a*v+b))
  | n+1 =>
    let u := j+n+1
    let v := min (2^(u+1)) h
    decide (v ≤ ((ratio p u : ℚ)+1)*(a*v+b)) && checks p a b h j n

def test (p : Grid) (a b l h : ℚ) (i j : ℕ) : Bool :=
  decide (p.bottom ≤ i ∧ i ≤ j ∧ j ≤ p.top ∧ 2^i ≤ l ∧ h ≤ 2^(j+1)) &&
  checks p a b h i (j-i)

def Good (p : Grid) (a b l h : ℚ) : Prop :=
  ∃ i j, test p a b l h i j = true

private theorem exists_index {p : Grid} {a b h z : ℚ} {i n : ℕ}
    (lo : 2^i ≤ z) (hi : z ≤ 2^(i+n+1)) (target : z ≤ h)
    (ok : checks p a b h i n = true) :
    ∃ j : ℕ, i ≤ j ∧ j ≤ i+n ∧ 2^j ≤ z ∧ z ≤ 2^(j+1) ∧
      ∃ v : ℚ, z ≤ v ∧ v ≤ ((ratio p j : ℚ)+1)*(a*v+b) := by
  induction n with
  | zero =>
    rw [checks] at ok
    exact ⟨i,le_rfl,le_rfl,lo,hi,_,le_min hi target,of_decide_eq_true ok⟩
  | succ n ih =>
    rw [checks] at ok
    obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp ok
    rcases le_total z (2^(i+n+1)) with low | high
    · obtain ⟨j,jl,ju,h1,h2,v⟩ := ih low rest
      exact ⟨j,jl,by omega,h1,h2,v⟩
    · exact ⟨i+n+1,by omega,le_rfl,high,hi,_,le_min hi target,of_decide_eq_true first⟩

private theorem last {a b v z : ℚ} {X : ℕ} (hb : 0 ≤ b)
    (hz : 0 ≤ z) (h : z ≤ v) (endpt : v ≤ (X+1 : ℚ)*(a*v+b)) :
    z ≤ (X+1 : ℚ)*(a*z+b) := by
  by_cases slope : 0 ≤ 1-(X+1 : ℚ)*a
  · have e := mul_le_mul_of_nonneg_left h slope
    linarith only [endpt,e]
  · have e := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge slope) hz
    have pos := mul_nonneg (add_nonneg (Nat.cast_nonneg (α := ℚ) X) zero_le_one) hb
    linarith only [e,pos]

theorem round {p : Grid} {a b l h z : ℚ} (proved : Denominators p)
    (ok : Good p a b l h) (hb : 0 ≤ b) (lo : l ≤ z) (hi : z ≤ h) :
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧ z-d ≤ a*z+b := by
  obtain ⟨i,j,c⟩ := ok
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at c
  obtain ⟨⟨il,ij,ju,low,high⟩,cs⟩ := c
  have eq : i+(j-i)=j := by omega
  obtain ⟨r,rl,ru,zl,zu,v,vz,ve⟩ :=
    exists_index (low.trans lo) (by rw [eq]; exact hi.trans high) hi cs
  obtain ⟨d,dp,dv,dz,qd⟩ := proved r (il.trans rl) (ru.trans (le_of_eq eq |>.trans ju)) z zl zu
  have pos : 0 < (ratio p r + 1 : ℚ) := by positivity
  have dx : (ratio p r + 1 : ℚ)*(z-d) ≤ z := by linarith only [qd]
  exact ⟨d,dp,dv,dz,le_of_mul_le_mul_left
    (dx.trans (last hb ((Nat.cast_nonneg d).trans dz) vz ve)) pos⟩

theorem net {p : Grid} {m : Step} {s : Site} (proved : Denominators p)
    (ok : Good p m.a m.b s.lo s.hi) (hb : 0 ≤ m.b) (dv : p.F ∣ s.F) :
    Net m s := by
  intro z hz
  obtain ⟨d,pd,div,lo,hi⟩ := round proved ok hb hz.1 hz.2
  exact ⟨d,pd,div.trans dv,lo,hi⟩

#print axioms SunProfile.round
#print axioms SunProfile.net
end SunProfile
