import SunRational
import Sun18Criterion

namespace SunAdjust18
open SunMiddle SunAdjust
set_option maxHeartbeats 2000000

theorem adjacent (r : ℕ) : Sun18Criterion.Safe r ∨ Sun18Criterion.Safe (r+1) := by
  unfold Sun18Criterion.Safe
  omega

theorem beginSafe {n S : ℕ} (hn : 18*S ≤ n) (ps : 0 < S) :
    ∃ r : ℕ, 0 < r ∧ Sun18Criterion.Safe r ∧ Close 17 n r S 1 2 := by
  let r := (2*n-17*S)/(2*S)
  have pos : 0 < 2*S := by omega
  have pr : 0 < r := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have e := Nat.mod_add_div (2*n-17*S) (2*S)
  have lt := Nat.mod_lt (2*n-17*S) pos
  change _ + 2*S*r = _ at e
  rw [show 2*S*r=2*r*S by ring] at e
  rcases adjacent r with a|a
  · refine ⟨r,pr,a,?_⟩
    unfold Close
    simp only [one_mul,Nat.add_mul]
    constructor <;> omega
  · refine ⟨r+1,by omega,a,?_⟩
    unfold Close
    simp only [one_mul, Nat.mul_add, Nat.mul_one,Nat.add_mul]
    constructor <;> omega

def shiftCost (K i m d j : ℕ) :=
  2*d + gap (m*(2*j)+d*K) (m*K+d*(2*i))

theorem rationalBlock {K n S r m d i j : ℕ} (hn : (K+1)*(m*S) ≤ n)
    (cp : Close K n r (d*S) 1 2) (ps : 0 < S) (hm : 0 < m)
    (dv : m ∣ d*(r+i)) (fit : shiftCost K i m d j < m*K) :
    ∃ t : ℕ, 0 < t ∧ d*(r+i) = m*(t+j) ∧ Close K n t (m*S) m (shiftCost K i m d j) := by
  let e := shiftCost K i m d j
  have b1 : m*(2*j)+d*K+2*d ≤ m*K+d*(2*i)+e := by unfold e shiftCost gap;omega
  have b2 : m*K+d*(2*i)+2*d ≤ m*(2*j)+d*K+e := by unfold e shiftCost gap;omega
  obtain ⟨lo,hi⟩ := cp
  simp only [one_mul,mul_one] at lo hi
  have big : 2*(K+1)*m ≤ d*(2*r+K)+2*d := by
    apply Nat.le_of_mul_le_mul_right _ ps
    calc
      2*(K+1)*m*S = 2*((K+1)*(m*S)) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ hn
      _ ≤ (2*r+K)*(d*S)+2*(d*S) := hi
      _ = _ := by ring
  have id1 : d*(2*r+K) = 2*(d*r)+d*K := by ring
  have id2 : d*(2*i) = 2*(d*i) := by ring
  have id3 : m*(2*j) = 2*(m*j) := by ring
  rw [id2,id3] at b1 b2
  have pos : m*j < d*(r+i) := by
    change e < m*K at fit
    rw [show 2*(K+1)*m=2*(m*K)+2*m by ring,id1] at big
    rw [Nat.mul_add];omega
  obtain ⟨q,eq⟩ := dv
  rw [eq] at pos
  have hq := Nat.lt_of_mul_lt_mul_left pos
  let t := q-j
  have eq' : d*(r+i) = m*(t+j) := by rwa [show t+j = q from Nat.sub_add_cancel hq.le]
  refine ⟨t,Nat.sub_pos_of_lt hq,eq',?_⟩
  rw [Nat.mul_add,Nat.mul_add m] at eq'
  have id4 : (2*t+K)*m = 2*(m*t)+m*K := by ring
  have a : (2*t+K)*m+2*d ≤ (2*r+K)*d+e := by rw [Nat.mul_comm (2*r+K) d,id1,id4];omega
  have b : (2*r+K)*d+2*d ≤ (2*t+K)*m+e := by rw [Nat.mul_comm (2*r+K) d,id1,id4];omega
  have x := Nat.mul_le_mul_right S a
  have y := Nat.mul_le_mul_right S b
  rw [Nat.add_mul _ _ S,Nat.add_mul _ _ S,mul_assoc (2*r+K)] at x
  rw [Nat.add_mul _ _ S,Nat.add_mul _ _ S,mul_assoc (2*r+K)] at y
  rw [mul_assoc 2 d S] at x y
  have lo' : (2*t+K)*m*S ≤ 2*n+e*S := by omega
  have hi' : 2*n ≤ (2*t+K)*m*S+e*S := by omega
  constructor
  · change _ ≤ 2*m*n+e*(m*S)
    convert Nat.mul_le_mul_left m lo' using 1 <;> ring
  · change _ ≤ _+e*(m*S)
    convert Nat.mul_le_mul_left m hi' using 1 <;> ring

end SunAdjust18
#print axioms SunAdjust18.beginSafe
#print axioms SunAdjust18.rationalBlock
