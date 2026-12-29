import SunPrefer

/-!
# Moving a block without rounding a second time

We know the divisibility of one entry. Anchor the new block at its
quotient. The error is measured in units of half the original slope.
-/
open SunMiddle
namespace SunAdjust
set_option maxHeartbeats 1400000

def gap (a b : ℕ) := (a-b)+(b-a)

def err (K i m j : ℕ) := 1+gap (m*(2*j)+K) (m*K+2*i)

theorem begin_at {k n S : ℕ} (hk : 3 ≤ k) (hn : k.factorial ≤ n)
    (ps : 0 < S) (lim : S ≤ (k-1).factorial) :
    ∃ r : ℕ, 0 < r ∧ Close (k-1) n r S 1 1 := by
  have h : k*(k-1).factorial = k.factorial := by
    simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using (Nat.factorial_succ (k-1)).symm
  have bound := (Nat.mul_le_mul_left k lim).trans (h.le.trans hn)
  let r := (2*n+S-(k-1)*S)/(2*S)
  have h2 : 0 < 2*S := by omega
  have hx : (k-1)*S + S = k*S := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have he := Nat.mod_add_div (2*n+S-(k-1)*S) (2*S)
  have ht := Nat.mod_lt (2*n+S-(k-1)*S) h2
  change _ + 2*S*r = _ at he
  have p : 0 < r := (Nat.le_div_iff_mul_le h2).mpr (by omega)
  rw [show 2*S*r = 2*r*S by ring] at he
  refine ⟨r,p,?_⟩
  unfold Close
  simp only [one_mul,mul_one,Nat.add_mul]
  constructor <;> omega

theorem change_block {K n S r m i j : ℕ} (hn : (K+1)*(m*S) ≤ n)
    (cp : Close K n r S 1 1) (ps : 0 < S) (hm : 0 < m)
    (dv : m ∣ r+i) (fit : err K i m j < m*K) :
    ∃ r' : ℕ, 0 < r' ∧ r+i = m*(r'+j) ∧ Close K n r' (m*S) m (err K i m j) := by
  let e := err K i m j
  have b1 : m*(2*j)+K+1 ≤ m*K+2*i+e := by unfold e err gap;omega
  have b2 : m*K+2*i+1 ≤ m*(2*j)+K+e := by unfold e err gap;omega
  obtain ⟨lo,hi⟩ := cp
  simp only [one_mul,mul_one] at lo hi
  have big : 2*(K+1)*m ≤ 2*r+K+1 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    calc
      2*(K+1)*m*S = 2*((K+1)*(m*S)) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ hn
      _ ≤ (2*r+K)*S+S := hi
      _ = _ := by ring
  have pos : m*j < r+i := by
    change e < m*K at fit
    rw [show 2*(K+1)*m=2*(m*K)+2*m by ring] at big
    rw [show m*(2*j)=2*(m*j) by ring] at b1
    omega
  obtain ⟨q,eq⟩ := dv
  rw [eq] at pos
  have hq := Nat.lt_of_mul_lt_mul_left pos
  let t := q-j
  have eq' : r+i = m*(t+j) := by rwa [show t+j = q from Nat.sub_add_cancel hq.le]
  refine ⟨t,Nat.sub_pos_of_lt hq,eq',?_⟩
  have a : (2*t+K)*m+1 ≤ 2*r+K+e := by
    rw [show (2*t+K)*m=2*(m*t)+m*K by ring]
    rw [show m*(2*j)=2*(m*j) by ring] at b2
    rw [Nat.mul_add] at eq'
    omega
  have b : 2*r+K+1 ≤ (2*t+K)*m+e := by
    rw [show (2*t+K)*m=2*(m*t)+m*K by ring]
    rw [show m*(2*j)=2*(m*j) by ring] at b1
    rw [Nat.mul_add] at eq'
    omega
  have x := Nat.mul_le_mul_right S a
  have y := Nat.mul_le_mul_right S b
  simp only [Nat.add_mul,one_mul] at x y lo hi
  have lo' : (2*t+K)*m*S ≤ 2*n+e*S := by simp only [Nat.add_mul];omega
  have hi' : 2*n ≤ (2*t+K)*m*S+e*S := by simp only [Nat.add_mul];omega
  constructor
  · change _ ≤ 2*m*n+e*(m*S)
    convert Nat.mul_le_mul_left m lo' using 1 <;> ring
  · change _ ≤ _+e*(m*S)
    convert Nat.mul_le_mul_left m hi' using 1 <;> ring

end SunAdjust
#print axioms SunAdjust.begin_at
#print axioms SunAdjust.change_block
