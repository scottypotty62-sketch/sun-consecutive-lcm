import SunCell

/-!
# Rational changes of slope

For the old slope d S, an entry y divisible by m can be replaced by
d y / m at slope m S. The new scale for the error estimate is m.
The extra factor d can also force prime powers at the new anchor.
-/

namespace SunAdjust
open SunMiddle
set_option maxHeartbeats 1900000

def shiftCost (K i m d j : ℕ) :=
  d + gap (m*(2*j)+d*K) (m*K+d*(2*i))

theorem rationalBlock {K n S r m d i j : ℕ} (hn : (K+1)*(m*S) ≤ n)
    (cp : Close K n r (d*S) 1 1) (ps : 0 < S) (hm : 0 < m)
    (dv : m ∣ d*(r+i)) (fit : shiftCost K i m d j < m*K) :
    ∃ t : ℕ, 0 < t ∧ d*(r+i) = m*(t+j) ∧ Close K n t (m*S) m (shiftCost K i m d j) := by
  let e := shiftCost K i m d j
  have b1 : m*(2*j)+d*K+d ≤ m*K+d*(2*i)+e := by unfold e shiftCost gap;omega
  have b2 : m*K+d*(2*i)+d ≤ m*(2*j)+d*K+e := by unfold e shiftCost gap;omega
  obtain ⟨lo,hi⟩ := cp
  simp only [one_mul,mul_one] at lo hi
  have big : 2*(K+1)*m ≤ d*(2*r+K)+d := by
    apply Nat.le_of_mul_le_mul_right _ ps
    calc
      2*(K+1)*m*S = 2*((K+1)*(m*S)) := by ring
      _ ≤ 2*n := Nat.mul_le_mul_left _ hn
      _ ≤ (2*r+K)*(d*S)+d*S := hi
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
  have a : (2*t+K)*m+d ≤ (2*r+K)*d+e := by rw [Nat.mul_comm _ d,id1,id4];omega
  have b : (2*r+K)*d+d ≤ (2*t+K)*m+e := by rw [Nat.mul_comm _ d,id1,id4];omega
  have x := Nat.mul_le_mul_right S a
  have y := Nat.mul_le_mul_right S b
  rw [Nat.add_mul _ _ S,Nat.add_mul _ _ S,mul_assoc (2*r+K)] at x
  rw [Nat.add_mul _ _ S,Nat.add_mul _ _ S,mul_assoc (2*r+K)] at y
  have lo' : (2*t+K)*m*S ≤ 2*n+e*S := by omega
  have hi' : 2*n ≤ (2*t+K)*m*S+e*S := by omega
  constructor
  · change _ ≤ 2*m*n+e*(m*S)
    convert Nat.mul_le_mul_left m lo' using 1 <;> ring
  · change _ ≤ _+e*(m*S)
    convert Nat.mul_le_mul_left m hi' using 1 <;> ring

def Cell.boost (d : ℕ) (x : Cell) : Cell :=
  let a := d.factorization x.p
  let v := x.p^a
  { x with b := x.b+a, u := if x.u.Coprime (d/v) then v*x.u else d*x.u }

theorem boost_live {k y d : ℕ} {xs : List Cell}
    (hd : 0 < d) (live : State k y xs) :
    State k (d*y) (xs.map (Cell.boost d)) := by
  constructor
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    obtain ⟨h,div,neg⟩ := live.1 x hx
    let v := x.p^d.factorization x.p
    have vv : v ∣ d := Nat.ordProj_dvd d x.p
    have pv : 0 < v := Nat.pos_of_dvd_of_pos vv hd
    unfold Cell.good Cell.boost
    dsimp only
    refine ⟨h,?_,?_⟩
    · rw [pow_add,mul_comm]
      exact Nat.mul_dvd_mul vv div
    · split
      next co =>
        intro he
        have eq : d*y = v*(d/v*y) := by rw [← mul_assoc,Nat.mul_div_cancel' vv]
        rw [eq] at he
        exact neg (co.dvd_of_dvd_mul_left (Nat.dvd_of_mul_dvd_mul_left pv he))
      next =>
        intro he
        exact neg (Nat.dvd_of_mul_dvd_mul_left hd he)
  · intro p hp
    obtain ⟨x,hx,e⟩ := live.2 p hp
    exact ⟨_,List.mem_map_of_mem hx,e⟩

end SunAdjust
#print axioms SunAdjust.rationalBlock
#print axioms SunAdjust.boost_live
