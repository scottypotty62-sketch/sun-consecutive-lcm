import MidDigital
import DyadicNets

/-!
# Six higher-precision divisor nets for the intermediate lengths

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The witness lists are in reverse construction order. All hypotheses
for the ratio test, including an exact factorial divisibility, are
checked on the integers. No approximate logarithms are used.
-/

namespace SunMid
open SunDyadic SunTail

set_option maxHeartbeats 900000
set_option maxRecDepth 4500

def rungs (a e w : ℕ) (ds : List ℕ) : Bool :=
  let X := 2^e
  let U := upper ds
  let V := lower ds
  valid X ds && decide (0 < V ∧ V ≤ U ∧ U ≤ 2^w ∧ X*(V*2) ≤ (X+1)*U ∧
      ((a-1)/2).factorial % (U*V*2^12) = 0)

theorem high_net {a k : ℕ} {b : Band} {ds : List ℕ}
    (hk : 301 ≤ k) (ak : a ≤ k) (up : k < 4096)
    (checked : rungs a b.e b.w ds = true) : High k (SunExact.G k) b := by
  simp only [rungs,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨good,pos,ord,small,close,div⟩ := checked
  let U := upper ds
  let V := lower ds
  let X := 2^b.e
  refine ⟨U,V,small,ord.trans small,?_⟩
  intro D gd dv
  have full : U*V*2^12 ∣ D := by
    refine (Nat.dvd_of_mod_eq_zero div).trans ?_
    exact (Nat.factorial_dvd_factorial (by omega : (a-1)/2 ≤ (k-1)/2)).trans
      ((common_le_G (by omega : 50 ≤ k)).trans gd)
  obtain ⟨m,hm⟩ := full
  have md : m ∣ D := (Nat.dvd_mul_left ..).trans (dvd_of_eq hm.symm)
  have mp : 0 < m := Nat.pos_of_dvd_of_pos md (Nat.pos_of_dvd_of_pos dv (Nat.factorial_pos _))
  have smooth (p : ℕ) (prime : p.Prime) (d : p ∣ m) : p ≤ 2^12 := by
    have pp := prime.dvd_factorial.mp (d.trans (md.trans dv))
    omega
  rw [hm]
  refine ⟨_,SunNets.ratio (Nat.pow_pos (by decide)) (chain good) close mp smooth,?_⟩
  intro A au
  have low : A*V ≤ U*2^12*m*V := by
    calc
      _ ≤ A*U := Nat.mul_le_mul_left _ ord
      _ ≤ U*V*2^12*m := au
      _ = _ := by ring
  have size : A ≤ U*2^12*m := Nat.le_of_mul_le_mul_right low pos
  calc
    _ ≤ (X+1)*(U*2^12*m) := Nat.mul_le_mul (Nat.le_succ _) size
    _ = (X+1)*U*2^12*m := by ring

def steps26 : List ℕ := [
  2, 2, 3, 3, 4, 5, 7, 10, 15, 21, 25, 33, 39, 55, 76, 104, 147, 209, 290, 405, 549, 783,
  1065, 1495, 2107, 2944, 4182, 5841, 8215]
theorem check26 : rungs 297 26 378 steps26 = true := by decide +kernel

def steps28 : List ℕ := [
  2, 2, 3, 3, 8, 7, 6, 6, 8, 15, 15, 17, 25, 33, 39, 55, 75, 110, 144, 204, 285, 406, 550,
  775, 1071, 1504, 2107, 2988, 4186, 5841, 8281, 11660, 16400]
theorem check28 : rungs 351 28 447 steps28 = true := by decide +kernel

def steps32 : List ℕ := [
  2, 2, 3, 3, 4, 5, 9, 9, 9, 16, 16, 18, 31, 31, 45, 66, 75, 105, 147, 208, 286, 395, 574,
  784, 1071, 1495, 2115, 3009, 4180, 5916, 8343, 11858, 16576, 23374, 33124, 46575, 66177]
theorem check32 : rungs 417 32 571 steps32 = true := by decide +kernel

def steps38 : List ℕ := [
  2, 2, 3, 3, 4, 5, 9, 8, 11, 15, 21, 27, 40, 51, 77, 96, 143, 190, 242, 351, 475, 686, 931,
  1254, 1682, 2415, 3160, 4453, 6279, 8555, 12126, 17051, 23851, 33449, 46990, 66340, 94128,
  133056, 185976, 262600, 371910, 524476]
theorem check38 : rungs 549 38 785 steps38 = true := by decide +kernel

def steps42 : List ℕ := [
  2, 2, 3, 3, 4, 5, 7, 9, 12, 17, 25, 33, 44, 64, 84, 120, 155, 220, 308, 441, 624, 871, 1140,
  1652, 2241, 3129, 4379, 6137, 8701, 12375, 16896, 23374, 32967, 46656, 65940, 93120, 131705,
  185976, 262912, 371910, 525825, 743774, 1050543, 1486327, 2098174]
theorem check42 : rungs 659 42 933 steps42 = true := by decide +kernel

def steps46 : List ℕ := [
  2, 2, 3, 3, 4, 5, 7, 10, 14, 21, 25, 33, 49, 64, 91, 119, 169, 243, 325, 441, 595, 748,
  1131, 1404, 2001, 2717, 4096, 5565, 6724, 9594, 12750, 18165, 26244, 35259, 48545, 67424,
  94829, 134385, 189551, 265328, 375440, 530706, 748287, 1061749, 1490929, 2101875, 2972375,
  4195541, 5933186, 8390625]
theorem check46 : rungs 739 46 1138 steps46 = true := by decide +kernel

#print axioms SunMid.check46
#print axioms SunMid.high_net
end SunMid
