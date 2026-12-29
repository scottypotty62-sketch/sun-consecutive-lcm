import SunProfileSound

/-!
# Transporting a divisor profile between moduli

If tG divides F, multiply any divisor of G by t to obtain a divisor of F.
An interval of the form [2^j,2^(j+1)] divided by t sits inside one or
two consecutive binary intervals. Thus large moduli can reuse shorter
certificates without ordering their divisors anew.
-/

namespace SunProfile
set_option maxHeartbeats 1200000

def Certified (qs : List Grid) : Prop := ∀ q ∈ qs, Denominators q

theorem cons {q : Grid} {qs : List Grid} (h : Denominators q) (rest : Certified qs) :
    Certified (q::qs) := by
  intro g hg
  rcases List.mem_cons.mp hg with rfl|m
  · exact h
  · exact rest g m

theorem nil : Certified [] := by simp [Certified]

structure Lift where
  idx : ℕ
  scale : ℕ
  low : ℕ
  high : ℕ

def Lift.test (x : Lift) (p q : Grid) (j : ℕ) : Bool :=
  decide (0 < x.scale ∧ x.scale*q.F ∣ p.F ∧ q.bottom ≤ x.low ∧
    x.low ≤ x.high ∧ x.high ≤ x.low+1 ∧ x.high ≤ q.top ∧
    x.scale*2^x.low ≤ 2^j ∧ 2^(j+1) ≤ x.scale*2^(x.high+1) ∧
    ratio p j ≤ ratio q x.low ∧ ratio p j ≤ ratio q x.high)

def verify (p : Grid) (qs : List Grid) : ℕ → List Lift → Bool
  | j, [] => decide (p.top < j)
  | j, x::xs =>
    match qs[x.idx]? with
    | none => false
    | some q => x.test p q j && verify p qs (j+1) xs

private theorem weaken {z : ℚ} {d x y : ℕ} (lo : (d : ℚ) ≤ z)
    (h : (y : ℚ)*z ≤ (y+1 : ℚ)*d) (small : x ≤ y) :
    (x : ℚ)*z ≤ (x+1 : ℚ)*d := by
  have q : (x : ℚ) ≤ y := by exact_mod_cast small
  have e := mul_le_mul_of_nonneg_right q (sub_nonneg.mpr lo)
  linarith only [e,h]

private theorem lift_round {x : Lift} {p q : Grid} {j : ℕ} {z : ℚ}
    (net : Denominators q) (ok : x.test p q j = true)
    (zl : 2^j ≤ z) (zh : z ≤ 2^(j+1)) :
    ∃ d : ℕ, 0 < d ∧ d ∣ p.F ∧ (d : ℚ) ≤ z ∧
      (ratio p j : ℚ)*z ≤ ((ratio p j : ℚ)+1)*d := by
  unfold Lift.test at ok
  obtain ⟨pos,dv,lo,ord,near,hi,low,high,r,s⟩ := of_decide_eq_true ok
  have hp : (0 : ℚ) < x.scale := by exact_mod_cast pos
  have l : (2 : ℚ)^x.low ≤ z/x.scale := by
    rw [le_div_iff₀ hp,mul_comm]
    exact le_trans (by exact_mod_cast low) zl
  have h : z/x.scale ≤ (2 : ℚ)^(x.high+1) := by
    rw [div_le_iff₀ hp,mul_comm]
    exact zh.trans (by exact_mod_cast high)
  obtain ⟨i,il,iu,a,b,y⟩ : ∃ i, q.bottom ≤ i ∧ i ≤ q.top ∧ 2^i ≤ z/x.scale ∧
      z/x.scale ≤ 2^(i+1) ∧ ratio p j ≤ ratio q i := by
    by_cases e : x.low=x.high
    · exact ⟨x.low,lo,ord.trans hi,l,by rw [e];exact h,r⟩
    have step : x.high=x.low+1 := by omega
    rcases le_total (z/x.scale) (2^x.high) with m | m
    · exact ⟨x.low,lo,ord.trans hi,l,by rw [← step];exact m,r⟩
    · exact ⟨x.high,lo.trans ord,hi,m,h,s⟩
  obtain ⟨d,dp,div,under,rel⟩ := net i il iu _ a b
  have relative := weaken under rel y
  rw [← mul_div_assoc,div_le_iff₀ hp] at relative
  rw [le_div_iff₀ hp,mul_comm] at under
  refine ⟨x.scale*d,Nat.mul_pos pos dp,(Nat.mul_dvd_mul_left x.scale div).trans dv,?_,?_⟩
  · rw [Nat.cast_mul]
    exact under
  · rw [Nat.cast_mul,mul_comm (x.scale : ℚ),← mul_assoc]
    exact relative

private theorem from_range {p : Grid} {qs : List Grid} {i j : ℕ} {xs : List Lift}
    (cert : Certified qs) (verified : verify p qs i xs = true)
    (lo : i ≤ j) (hi : j ≤ p.top) :
    ∃ q x, Denominators q ∧ Lift.test x p q j = true := by
  induction xs generalizing i with
  | nil =>
    rw [verify] at verified
    have := of_decide_eq_true verified
    omega
  | cons x xs ih =>
    rw [verify] at verified
    split at verified
    · contradiction
    next q h =>
      obtain ⟨ok,tail⟩ := Bool.and_eq_true_iff.mp verified
      by_cases e : i=j
      · subst i
        exact ⟨q,x,cert q (List.mem_of_getElem? h),ok⟩
      · exact ih tail (by omega)

theorem rebase {p : Grid} {qs : List Grid} {xs : List Lift}
    (cert : Certified qs) (verified : verify p qs p.bottom xs = true) :
    Denominators p := by
  intro j lo hi z zl zh
  obtain ⟨q,x,net,check⟩ := from_range cert verified lo hi
  exact lift_round net check zl zh

#print axioms rebase
end SunProfile
