import SunSmaller

/-!
# Circle selection for lengths 33 through 49

Generalizing the spacing argument in SunCircle to an arbitrary number
w+1 of points allows us to retain the exact integer center guard.
The power of two used at all these lengths is 32.
-/

namespace SunMiddle
open Finset SunStart
set_option maxHeartbeats 1200000

/-- The nearest multiple of (w+1)L for some positive q ≤ w. -/
theorem circle {w L : ℕ} (n : ℕ) (hw : 1 ≤ w) (hl : 0 < L) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ w ∧
      q*n ≤ b*((w+1)*L)+L ∧ b*((w+1)*L) ≤ q*n+L := by
  let D := (w+1)*L
  let v := fun i : ℕ => i*n % D
  let a := fun i : ℕ => i*n / D
  have decomp (i) : v i+a i*D=i*n := by
    rw [Nat.mul_comm (a i) D]
    exact Nat.mod_add_div _ _
  have inside (i j : ℕ) (e : v i / L = v j / L) : v i ≤ v j + L := by
    have a₁ := Nat.mod_add_div (v i) L
    have a₂ := Nat.mod_add_div (v j) L
    have a₃ := Nat.mod_lt (v i) hl
    rw [e] at a₁
    omega
  by_contra no
  have away (i b : ℕ) (h : 1 ≤ i) (u : i ≤ w) (l : i*n ≤ b*D+L) : i*n+L < b*D :=
    lt_of_not_ge fun e => no ⟨i,b,h,u,l,e⟩
  let bin := fun i : ℕ => v i / L
  have map : Set.MapsTo bin (↑(Icc (1 : ℕ) w)) (↑(Icc (1 : ℕ) (w-1))) := by
    intro i h
    obtain ⟨ih,iu⟩ := Finset.mem_Icc.mp h
    have d := decomp i
    have l : L < v i := by
      by_contra! e
      have j := away i (a i) ih iu (by omega)
      omega
    have u : v i < w*L := by
      have sub : v i < D := Nat.mod_lt _ (Nat.mul_pos (by omega) hl)
      have e : D = w*L+L := by unfold D; ring
      have j := away i (a i+1) ih iu (by rw [Nat.add_mul,Nat.one_mul];omega)
      rw [Nat.add_mul,Nat.one_mul] at j
      omega
    apply Finset.mem_Icc.mpr
    constructor
    · exact (Nat.le_div_iff_mul_le hl).mpr (by omega)
    · have j := (Nat.div_lt_iff_lt_mul hl).mpr u
      unfold bin
      omega
  have clash (i j : ℕ) (hij : j < i) (hu : i ≤ w) (e : bin i = bin j) : False := by
    have left := inside i j e
    have right := inside j i e.symm
    have e₁ := decomp i
    have e₂ := decomp j
    have le : a j ≤ a i := Nat.div_le_div_right (Nat.mul_le_mul_right n hij.le)
    have t := away (i-j) (a i-a j) (by omega) (by omega)
    rw [Nat.sub_mul,Nat.sub_mul] at t
    omega
  have card : (Icc (1 : ℕ) (w-1)).card < (Icc (1 : ℕ) w).card := by
    rw [Nat.card_Icc,Nat.card_Icc]
    omega
  obtain ⟨i,hi,j,hj,ne,e⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to card map
  rcases lt_or_gt_of_ne ne with h|h
  · exact clash j i h (Finset.mem_Icc.mp hj).2 e.symm
  · exact clash i j h (Finset.mem_Icc.mp hi).2 e

/-- Multiplying n by w+1 first avoids assuming w+1 divides 32S. -/
theorem scale {w s : ℕ} (n : ℕ) (hw : 1 ≤ w) (ps : 0 < s)
    (div : (Finset.Icc 1 w).lcm id ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ w ∧ 0 < s/q ∧ s/q ≤ s ∧
      (w+1)*n ≤ (w+1)*(b*32)*(s/q)+32*(s/q) ∧
      (w+1)*(b*32)*(s/q) ≤ (w+1)*n+32*(s/q) := by
  obtain ⟨q,b,ql,qu,left,right⟩ := circle ((w+1)*n) hw (show 0 < 32*s by omega)
  have qd : q ∣ s := (Finset.dvd_lcm (f:=id) (mem_Icc.mpr ⟨ql,qu⟩)).trans div
  have qs := Nat.mul_div_cancel' qd
  have pos : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  refine ⟨q,b,ql,qu,pos,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ ql
    calc
      _ ≤ b*((w+1)*(32*s))+32*s := left
      _ = b*((w+1)*(32*(q*(s/q))))+32*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ ql
    calc
      _ = b*((w+1)*(32*(q*(s/q)))) := by ring
      _ = b*((w+1)*(32*s)) := by rw [qs]
      _ ≤ q*((w+1)*n)+32*s := right
      _ = q*((w+1)*n)+32*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

/-- Index bounds of the unique multiple of 32. -/
private theorem centralIndex {K B S n r W h : ℕ}
    (ps : 0 < S) (pr : 0 < r) (window : W*(2*h)+64 < W*(K+1))
    (lo : (2*r+K-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+K+1)*S)
    (left : W*n ≤ W*B*S+32*S) (right : W*B*S ≤ W*n+32*S) :
    r+h ≤ B ∧ B+h ≤ r+K := by
  have e : (2*r+K-1)+1=2*r+K := by omega
  have below : W*(2*r+K) ≤ W*(2*B)+W+64 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    have eq := congrArg (fun x => W*x*S) e
    have lower := Nat.mul_le_mul_left W lo
    linarith only [eq,lower,left]
  have above : W*(2*B) ≤ W*(2*r+K)+W+64 := by
    apply Nat.le_of_mul_le_mul_right _ ps
    have upper := Nat.mul_le_mul_left W hi
    linarith only [upper,right]
  constructor
  · by_contra! bad
    have v := Nat.mul_le_mul_left W (show B+1 ≤ r+h by omega)
    linarith only [v,below,window]
  · by_contra! bad
    have v := Nat.mul_le_mul_left W (show r+K+1 ≤ B+h by omega)
    linarith only [v,above,window]

/-- An explicit central cut h yields a unique maximizing site for 2.
The position is found for every target n at or above the factorial. -/
theorem position {k w s h n : ℕ} (hk : 33 ≤ k) (hn : k.factorial ≤ n)
    (hw : 1 ≤ w) (ps : 0 < s) (div : (Finset.Icc 1 w).lcm id ∣ s)
    (lim : s ≤ (k-1).factorial)
    (window : (w+1)*(2*h)+64 < (w+1)*k) (unique : k-1-h < 32) :
    ∃ q r : ℕ, ∃ J : ℕ → Fin k, 1 ≤ q ∧ q ≤ w ∧ 0 < r ∧ Maxima r J ∧
      h ≤ (J 2).val ∧ h ≤ k-1-(J 2).val ∧
      (2*r+(k-1)-1)*(s/q) ≤ 2*n ∧ 2*n ≤ (2*r+(k-1)+1)*(s/q) := by
  obtain ⟨q,b,ql,qu,hs,cap,left,right⟩ := scale n hw ps div
  have target : (k-1)*(s/q) ≤ n := by
    apply (Nat.mul_le_mul (Nat.sub_le k 1) (cap.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,hr,lo,hi⟩ := round_start hs (by omega) target
  have win : (w+1)*(2*h)+64 < (w+1)*(k-1+1) := by
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  obtain ⟨hl,hu⟩ := centralIndex hs hr win lo hi left right
  let i : Fin k := ⟨b*32-r,by omega⟩
  have divi : 2^5 ∣ r+i.val := by
    change 32 ∣ r+(b*32-r)
    rw [Nat.add_sub_of_le (by omega : r ≤ b*32)]
    exact dvd_mul_left _ _
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have divj : 2^5 ∣ r+(J 2).val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
      (((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp divi).trans (mx 2 i))
  have a : h ≤ i.val := by unfold i; dsimp; omega
  have c : i.val+h ≤ k-1 := by unfold i; dsimp; omega
  have e : (J 2).val = i.val := by
    by_contra ne
    have range := (J 2).isLt
    rcases lt_or_gt_of_ne ne with f|f
    · have step := Nat.le_of_dvd (show 0 < r+i.val-(r+(J 2).val) by omega)
        (Nat.dvd_sub divi divj)
      omega
    · have step := Nat.le_of_dvd (show 0 < r+(J 2).val-(r+i.val) by omega)
        (Nat.dvd_sub divj divi)
      omega
  exact ⟨q,r,J,ql,qu,hr,mx,by omega,by omega,lo,hi⟩

#print axioms SunMiddle.circle
#print axioms SunMiddle.position
end SunMiddle
