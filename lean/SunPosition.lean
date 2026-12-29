import SunCircle
import SunBase

/-!
# Choosing a start and locating the most expensive position

For any sufficiently divisible s no larger than (k−1)!, the integer q from
the circle argument gives an integral slope S. The nearest-integer step
puts a multiple of the first power of two above k in the central band.
-/
namespace SunStart

theorem scale {B s : ℕ} (n : ℕ) (hb : 32 ∣ B) (pb : 0 < B)
    (ps : 0 < s) (div : (31 : ℕ).factorial ∣ s) :
    ∃ q b : ℕ, 1 ≤ q ∧ q ≤ 31 ∧ 0 < s/q ∧ s/q ≤ s ∧
      n ≤ b*B*(s/q)+(B/32)*(s/q) ∧ b*B*(s/q) ≤ n+(B/32)*(s/q) := by
  have fac := Nat.mul_div_cancel' hb
  have pos : 0 < B/32 := by omega
  obtain ⟨q,hl,hu,b,left,right⟩ := circle n ((B/32)*s) (Nat.mul_pos pos ps)
  have qd : q ∣ s := (Nat.dvd_factorial hl hu).trans div
  have qs := Nat.mul_div_cancel' qd
  have h : 0 < s/q := by
    by_contra! e
    rw [Nat.eq_zero_of_le_zero e,mul_zero] at qs
    omega
  rw [← Nat.mul_assoc 32, fac] at left right
  refine ⟨q,b,hl,hu,h,Nat.div_le_self _ _,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q*n ≤ b*(B*s)+(B/32)*s := left
      _ = b*(B*(q*(s/q)))+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring
  · apply Nat.le_of_mul_le_mul_left _ hl
    calc
      q * (b*B*(s/q)) = b*(B*(q*(s/q))) := by ring
      _ = b*(B*s) := by rw [qs]
      _ ≤ q*n+(B/32)*s := right
      _ = q*n+(B/32)*(q*(s/q)) := by rw [qs]
      _ = _ := by ring

theorem round_start {n k S : ℕ} (hs : 0 < S) (hk : 3 ≤ k) (target : k*S ≤ n) :
    ∃ r : ℕ, 0 < r ∧ (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S := by
  let x := 2*n+S-k*S
  let r := x/(2*S)
  have e := Nat.mod_add_div x (2*S)
  have v := Nat.mod_lt x (show 0 < 2*S by omega)
  have u : 3*S ≤ k*S := Nat.mul_le_mul_right _ hk
  have b : 0 < r := (Nat.le_div_iff_mul_le (show 0 < 2*S by omega)).mpr
    (by dsimp [x]; omega)
  have h : x = 2*n+S-k*S := rfl
  change x % (2*S) + 2*S*r = x at e
  rw [show 2*S*r=2*r*S by ring] at e
  refine ⟨r,b,?_,?_⟩
  · rw [Nat.sub_mul,Nat.add_mul,Nat.one_mul]
    omega
  · rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    omega

def Central {k : ℕ} (r B : ℕ) (h : ℕ) (j : Fin k) : Prop :=
  h ≤ j.val ∧ h ≤ k-1-j.val ∧ B ∣ r+j.val

theorem central {n k S B r b : ℕ} (hs : 0 < S) (hk : 50 ≤ k) (hb : B ≤ 2*k)
    (lo : (2*r+k-1)*S ≤ 2*n) (hi : 2*n ≤ (2*r+k+1)*S)
    (left : n ≤ b*B*S+(B/32)*S) (right : b*B*S ≤ n+(B/32)*S) :
    ∃ j : Fin k, Central r B (k/2-1-B/32) j := by
  have a : 2*r+k-1 ≤ 2*(b*B)+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  have c : 2*(b*B) ≤ 2*r+k+1+2*(B/32) := by
    apply Nat.le_of_mul_le_mul_right _ hs
    rw [Nat.add_mul, Nat.mul_assoc 2, Nat.mul_assoc 2]
    omega
  refine ⟨⟨b*B-r,by omega⟩,?_,?_,?_⟩
  · dsimp; omega
  · dsimp; omega
  · dsimp
    rw [Nat.add_sub_of_le (show r ≤ b*B by omega)]
    exact dvd_mul_left _ _

theorem position {k n s ell : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n)
    (low : 2^ell ≤ k) (high : k < 2^(ell+1)) (ps : 0 < s)
    (div : (31 : ℕ).factorial ∣ s) (lim : s ≤ (k-1).factorial) :
    ∃ r q : ℕ, 0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      ∃ j : Fin k, Central r (2^(ell+1)) (k/2-1-2^(ell+1)/32) j := by
  have he : 5 ≤ ell+1 := by
    by_contra! f
    have h : 2^(ell+1) ≤ (2:ℕ)^5 := Nat.pow_le_pow_right (by decide) f.le
    omega
  have hb : 32 ∣ (2:ℕ)^(ell+1) := pow_dvd_pow 2 he
  obtain ⟨q,b,ql,qu,h,p,left,right⟩ := scale n hb (pow_pos (by decide) _) ps div
  have hl : k*(s/q) ≤ n := by
    apply (Nat.mul_le_mul_left k (p.trans lim)).trans
    rwa [Nat.mul_factorial_pred (by omega)]
  obtain ⟨r,pr,back,ahead⟩ := round_start h (by omega) hl
  have hu : 2^(ell+1) ≤ 2*k := by rw [pow_succ]; omega
  exact ⟨r,q,pr,ql,qu,⟨back,ahead⟩,central h hk hu back ahead left right⟩

theorem top_two {k ell r h : ℕ} {j : Fin k}
    (hr : 0 < r) (hu : k < 2^(ell+1)) (c : Central r (2^(ell+1)) h j)
    (i : Fin k) (le : (r+j.val).factorization 2 ≤ (r+i.val).factorization 2) : i = j := by
  have d : 2^(ell+1) ∣ r+i.val :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr
    (((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp c.2.2).trans le)
  ext
  by_contra ne
  rcases lt_or_gt_of_ne ne with e|e
  · have := Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) (Nat.dvd_sub c.2.2 d)
    omega
  · have := Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) (Nat.dvd_sub d c.2.2)
    omega

end SunStart
#print axioms SunStart.position
#print axioms SunStart.top_two
