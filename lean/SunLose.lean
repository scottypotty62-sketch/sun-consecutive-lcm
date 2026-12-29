import LongSites
import SunRankStart

/-!
# Prime-by-prime losses at a free site

The extra factor k of k! saves all levels of each prime through v_p(k).
A site below a maximizing site is also bounded by their distance.
-/
open Finset SunLong
namespace SunRank
variable {k r p i j : ℕ}

theorem loss_ne (r : ℕ) (hi : i < k) : loss k r i ≠ 0 := by
  intro eq
  have e : loss k r i * available k r i = (k-1).factorial := Nat.div_mul_cancel (avail_dvd r hi)
  rw [eq, zero_mul] at e
  exact Nat.factorial_ne_zero _ e.symm

theorem loss_le (hr : 0 < r) (hi : i < k) (p : ℕ) :
    (loss k r i).factorization p ≤ (r+i).factorization p - k.factorization p := by
  let x := fun a : Fin k => r + a.val
  let W := ∏ a, x a
  let m := (k-1).factorial
  let w := ∏ a ∈ univ.erase (⟨i,hi⟩ : Fin k), x a
  have hx (a) : x a ≠ 0 := (Nat.add_pos_left hr _).ne'
  have hw : w ≠ 0 := prod_ne_zero_iff.mpr (fun a _ => hx a)
  have hW : W ≠ 0 := prod_ne_zero_iff.mpr (fun a _ => hx a)
  have mk : k*m ∣ W := by
    have e : k*m = k.factorial := by
      dsimp only [m]
      simpa only [Nat.sub_add_cancel (by omega : 1 ≤ k)] using
        (Nat.factorial_succ (k-1)).symm
    rw [e]
    unfold W x
    rw [Fin.prod_univ_eq_prod_range (fun a => r + a), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial _
  have hm : m ≠ 0 := Nat.factorial_ne_zero _
  have hk : k ≠ 0 := by omega
  have low := (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero hk hm) hW).mpr mk p
  rw [Nat.factorization_mul hk hm, Finsupp.add_apply] at low
  have e : (r+i)*w = W := Finset.mul_prod_erase _ x (mem_univ (⟨i,hi⟩ : Fin k))
  rw [← e,Nat.factorization_mul (Nat.add_pos_left hr i).ne' hw,Finsupp.add_apply] at low
  rw [loss,avail_eq r ⟨i,hi⟩]
  change (m / Nat.gcd m w).factorization p ≤ _
  rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,
    Nat.factorization_gcd hm hw,Finsupp.inf_apply]
  omega

theorem distance (hr : 0 < r) (hp : p.Prime)
    (cmp : (r+i).factorization p ≤ (r+j).factorization p) :
    p^((r+i).factorization p) ∣ j-i ∧ p^((r+i).factorization p) ∣ i-j := by
  have a := Nat.ordProj_dvd (r+i) p
  have b := (hp.pow_dvd_iff_le_factorization (Nat.add_pos_left hr j).ne').mpr cmp
  exact ⟨by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub b a,
    by simpa only [Nat.add_sub_add_left] using Nat.dvd_sub a b⟩

end SunRank
#print axioms SunRank.loss_le
#print axioms SunRank.distance
