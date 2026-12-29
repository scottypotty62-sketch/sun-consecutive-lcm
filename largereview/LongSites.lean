import LongSlope
import SunDefects

/-!
# Omitting expensive sites and adapting the divisor nets

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
SunDefects.product gives a single bound on all bad sites. The remaining
ones in either end work at every step of the uniform schedule.
-/

namespace SunLong
open Finset SunNets

set_option maxHeartbeats 600000

variable {k l r i A : ℕ}

/-- Natural-number indices for layout, with a harmless value outside the block. -/
def available (k r i : ℕ) : ℕ :=
  if hi : i < k then SunBlock.available r ⟨i,hi⟩ else 1

theorem avail_eq (r : ℕ) (i : Fin k) :
    available k r i.val = SunBlock.available r i := by
  simp only [available,dif_pos i.isLt]

theorem common_dvd (r : ℕ) (i : Fin k) : common k ∣ SunBlock.available r i := by
  refine dvd_trans ?_ (SunDefects.cap_dvd i)
  unfold SunBlock.cap common
  by_cases h : (k-1)/2 ≤ i.val
  · exact (Nat.factorial_dvd_factorial h).trans (Nat.dvd_mul_right ..)
  · exact (Nat.factorial_dvd_factorial (by omega : (k-1)/2 ≤ k-1-i.val)).trans (Nat.dvd_mul_left ..)

theorem avail_dvd (r : ℕ) (hi : i < k) : available k r i ∣ (k-1).factorial := by
  rw [avail_eq r ⟨i,hi⟩]
  exact Nat.gcd_dvd_left _ _

def loss (k r i : ℕ) := (k-1).factorial / available k r i
def expensive (k l r : ℕ) := (range k).filter (fun i => cutoff l < loss k r i)

theorem all_losses (k : ℕ) (hr : 0 < r) :
    (∏ i ∈ range k, loss k r i) ∣ (k-1).factorial := by
  rw [← Fin.prod_univ_eq_prod_range]
  have eq (i : Fin k) : loss k r i.val = SunDefects.loss r i := by
    rw [loss,avail_eq]
    rfl
  simp_rw [eq]
  exact SunDefects.product hr

theorem Scale.few (h : Scale k l) (hr : 0 < r) :
    (expensive k l r).card ≤ k/42 := by
  let E := expensive k l r
  have dvd := (prod_dvd_prod_of_subset E (range k) (loss k r) (filter_subset ..)).trans
    (all_losses k hr)
  have a : cutoff l ^ E.card ≤ 2^(l*(k-1)) := by
    calc
      _ = ∏ _i ∈ E, cutoff l := by rw [prod_const]
      _ ≤ ∏ i ∈ E, loss k r i := prod_le_prod' (fun i hi => (mem_filter.mp hi).2.le)
      _ ≤ (k-1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) dvd
      _ ≤ _ := h.mass_high
  unfold cutoff at a
  rw [← pow_mul] at a
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  rw [Nat.mul_comm 42 l, Nat.mul_assoc] at b
  have pos := h.big
  have c := Nat.le_of_mul_le_mul_left b (by omega)
  change E.card ≤ _
  omega

structure Net (k l : ℕ) where
  U : ℕ
  V : ℕ
  lower : precision l ≤ V
  order : V ≤ U
  upper : U ≤ 2^maxExponent k
  divide : U*V*2^(l+1) ∣ common k
  covers : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^(l+1)) →
    Cover (precision l) V ((precision l+1)*U*2^(l+1)*m) (U*V*2^(l+1)*m)

theorem Scale.has_net (h : Scale k l) : Nonempty (Net k l) := by
  obtain ⟨U,V,lo,ord,up,dvd,cov⟩ := SunTower.certified h.big h.lo
  exact ⟨⟨U,V,lo,ord,bound_U up,dvd,cov⟩⟩

theorem Scale.capacity (h : Scale k l) (g : Net k l) (hi : i < k)
    (cheap : i ∉ expensive k l r) (ha : A ≤ star k l) :
    A*g.U ≤ available k r i := by
  have e : loss k r i ≤ cutoff l :=
    le_of_not_gt (fun t => cheap (mem_filter.mpr ⟨mem_range.mpr hi,t⟩))
  have dv := avail_dvd r hi
  have hp : 0 < loss k r i := Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) dv)
    (Nat.pos_of_dvd_of_pos dv (Nat.factorial_pos _))
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ ≤ star k l*g.U*cutoff l := Nat.mul_le_mul (Nat.mul_le_mul_right _ ha) e
    _ ≤ _ := h.star_cutoff g.upper
    _ = _ := (Nat.mul_div_cancel' dv).symm

theorem Scale.site (h : Scale k l) (g : Net k l) (hi : i < k)
    (cheap : i ∉ expensive k l r) (ha : A ≤ star k l) :
    ∃ W : ℕ, Cover (precision l) g.V W (available k r i) ∧ precision l*A ≤ W := by
  have full : g.U*g.V*2^(l+1) ∣ available k r i := by
    rw [avail_eq r ⟨i,hi⟩]
    exact g.divide.trans (common_dvd ..)
  obtain ⟨m,hm⟩ := full
  have dv := avail_dvd r hi
  have pos : 0 < m := Nat.pos_of_dvd_of_pos
    ((Nat.dvd_mul_left ..).trans (dvd_of_eq hm.symm)) (Nat.pos_of_dvd_of_pos dv (Nat.factorial_pos _))
  have smooth (p : ℕ) (prime : p.Prime) (div : p ∣ m) : p ≤ 2^(l+1) := by
    have md : m ∣ available k r i := (Nat.dvd_mul_left ..).trans (dvd_of_eq hm.symm)
    exact ((prime.dvd_factorial.mp (div.trans (md.trans dv))).trans (Nat.sub_le _ _)).trans h.hi.le
  have au := h.capacity g hi cheap ha
  have low : A*g.V ≤ g.U*2^(l+1)*m*g.V := by
    calc
      _ ≤ A*g.U := Nat.mul_le_mul_left _ g.order
      _ ≤ _ := au
      _ = _ := by rw [hm]; ring
  have pp : 0 < precision l := Nat.pow_pos (by decide)
  have size := Nat.le_of_mul_le_mul_right low (pp.trans_le g.lower)
  rw [hm]
  refine ⟨_,g.covers m pos smooth,?_⟩
  calc
    _ ≤ (precision l+1)*(g.U*2^(l+1)*m) := Nat.mul_le_mul (Nat.le_succ _) size
    _ = _ := by ring

#print axioms SunLong.Scale.few
#print axioms SunLong.Scale.site
end SunLong
