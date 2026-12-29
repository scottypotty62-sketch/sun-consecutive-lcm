import SunRankStart

/-!
# The part of a factorial above a prescribed prime-power level

If the available distances are 1 through n, we need only account for
the levels strictly above the exponent of p in k. Those distances that
are multiples of q = p ^ v_p(k) contribute exactly v_p((n/q)!).
-/
open Finset
namespace SunRank

def E (k L : ℕ) : ℕ :=
  ∏ p ∈ k.primesBelow, p ^ (((L-1) / p^(k.factorization p)).factorial.factorization p)

theorem E_dvd (k L : ℕ) : E k L ∣ (L-1).factorial := by
  apply dvd_trans _ (SunStart.partial_prod k.primesBelow (Nat.factorial_pos (L-1)))
  apply prod_dvd_prod_of_dvd
  intro p _
  exact pow_dvd_pow p ((Nat.factorization_le_iff_dvd (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)).mpr (Nat.factorial_dvd_factorial (Nat.div_le_self _ _)) p)

theorem strip {p : ℕ} (hp : p.Prime) (n b : ℕ) :
    ∑ d ∈ Icc 1 n, (d.factorization p - b) = (n / p^b).factorial.factorization p := by
  let q := p ^ b
  have pos : 0 < q := pow_pos hp.pos _
  have r : (Icc 1 n).filter (fun d => q ∣ d) =
      (range (n/q)).image (fun i => (i+1)*q) := by
    ext d
    constructor
    · intro h
      obtain ⟨hd,dv⟩ := mem_filter.mp h
      obtain ⟨lb,ub⟩ := mem_Icc.mp hd
      have e := Nat.div_mul_cancel dv
      have nz : d/q ≠ 0 := by intro eq; rw [eq, zero_mul] at e; omega
      have hi := Nat.div_le_div_right (c := q) ub
      exact mem_image.mpr ⟨d/q-1,mem_range.mpr ((Nat.sub_lt (Nat.pos_of_ne_zero nz) Nat.one_pos).trans_le hi),by
        rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero nz),e]⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have ub : i+1 ≤ n/q := mem_range.mp hi
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) pos,
        (Nat.le_div_iff_mul_le pos).mp ub⟩,Nat.dvd_mul_left ..⟩
  have eq : ∑ d ∈ (Icc 1 n).filter (fun d => q ∣ d), (d.factorization p - b) =
      ∑ d ∈ Icc 1 n, (d.factorization p - b) := by
    apply sum_filter_of_ne
    intro d hd ne
    exact (hp.pow_dvd_iff_le_factorization (show d ≠ 0 from
      (show 0 < d from (mem_Icc.mp hd).1).ne')).mpr (by omega)
  rw [← eq, r, sum_image, Nat.factorial_eq_prod_range_add_one,
    Nat.factorization_prod_apply (fun i _ => Nat.succ_ne_zero i)]
  · apply sum_congr rfl
    intro i _
    have eq1 : q.factorization p = b := by simp [q, hp.factorization_pow]
    rw [Nat.factorization_mul (Nat.succ_ne_zero _) pos.ne',Finsupp.add_apply,eq1]
    omega
  · intro i _ j _ e
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right pos e)

theorem sum_distances {p : ℕ} (hp : p.Prime) (x y b : ℕ) :
    (∑ d ∈ Icc 1 x, (d.factorization p - b)) +
    (∑ d ∈ Icc 1 y, (d.factorization p - b)) ≤
    ((x+y)/p^b).factorial.factorization p := by
  rw [strip hp, strip hp, ← Finsupp.add_apply, ← Nat.factorization_mul
    (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  exact (Nat.factorization_le_iff_dvd (Nat.mul_ne_zero (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero _)) (Nat.factorial_ne_zero _)).mpr
    ((Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans
      (Nat.factorial_dvd_factorial Nat.div_add_div_le_add_div)) p

end SunRank
#print axioms SunRank.E_dvd
#print axioms SunRank.sum_distances
