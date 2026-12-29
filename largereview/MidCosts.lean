import MidScalar
import LongSlope
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.GCDMonoid.Finset

/-!
# A common initial slope in a band of lengths

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Check one binomial coefficient at the left endpoint. Passing to a
larger length can only enlarge this coefficient and the 2-adic
order of the factorial. Round a permitted slope down to a multiple
of 31!, charging less than one extra bit for that rounding.
-/

namespace SunMid
open SunLong

set_option maxHeartbeats 900000
set_option maxRecDepth 3500
variable {k a l R : ℕ}

def testIndex (a l R : ℕ) : Prop :=
  2^(R+12) * ((index a l).factorial * (a-1-index a l).factorial) ≤ M a
instance (a l R : ℕ) : Decidable (testIndex a l R) := by unfold testIndex; infer_instance

theorem near (a l : ℕ) : index a l ≤ (a-1)/2 :=
  (Nat.sub_le (a/2-1) _).trans (by omega)

theorem towards (_ha : 301 ≤ a) (ak : a ≤ k) (test : testIndex a l R) :
    2^(R+12) ≤ (k-1).choose (index k l) := by
  have le : index a l ≤ a-1 := (near a l).trans (Nat.div_le_self _ _)
  have ex : 2^(R+12) ≤ (a-1).choose (index a l) := by
    apply Nat.le_of_mul_le_mul_right _
      (Nat.mul_pos (Nat.factorial_pos (index a l)) (Nat.factorial_pos (a-1-index a l)))
    rw [← Nat.mul_assoc ((a-1).choose _),Nat.choose_mul_factorial_mul_factorial le]
    exact test
  exact (ex.trans (Nat.choose_le_choose _ (Nat.sub_le_sub_right ak 1))).trans
    (choose_toward (by unfold index; omega) (near k l))

theorem owner_cost (ha : 301 ≤ a) (ak : a ≤ k)
    (test : testIndex a l R) (parity : 2^(R+12) ∣ M a) :
    charge k l * 2^(R+12) ≤ M k := by
  let j := index k l
  have hc : 2^(R+12) ≤ (k-1).choose j := towards ha ak test
  have f : 2^(R+12) ∣ M k :=
    parity.trans (Nat.factorial_dvd_factorial (Nat.sub_le_sub_right ak 1))
  have r : R+12 ≤ (M k).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).mp f
  change max (j.factorial*(k-1-j).factorial) (M k/2^((M k).factorization 2))*2^(R+12) ≤ M k
  rw [Nat.mul_comm]
  rcases le_total (M k/2^((M k).factorization 2)) (j.factorial*(k-1-j).factorial) with t|t
  · rw [max_eq_left t]
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [← Nat.mul_assoc,Nat.choose_mul_factorial_mul_factorial
      (show j ≤ k-1 from (near k l).trans (Nat.div_le_self _ _))]
    exact le_rfl
  · rw [max_eq_right t]
    refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2) r)).trans ?_
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self _ _

theorem rest_cost (up : k < 4096) (save : 78 ≤ R)
    (floorM : 2^(2*(R+25)) ≤ M k) (pk : k.primeCounting' ≤ k) :
    (k+3*2^78+k.primeCounting'*Nat.sqrt (M k)) * 2^(R+12) ≤ M k := by
  let Z := Nat.sqrt (M k)
  have z : 2^(R+25) ≤ Z := by
    apply Nat.le_sqrt.mpr
    rw [← pow_add,← Nat.two_mul]
    exact floorM
  have period : 2^78 ≤ Z := (Nat.pow_le_pow_right (by decide) (by omega)).trans z
  have grow : k.primeCounting'*Z ≤ k*Z := Nat.mul_le_mul_right _ pk
  have budget : (k+4)*2^(R+12) ≤ Z := by
    calc
      _ ≤ 2^13*2^(R+12) := Nat.mul_le_mul_right _ (by omega)
      _ = 2^(R+25) := by rw [← pow_add,show 13+(R+12)=R+25 by omega]
      _ ≤ Z := z
  calc
    _ ≤ (k+4)*Z * 2^(R+12) := by
      apply Nat.mul_le_mul_right
      change k+3*2^78+k.primeCounting'*Z ≤ (k+4)*Z
      rw [Nat.add_mul]
      omega
    _ = (k+4)*2^(R+12)*Z := by rw [Nat.mul_right_comm]
    _ ≤ Z*Z := Nat.mul_le_mul_right _ budget
    _ ≤ _ := Nat.sqrt_le _

theorem rounded (save : 78 ≤ R) (floorM : 2^(2*(R+25)) ≤ M k) :
    ∃ S : ℕ, 0 < S ∧ (Finset.Icc 1 31).lcm id ∣ S ∧
      S*2^R ≤ M k ∧ M k < S*2^(R+1) := by
  let t := grid*2^R
  have tp : 0 < t := Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos (by decide))
  have st : t ≤ M k := by
    calc
      _ ≤ 2^113 * 2^R := Nat.mul_le_mul_right _ (by decide +kernel : grid ≤ 2^113)
      _ ≤ 2^(2*(R+25)) := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ _ := floorM
  let q := M k / t
  have qpos : 0 < q := Nat.div_pos st tp
  have d : (Finset.Icc 1 31).lcm id ∣ grid := by
    apply Finset.lcm_dvd
    intro i hi
    exact Nat.dvd_factorial (m := i) (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
  refine ⟨q*grid,Nat.mul_pos qpos (Nat.factorial_pos _), d.trans (Nat.dvd_mul_left ..),?_,?_⟩
  · rw [Nat.mul_assoc]
    exact Nat.div_mul_le_self _ _
  · calc
      M k < (q+1)*t := (Nat.div_lt_iff_lt_mul tp).mp (Nat.lt_succ_self q)
      _ ≤ (q*2)*t := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by unfold t; rw [pow_succ]; ring

theorem slope (up : k < 4096) (save : 78 ≤ R) (floorM : 2^(2*(R+25)) ≤ M k)
    (pk : k.primeCounting' ≤ k) (owner : charge k l * 2^(R+12) ≤ M k) :
    ∃ S : ℕ, 0 < S ∧ (Finset.Icc 1 31).lcm id ∣ S ∧ S ≤ M k ∧ S*2^R ≤ M k ∧
      992*(k+3*2^78+charge k l+k.primeCounting'*Nat.sqrt (M k)) ≤ S := by
  obtain ⟨S,pos,div,lo,hi⟩ := rounded save floorM
  refine ⟨S,pos,div,?_,lo,?_⟩
  · exact (Nat.mul_one _).symm.le.trans ((Nat.mul_le_mul_left _ (Nat.pow_pos (by decide))).trans lo)
  have rest := rest_cost up save floorM pk
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : (0:ℕ) < 2) (n:=R+12))
  rw [pow_succ] at hi
  have lim : S*2^(R+12) = S*2^R*4096 := by rw [pow_add,← Nat.mul_assoc]; rfl
  rw [lim, Nat.mul_assoc 992,show (k+3*2^78+charge k l+k.primeCounting'*Nat.sqrt (M k)) =
      (k+3*2^78+k.primeCounting'*Nat.sqrt (M k))+charge k l by omega,Nat.add_mul]
  rw [← Nat.mul_assoc] at hi
  omega

#print axioms SunMid.owner_cost
#print axioms SunMid.slope
end SunMid
