import SunQuestion
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

-- Reduction mo-507228-c2.R2 of Sun’s consecutive-product LCM question.
-- Credit: @scottypotty62-sketch with OpenAI Codex
-- Source: https://mathoverflow.net/questions/507228

/-!
# Mixed coefficient sums for the corrected LCM question

There is no need to fix one coefficient sum for a whole length.
Let A be a common multiple of the coefficients and C a common multiple
of their sums. Every weighted block recurs after a shift of C*A times
lcm(1,...,k-1) in the represented integer. The finite test is equivalent
to coverage of the entire tail by bounded weighted blocks. This last
equivalence concerns the method, not every possible LCM representation.

Provenance at lefttosolve2/open-math-agents, revision
88d91767b0d2ee4d7b7f8855c5d4beb9c12a5364, on the earlier question.
The minimum, threshold and pairwise gcd arguments below adapt Yizhi
Jiao, reductions/mo-507228.R1.lean (including project note 514696).
The factorial band adapts proofs/mo-507228.R1.H1.R3.H1.lean from
PR 299883, following @sunidhiashtekar. The short-length result H1
has a prior proof in proofs/mo-507228.R2.H1.R2.H1.lean.
Related approaches include @xup5 PR 230227 (including a computational
claim at length 10), @Falcury PR 300515, @moussan PR 343151 and
@yxchen-leo on single-sum local certificates (mo-507228.R2.H1.R2).

The overlapping reduction at PR 402052 by @bigdegenenergy
concerns the minimum, factorial band and small tails separately.
This alternative removes the unrestricted large-length LCM task by
proving a mixed-slope period rule and a sufficient prime-power test.

H2 asks for the two tails admitting separate grid certificates.
H3 asks for finite progression covers at 12 through 22. H4 asks for
two prescribed moments, subject to local prime-power divisibility, in
a bounded interval at each larger length. The lcm of the weighted tuple
is eliminated from both tasks. Neither is asserted as proved in Lean.

The carry argument below shows that at each site that can be left
free the gcd of (k-1)! with k!/lcm(1,...,floor(k/2)) is available.
The common menu is used through length 49. The remaining lengths
permit the actual complementary divisors as well. The short-prime and
lcm lemmas adapt @yxchen-leo PR 303083. The factorial-cap and difference
lemmas adapt @para1lel PR 318012. Both concern the older formulation.
-/

namespace OMA.R_mo_507228_c2_R2
open Finset OMA.S_mo_507228_c2

private lemma sum_cost_le_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : (∑ i ∈ s, (f i - 1)) + 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hpos := hf a (mem_insert_self _ _)
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hu]
    simp only [Nat.succ_sub_one]
    rw [Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left u (show 1 ≤ ∏ i ∈ s, f i by omega)
    simp only [Nat.mul_one] at hmul
    omega

private lemma single_cost (s : Finset ℕ) (x : ℕ)
    (hx : 0 < x) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (p ^ x.factorization p - 1)) + 1 ≤ x := by
  classical
  apply (sum_cost_le_product s _ (fun p h => pow_pos (hp p h).pos _)).trans
  let t := s ∪ x.primeFactors
  have sub : x.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ x.factorization p = x := by
    calc
      _ = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Nat.le_of_dvd hx
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ x.factorization p) subset_union_left).trans hprod.dvd

private lemma prime_cost_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i, 0 < x i) (p : ℕ) :
    p ^ (s.lcm x).factorization p - 1 ≤ ∑ i ∈ s, (p ^ (x i).factorization p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, lcm_insert]
    change p ^ ((x i).lcm (s.lcm x)).factorization p - 1 ≤ _
    rw [Nat.factorization_lcm (hx i).ne' (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hx j).ne'))]
    simp only [Finsupp.sup_apply]
    rcases le_total ((x i).factorization p) ((s.lcm x).factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      omega
    · rw [sup_eq_left.mpr h]
      omega

/-- Any feasible sum has to pay for every prime-power factor of k!. -/
theorem lower_bound {k n : ℕ} (h : sumWithLcm k n) :
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n := by
  classical
  obtain ⟨r, hr, x, hx, hsum, heq⟩ := h
  have dvdL : k.factorial ∣ univ.lcm x := by
    rw [heq, Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have hnz : univ.lcm x ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have h1 : (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤
      ∑ i, ∑ p ∈ k.factorial.primeFactors, (p ^ (x i).factorization p - 1) := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
      ((Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mpr dvdL p)
    exact (Nat.sub_le_sub_right hpow 1).trans (prime_cost_lcm univ x hx p)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    single_cost k.factorial.primeFactors (x i) (hx i) (fun _ h => Nat.prime_of_mem_primeFactors h))
  rw [sum_add_distrib, hsum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega


private lemma primes_fit (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have sub : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pp.one_le, pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa [Nat.card_Icc] using card_le_card sub


private lemma odd_le_three_pow (m : ℕ) : 2*m+1 ≤ 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma odd_prime_power_bound {p k : ℕ} (pp : p.Prime) (h : p ≠ 2) :
    p ^ k.factorial.factorization p ≤ 3^(k/2) := by
  obtain ⟨u, hu⟩ := pp.odd_of_ne_two h
  let e := k.factorial.factorization p
  have hval := Nat.sub_one_mul_factorization_factorial (n := k) pp
  have h₀ : (p-1)*e ≤ k := by dsimp [e]; omega
  have h₁ : p-1 = 2*u := by omega
  rw [h₁, Nat.mul_assoc] at h₀
  calc
    p ^ e ≤ (3^u)^e := Nat.pow_le_pow_left (by have := odd_le_three_pow u; omega) _
    _ = 3^(u*e) := (pow_mul _ _ _).symm
    _ ≤ 3^(k/2) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma exponential_bound (m : ℕ) (hm : 20 ≤ m) :
    (2*m+4)*3^m ≤ 2^(2*m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have ht : 2*(m+1)-1 = (2*m-1)+2 := by omega
    rw [pow_succ (3:ℕ), ht, pow_add]
    have hc : (2*(m+1)+4)*3 ≤ 4*(2*m+4) := by omega
    calc
      _ = ((2*(m+1)+4)*3)*3^m := by ring
      _ ≤ (4*(2*m+4))*3^m := Nat.mul_le_mul_right _ hc
      _ = 4*((2*m+4)*3^m) := by ring
      _ ≤ 4*2^(2*m-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The least feasible sum never exceeds the proposed exponential threshold. -/
theorem minimum_le_threshold (k : ℕ) (hk : 2 < k) :
    k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) ≤ 2^k-2 := by
  classical
  by_cases hsmall : k < 40
  · have table : ∀ j : Fin 40, 2 < j.val →
        j.val + ∑ p ∈ j.val.factorial.primeFactors, (p^j.val.factorial.factorization p-1) ≤ 2^j.val-2 := by
      decide +kernel
    exact table ⟨k,hsmall⟩ hk
  let m := k/2
  have hm : 20 ≤ m := by dsimp [m]; omega
  have hkm : 2*m ≤ k ∧ k ≤ 2*m+1 := by dsimp [m]; omega
  have binpos : 0 < ((2:ℕ).digits k).sum := by
    have hn : k ≠ 0 := by omega
    have hn' : (2:ℕ).digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)).trans_le
      (List.le_sum_of_mem (List.getLast_mem (l := (2:ℕ).digits k) (h := hn')))
  have twoExp := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at twoExp
  have twoBound := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show k.factorial.factorization 2 ≤ k-1 by omega)
  have inP : 2 ∈ k.factorial.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.prime_two.dvd_factorial.mpr (by omega),k.factorial_ne_zero⟩
  let S := k.factorial.primeFactors.erase 2
  have oddSum : (∑ p ∈ S, (p^k.factorial.factorization p-1)) ≤ k * 3^m := by
    calc
      _ ≤ ∑ _p ∈ S, 3^m := by
        apply sum_le_sum
        intro p hp
        have h := odd_prime_power_bound (k := k) (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))
          (ne_of_mem_erase hp)
        dsimp only [m]
        omega
      _ = S.card * 3^m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((show S.card ≤ k.factorial.primeFactors.card from card_erase_le).trans (primes_fit k))
  have full := add_sum_erase k.factorial.primeFactors (fun p => p^k.factorial.factorization p-1) inP
  change _ + (∑ p ∈ S, (p^k.factorial.factorization p-1)) = _ at full
  have hm3 := odd_le_three_pow m
  have h₀ : k + 2 ≤ 2*3^m := by omega
  have h₁ := Nat.mul_le_mul_right (3^m) (show k ≤ 2*m+2 by omega)
  have h₂ : k+k*3^m+2 ≤ (2*m+4)*3^m := by nlinarith only [h₀,h₁]
  have h₃ := (h₂.trans (exponential_bound m hm)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2*m-1 ≤ k-1 by omega))
  have endpow : (2:ℕ)^k = 2^(k-1)*2 := by
    conv_lhs => rw [show k=k-1+1 by omega, pow_succ]
  omega



private theorem next_digit {h P y z n : ℕ} (_hP : h ≤ P) (hwide : y + P ≤ z + 1)
    (lo : h + y ≤ n) (m : ℕ) (hm : 0 < m) (hi : n ≤ m * P + z) :
    ∃ a : ℕ, (a = h ∨ ∃ t, 0 < t ∧ t ≤ m ∧ a = t * P) ∧ a + y ≤ n ∧ n ≤ a + z := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [Nat.succ_mul] at hi
    by_cases hm' : m = 0
    · subst m
      rw [Nat.zero_mul] at hi
      by_cases endh : n ≤ h + z
      · exact ⟨h, Or.inl rfl, lo, endh⟩
      · exact ⟨P, Or.inr ⟨1, by omega, by omega, (Nat.one_mul P).symm⟩, by omega, by omega⟩
    by_cases cut : n ≤ m * P + z
    · obtain ⟨a, ha, hl, hu⟩ := ih (by omega) cut
      refine ⟨a, ?_, hl, hu⟩
      rcases ha with e|⟨t, ht, htm, he⟩
      · exact Or.inl e
      · exact Or.inr ⟨t, ht, by omega, he⟩
    · exact ⟨m * P + P, Or.inr ⟨m + 1, by omega, le_rfl, (Nat.succ_mul m P).symm⟩, by omega, hi⟩

private theorem digit_interval (k : ℕ) (b : ℕ → ℕ)
    (hb : ∀ i < k, b i ∣ k.factorial / (i + 1).factorial) (j : ℕ) (hj : j ≤ k) :
    (∑ i ∈ Ico j k, b i) + k.factorial / j.factorial ≤
      (∑ i ∈ Ico j k, k.factorial / i.factorial) + 1 ∧
    ∀ n : ℕ, (∑ i ∈ Ico j k, b i) ≤ n → n ≤ (∑ i ∈ Ico j k, k.factorial / i.factorial) →
      ∃ x : ℕ → ℕ, (∀ i ∈ Ico j k, b i ∣ x i ∧ x i ∣ k.factorial) ∧
        ∑ i ∈ Ico j k, x i = n := by
  induction hj using Nat.decreasingInduction with
  | self =>
    simp [Nat.div_self k.factorial_pos]
  | of_succ j hj ih =>
    have recP : k.factorial / j.factorial = (j + 1) * (k.factorial / (j + 1).factorial) := by
      apply Nat.mul_right_cancel j.factorial_pos
      rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial (Nat.le_of_lt hj)),
        Nat.mul_comm (j + 1), Nat.mul_assoc, ← Nat.factorial_succ,
        Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)]
    have I : Ico j k = insert j (Ico (j+1) k) := by
      ext t
      simp only [mem_Ico, mem_insert]
      omega
    have hjout : j ∉ Ico (j+1) k := by simp
    have hpos : 0 < k.factorial / (j + 1).factorial :=
      Nat.div_pos (Nat.le_of_dvd k.factorial_pos (Nat.factorial_dvd_factorial hj)) (Nat.factorial_pos _)
    have hle := Nat.le_of_dvd hpos (hb j hj)
    rw [I, sum_insert hjout, sum_insert hjout, recP]
    constructor
    · have hwide := ih.1
      omega
    intro n lo hi
    obtain ⟨a, ha, hl, hu⟩ := next_digit hle ih.1 lo (j + 1) (by omega) hi
    obtain ⟨x, hx, he⟩ := ih.2 (n-a) (by omega) (by omega)
    refine ⟨fun i => if i = j then a else x i, ?_, ?_⟩
    · intro i hi'
      rcases mem_insert.mp hi' with rfl|hin
      · simp only [if_true]
        have e := Nat.div_mul_cancel (Nat.factorial_dvd_factorial hj)
        rcases ha with rfl|⟨t,ht,htj,rfl⟩
        · exact ⟨dvd_refl _, (hb _ hj).trans (dvd_of_mul_right_eq _ e)⟩
        · refine ⟨(hb _ hj).trans (dvd_mul_left _ _), ?_⟩
          rw [Nat.mul_comm t]
          exact (Nat.mul_dvd_mul_left _ (Nat.dvd_factorial ht htj)).trans e.dvd
      · simp only [if_neg (show i ≠ j from fun h => hjout (h ▸ hin))]
        exact hx i hin
    · rw [sum_insert hjout, if_pos rfl]
      have q : ∑ i ∈ Ico (j+1) k, (if i = j then a else x i) = ∑ i ∈ Ico (j+1) k, x i := by
        apply sum_congr rfl
        intro i hi'
        exact if_neg (show i ≠ j from fun h => hjout (h ▸ hi'))
      rw [q, he]
      omega


/-- Prime p is assigned to digit j = p-1. Thus this digit's place value
already contains the entire p-part. The digit can be varied freely from
1 through j times that value without losing its LCM contribution. -/
theorem factorial_band (k n : ℕ)
    (lo : k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n)
    (hi : n ≤ ∑ i ∈ range k, k.factorial / i.factorial) : sumWithLcm k n := by
  let primes := k.factorial.primeFactors
  let b := fun i : ℕ => if i + 2 ∈ primes then (i + 2) ^ k.factorial.factorization (i + 2) else 1
  have hb (i : ℕ) (hi : i < k) : b i ∣ k.factorial / (i + 1).factorial := by
    dsimp only [b]
    split
    next h =>
      have pp := Nat.prime_of_mem_primeFactors h
      have cp := pp.coprime_iff_not_dvd.mpr
        (show ¬(i+2) ∣ (i+1).factorial from fun e => by have := pp.dvd_factorial.mp e; omega)
      apply (cp.pow_left _).dvd_of_dvd_mul_right
      rw [Nat.div_mul_cancel (Nat.factorial_dvd_factorial hi)]
      exact Nat.ordProj_dvd _ _
    next => exact one_dvd _
  have cost : ∑ i ∈ range k, b i = k + ∑ p ∈ primes, (p ^ k.factorial.factorization p - 1) := by
    have splitb (i : ℕ) : b i = 1 + (if i + 2 ∈ primes then
        (i+2) ^ k.factorial.factorization (i+2) - 1 else 0) := by
      dsimp only [b]
      split
      · have : 0 < (i+2) ^ k.factorial.factorization (i+2) := pow_pos (by omega) _
        omega
      · rfl
    simp_rw [splitb]
    rw [sum_add_distrib, ← sum_filter, sum_const, card_range, smul_eq_mul, mul_one]
    congr 1
    refine sum_bij' (fun i _ => i + 2) (fun p _ => p - 2) ?_ ?_ ?_ ?_ ?_
    · exact fun _ h => (mem_filter.mp h).2
    · intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      have := pp.two_le
      have := pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [show p - 2 + 2 = p by omega]⟩
    · intro i _; omega
    · intro p hp; have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
    · intro i _; rfl
  have band := digit_interval k b hb 0 (Nat.zero_le k)
  rw [Nat.Ico_zero_eq_range, cost] at band
  obtain ⟨x, hx, he⟩ := band.2 n lo hi
  let f := fun i : Fin k => x i
  have hdiv (i : Fin k) : f i ∣ k.factorial := (hx _ (mem_range.mpr i.isLt)).2
  have hpos (i : Fin k) := Nat.pos_of_dvd_of_pos (hdiv i) k.factorial_pos
  refine ⟨1, by decide, f, hpos, (Fin.sum_univ_eq_sum_range x k).trans he, ?_⟩
  rw [Fin.prod_univ_eq_prod_range (fun i => 1+i), ← Nat.ascFactorial_eq_prod_range, Nat.one_ascFactorial]
  refine Nat.dvd_antisymm (lcm_dvd fun i _ => hdiv i) ?_
  have hnz : univ.lcm f ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hpos i).ne')
  apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mp
  intro p
  by_cases hp : p ∈ primes
  · have pp := Nat.prime_of_mem_primeFactors hp
    have := pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)
    have := pp.two_le
    let i : Fin k := ⟨p - 2, by omega⟩
    apply (pp.pow_dvd_iff_le_factorization hnz).mp
    have e : b i = p ^ k.factorial.factorization p := by
      dsimp only [b]
      rw [show i.val + 2 = p by dsimp [i]; omega, if_pos hp]
    rw [← e]
    exact (hx _ (mem_range.mpr i.isLt)).1.trans (dvd_lcm (f := f) (mem_univ i))
  · have hz : k.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]

private lemma gcd_lcm_nat {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a.gcd (b.lcm c) = (a.gcd b).lcm (a.gcd c) := by
  have ab : a.gcd b ≠ 0 := Nat.gcd_ne_zero_left ha
  have ac : a.gcd c ≠ 0 := Nat.gcd_ne_zero_left ha
  have bc := Nat.lcm_ne_zero hb hc
  apply Nat.eq_of_factorization_eq' (Nat.gcd_ne_zero_left ha) (Nat.lcm_ne_zero ab ac)
  rw [Nat.factorization_gcd ha bc, Nat.factorization_lcm hb hc,
    Nat.factorization_lcm ab ac, Nat.factorization_gcd ha hb, Nat.factorization_gcd ha hc]
  ext p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply]
  exact inf_sup_left (a.factorization p) (b.factorization p) (c.factorization p)

private lemma gcd_fin_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (a : ℕ) (ha : a ≠ 0) (hx : ∀ i, x i ≠ 0) :
    a.gcd (s.lcm x) = s.lcm (fun i => a.gcd (x i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [lcm_insert,lcm_insert]
    change a.gcd ((x j).lcm (s.lcm x)) = (a.gcd (x j)).lcm _
    rw [gcd_lcm_nat ha (hx j) (lcm_ne_zero_iff.mpr (fun i _ => hx i)),ih]

/-- The quotient of a product by its LCM is determined by the pairwise gcds. -/
private lemma cross_lcm {ι : Type*} (s : Finset ι) (x y : ι → ℕ)
    (hx : ∀ i, x i ≠ 0) (hy : ∀ i, y i ≠ 0)
    (pairs : ∀ i j, i ≠ j → (x i).gcd (x j) = (y i).gcd (y j)) :
    (∏ i ∈ s, x i) * s.lcm y = (∏ i ∈ s, y i) * s.lcm x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    have hcommon : (x j).gcd (s.lcm x) = (y j).gcd (s.lcm y) := by
      rw [gcd_fin_lcm s x _ (hx j) hx, gcd_fin_lcm s y _ (hy j) hy]
      apply Finset.lcm_congr rfl
      intro i hi
      exact pairs j i (fun h => hj (h ▸ hi))
    let g := (x j).gcd (s.lcm x)
    have xmul : g * (x j).lcm (s.lcm x) = x j * s.lcm x := Nat.gcd_mul_lcm _ _
    have ymul : g * (y j).lcm (s.lcm y) = y j * s.lcm y := by
      dsimp [g]; rw [hcommon,Nat.gcd_mul_lcm]
    rw [prod_insert hj,prod_insert hj,lcm_insert,lcm_insert]
    change x j * (∏ i ∈ s, x i) * (y j).lcm (s.lcm y) =
      y j * (∏ i ∈ s, y i) * (x j).lcm (s.lcm x)
    apply Nat.mul_left_cancel (show 0 < g from Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero (hx j)))
    calc
      _ = x j * (∏ i ∈ s, x i) * (g * (y j).lcm (s.lcm y)) := by ring
      _ = x j * y j * ((∏ i ∈ s, x i) * s.lcm y) := by rw [ymul]; ring
      _ = x j * y j * ((∏ i ∈ s, y i) * s.lcm x) := by rw [ih]
      _ = y j * (∏ i ∈ s, y i) * (g * (x j).lcm (s.lcm x)) := by rw [xmul]; ring
      _ = _ := by ring

/-- A common factor of two scaled entries divides the determinant of their
two linear polynomials. -/
private lemma gcd_scaled_bound (a b r i j : ℕ) (h : i ≤ j) :
    (a*(r+i)).gcd (b*(r+j)) ∣ a*b*(j-i) := by
  let g := (a*(r+i)).gcd (b*(r+j))
  have hi : g ∣ b*(a*(r+i)) := dvd_mul_of_dvd_right (Nat.gcd_dvd_left _ _) _
  have hj : g ∣ a*(b*(r+j)) := dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
  have eqn : a*(b*(r+j)) = b*(a*(r+i))+a*b*(j-i) := by
    have eqj : r+j = (r+i)+(j-i) := by omega
    rw [eqj]; ring
  rw [eqn] at hj
  exact (Nat.dvd_add_right hi).mp hj

private lemma gcd_mod_stable {x y x' y' C : ℕ}
    (h : x ≡ x' [MOD C]) (h' : y ≡ y' [MOD C])
    (g : x.gcd y ∣ C) (g' : Nat.gcd x' y' ∣ C) : x.gcd y = Nat.gcd x' y' := by
  have part {a b c d : ℕ} (u : a ≡ c [MOD C]) (v : b ≡ d [MOD C]) (e : a.gcd b ∣ C) :
      a.gcd b ∣ c.gcd d := by
    apply Nat.dvd_gcd
    · apply Nat.modEq_zero_iff_dvd.mp
      exact ((u.of_dvd e).symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_left a b)))
    · apply Nat.modEq_zero_iff_dvd.mp
      exact ((v.of_dvd e).symm.trans (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right a b)))
  exact Nat.dvd_antisymm (part h h' g) (part h.symm h'.symm g')

private lemma periodic_pair (a b r d t i j : ℕ) (hij : i ≤ j)
    (had : a*(j-i) ∣ d) (hbd : b*(j-i) ∣ d) :
    (a*(r+i)).gcd (b*(r+j)) = (a*(r+d*t+i)).gcd (b*(r+d*t+j)) := by
  let C := a*b*(j-i)
  have ha : C ∣ a*d*t := by
    have h := Nat.mul_dvd_mul_left a hbd
    exact dvd_mul_of_dvd_left (by simpa [C,Nat.mul_assoc] using h) _
  have hb : C ∣ b*d*t := by
    have h := Nat.mul_dvd_mul_left b had
    exact dvd_mul_of_dvd_left (by simpa [C,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h) _
  have move (v z : ℕ) (hd : C ∣ v*d*t) :
      v*(r+z) ≡ v*(r+d*t+z) [MOD C] := by
    have h := (Nat.ModEq.refl (v*(r+z))).add (Nat.modEq_zero_iff_dvd.mpr hd).symm
    convert h using 1 <;> ring
  exact gcd_mod_stable (move a i ha) (move b j hb)
    (gcd_scaled_bound a b r i j hij) (gcd_scaled_bound a b (r+d*t) i j hij)

/-- A certified pattern at one starting point gives an infinite progression
of LCM representations. The shift only needs to clear the weighted distances
between positions. -/
private lemma scaled_progression {k : ℕ} (a : Fin k → ℕ) {r d : ℕ}
    (apos : ∀ i, 0 < a i) (rpos : 0 < r)
    (step : ∀ i j : Fin k, i < j →
      a i * (j.val-i.val) ∣ d ∧ a j * (j.val-i.val) ∣ d)
    (base : univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val))
    (t : ℕ) :
    ∃ R : ℕ, 0 < R ∧
      (∑ i, a i*(R+i.val)) = (∑ i, a i*(r+i.val)) + ((∑ i, a i)*d)*t ∧
      univ.lcm (fun i => a i*(R+i.val)) = ∏ i : Fin k, (R+i.val) := by
  classical
  let x (i : Fin k) := a i*(r+i.val)
  let R := r+d*t
  let y (i : Fin k) := a i*(R+i.val)
  have xpos (i : Fin k) : 0 < x i := Nat.mul_pos (apos i) (by omega)
  have ypos (i : Fin k) : 0 < y i := Nat.mul_pos (apos i) (by dsimp [R]; omega)
  have pair (i j : Fin k) (h : i < j) : (x i).gcd (x j) = (y i).gcd (y j) :=
    periodic_pair (a i) (a j) r d t i j h.le (step i j h).1 (step i j h).2
  have pairs (i j : Fin k) (h : i ≠ j) : (x i).gcd (x j) = (y i).gcd (y j) := by
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact pair i j hlt
    · simpa only [Nat.gcd_comm] using pair j i hgt
  have h := cross_lcm univ x y (fun i => (xpos i).ne') (fun i => (ypos i).ne') pairs
  have ex : (∏ i, x i) = (∏ i, a i)*(∏ i : Fin k, (r+i.val)) := Finset.prod_mul_distrib
  have ey : (∏ i, y i) = (∏ i, a i)*(∏ i : Fin k, (R+i.val)) := Finset.prod_mul_distrib
  change univ.lcm x = _ at base
  rw [ex,ey,base] at h
  refine ⟨R,by dsimp [R]; omega,?_,?_⟩
  · change (∑ i, y i) = _
    have eqn (i : Fin k) : y i = a i*(r+i.val) + a i*(d*t) := by dsimp [y,R]; ring
    simp_rw [eqn,Finset.sum_add_distrib,← Finset.sum_mul]
    ring
  · change univ.lcm y = _
    have pos : 0 < ∏ i, x i := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun i _ => (xpos i).ne'))
    rw [ex] at pos
    apply Nat.mul_left_cancel pos
    calc
      _ = _ := h
      _ = _ := by ring


/-- A common positive multiple of the integers through m. -/
private lemma period_pos (m : ℕ) : 0 < (Icc 1 m).lcm id :=
  Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr fun i hi =>
    (show 0 < i from (mem_Icc.mp hi).1).ne')

private lemma period_dvd {m i : ℕ} (hi : 0 < i) (h : i ≤ m) : i ∣ (Icc 1 m).lcm id :=
  dvd_lcm (f := id) (mem_Icc.mpr ⟨hi,h⟩)

/-- Lift a finite window while retaining the individual multipliers.
Only the common multiples A of the multipliers and C of their sums
enter the period. The new block start can depend on the witness. -/
theorem lift_window (k B M A C : ℕ) (ha : 0 < A) (hc : 0 < C)
    (rows : ∀ n : ℕ, B ≤ n → n < B + C * (A * (Icc 1 (k-1)).lcm id) →
      ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ, (∀ i, 0 < a i ∧ a i ∣ A) ∧
        (∑ i, a i) ∣ C ∧ (∑ i, a i) ≤ M ∧
        (∑ i, a i*(r+i.val)) = n ∧
        univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val))
    (n : ℕ) (hn : B ≤ n) :
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ M ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val) := by
  let d := A * (Icc 1 (k-1)).lcm id
  let W := C*d
  have hw : 0 < W := Nat.mul_pos hc (Nat.mul_pos ha (period_pos _))
  let m := B + (n-B)%W
  have hm : m < B + W := Nat.add_lt_add_left (Nat.mod_lt _ hw) _
  obtain ⟨r, hr, a, h, hs, hb, he, hl⟩ := rows m (Nat.le_add_right _ _) hm
  have step (i j : Fin k) (ij : i < j) :
      a i * (j.val-i.val) ∣ d ∧ a j * (j.val-i.val) ∣ d := by
    have gap : (j.val-i.val) ∣ (Icc 1 (k-1)).lcm id :=
      period_dvd (by omega) (by omega)
    exact ⟨Nat.mul_dvd_mul (h i).2 gap, Nat.mul_dvd_mul (h j).2 gap⟩
  obtain ⟨u, hu⟩ := hs
  obtain ⟨R, hR, hsum, hL⟩ := scaled_progression a (fun i => (h i).1) hr step hl
    (u*((n-B)/W))
  refine ⟨R, hR, a, fun i => (h i).1, hb, hsum.trans ?_, hL⟩
  rw [he]
  have hz : W = (∑ i, a i)*u*d := by dsimp [W]; rw [hu]
  have hq : m + W*((n-B)/W) = n := by
    have e := Nat.mod_add_div (n-B) W
    dsimp [m]
    omega
  calc
    _ = m + ((∑ i, a i)*u*d)*((n-B)/W) := by ring
    _ = n := by rw [← hz]; exact hq

/-- The two common multiples can be chosen from finite divisor lists.
Taking the full lists recovers any bounded system of weighted blocks. -/
theorem window_iff (k B M : ℕ) (hk : 0 < k) :
    (∃ A C : ℕ, A ∣ (Icc 1 M).lcm id ∧ C ∣ (Icc 1 M).lcm id ∧
      ∀ n : ℕ, B ≤ n → n < B + C * (A * (Icc 1 (k-1)).lcm id) →
        ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ, (∀ i, 0 < a i ∧ a i ∣ A) ∧
          (∑ i, a i) ∣ C ∧ (∑ i, a i) ≤ M ∧
          (∑ i, a i*(r+i.val)) = n ∧
          univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val)) ↔
    ∀ n : ℕ, B ≤ n → ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ M ∧ (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val) := by
  constructor
  · rintro ⟨A,C,ha,hc,rows⟩
    exact lift_window k B M A C (Nat.pos_of_dvd_of_pos ha (period_pos M))
      (Nat.pos_of_dvd_of_pos hc (period_pos M)) rows
  · intro tail
    refine ⟨_,_,dvd_refl _,dvd_refl _,?_⟩
    intro n hn _
    obtain ⟨r,hr,a,h,hb,he,hl⟩ := tail n hn
    have sub (i : Fin k) : a i ≤ ∑ j, a j :=
      single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have pos : 0 < ∑ j, a j := (h ⟨0,hk⟩).trans_le (sub _)
    exact ⟨r,hr,a,fun i => ⟨h i,period_dvd (h i) ((sub i).trans hb)⟩,
      period_dvd pos hb,hb,he,hl⟩

/-- For a block whose entries divide the proposed common multiple W,
equality fails exactly if a common prime can be removed. -/
private theorem lcm_full_iff {k W : ℕ} (hk : 0 < k) (hW : 0 < W) (x : Fin k → ℕ)
    (hx : ∀ i, x i ∣ W) :
    univ.lcm x = W ↔ ∀ p : ℕ, p.Prime → ¬ ∀ i, p * x i ∣ W := by
  constructor
  · intro he p hp hall
    have hpw : p ∣ W := (dvd_mul_right p _).trans (hall ⟨0,hk⟩)
    have hd : univ.lcm x ∣ W / p := by
      apply Finset.lcm_dvd
      intro i _
      apply Nat.dvd_of_mul_dvd_mul_left hp.pos
      rw [Nat.mul_div_cancel' hpw]
      exact hall i
    rw [he] at hd
    exact (Nat.not_le_of_gt (Nat.div_lt_self hW hp.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hW hpw) hp.pos) hd)
  · intro h
    have hL : univ.lcm x ∣ W := Finset.lcm_dvd (fun i _ => hx i)
    obtain ⟨d,hd⟩ := hL
    have h1 : d = 1 := by
      by_contra hne
      obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hne
      apply h p hp
      intro i
      exact (mul_dvd_mul hpd (dvd_lcm (mem_univ i))).trans (dvd_of_eq ((mul_comm _ _).trans hd.symm))
    rw [h1,mul_one] at hd
    exact hd.symm

/-- A prime whose removal is possible from every complementary product
must divide two different members of the block. -/
private theorem prime_short {p k r : ℕ} (hp : p.Prime) (hk : 0 < k)
    (h : ∀ i : Fin k, p ∣ ∏ j ∈ univ.erase i, (r + j.val)) : p ≤ k-1 := by
  obtain ⟨i,_,hi⟩ := hp.prime.exists_mem_finset_dvd (h ⟨0,hk⟩)
  obtain ⟨j,hj,hh⟩ := hp.prime.exists_mem_finset_dvd (h i)
  have hne : j.val ≠ i.val := fun hji => (mem_erase.mp hj).1 (Fin.ext hji)
  rcases lt_or_gt_of_ne hne with ht|ht
  · have hd := Nat.dvd_sub hi hh
    exact (Nat.le_of_dvd (show 0 < r+i.val-(r+j.val) by omega) hd).trans (by omega)
  · have hd := Nat.dvd_sub hh hi
    exact (Nat.le_of_dvd (show 0 < r+j.val-(r+i.val) by omega) hd).trans (by omega)

private lemma slotCap_dvd_W {k t : ℕ} (i : Fin k) :
    (i.val.factorial * (k-1-i.val).factorial) ∣ ∏ j ∈ univ.erase i, (t + j.val) := by
  classical
  let s1 : Finset (Fin k) := univ.filter (fun j : Fin k => j.val < i.val)
  let s2 : Finset (Fin k) := univ.filter (fun j : Fin k => i.val < j.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase i := by
    ext j
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq
      rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h
      have hne : j.val ≠ i.val := fun hv => h (Fin.ext hv)
      omega
  rw [← hunion, Finset.prod_union hdisj]
  apply mul_dvd_mul
  · have hprod1 : ∏ j ∈ s1, (t + j.val) = t.ascFactorial i.val := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : m < k then ⟨m, h⟩ else i)
      · intro m hm
        have hmi : m < i.val := Finset.mem_range.mp hm
        have hmk : m < k := hmi.trans i.isLt
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]
        exact hmi
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k := (Finset.mem_range.mp hm1).trans i.isLt
        have h2 : m2 < k := (Finset.mem_range.mp hm2).trans i.isLt
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        exact heq
      · intro j hj
        have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val, Finset.mem_range.mpr hji, ?_⟩
        simp [j.isLt]
      · intro m hm
        have hmk : m < k := (Finset.mem_range.mp hm).trans i.isLt
        simp [hmk]
    rw [hprod1]
    exact t.factorial_dvd_ascFactorial i.val
  · have hprod2 : ∏ j ∈ s2, (t + j.val) = (t + i.val + 1).ascFactorial (k - 1 - i.val) := by
      rw [Nat.ascFactorial_eq_prod_range]
      symm
      apply Finset.prod_nbij (fun m => if h : i.val + 1 + m < k then ⟨i.val + 1 + m, h⟩ else i)
      · intro m hm
        have hmr : m < k - 1 - i.val := Finset.mem_range.mp hm
        have hmk : i.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]
        omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : i.val + 1 + m1 < k := by have := Finset.mem_range.mp hm1; omega
        have h2 : i.val + 1 + m2 < k := by have := Finset.mem_range.mp hm2; omega
        simp only [dif_pos h1, dif_pos h2, Fin.mk.injEq] at heq
        omega
      · intro j hj
        have hij : i.val < j.val := (Finset.mem_filter.mp hj).2
        refine ⟨j.val - i.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : i.val + 1 + (j.val - i.val - 1) < k := by omega
        simp only [dif_pos hmk]
        ext; dsimp only; omega
      · intro m hm
        have hmk : i.val + 1 + m < k := by have := Finset.mem_range.mp hm; omega
        simp only [dif_pos hmk]
        omega
    rw [hprod2]
    exact (t + i.val + 1).factorial_dvd_ascFactorial (k - 1 - i.val)

private lemma factorization_le_of_sub_dvd {p a b d : ℕ} (hp : p.Prime)
    (hd : d ≠ 0) (hle : a.factorization p ≤ b.factorization p)
    (hsub : a + d = b ∨ b + d = a) : a.factorization p ≤ d.factorization p := by
  rw [← hp.pow_dvd_iff_le_factorization hd]
  have hpa : p ^ a.factorization p ∣ a := Nat.ordProj_dvd a p
  have hpb : p ^ a.factorization p ∣ b :=
    (Nat.pow_dvd_pow p hle).trans (Nat.ordProj_dvd b p)
  rcases hsub with h | h
  · exact (Nat.dvd_add_right hpa).mp (h ▸ hpb)
  · exact (Nat.dvd_add_right hpb).mp (h ▸ hpa)

private lemma factorization_W_le_slotCap {k t p : ℕ} (hp : p.Prime) (ht : 0 < t)
    (j : Fin k) (hmax : ∀ i : Fin k, (t + i.val).factorization p ≤ (t + j.val).factorization p) :
    (∏ i ∈ univ.erase j, (t + i.val)).factorization p ≤ ((j.val.factorial * (k-1-j.val).factorial)).factorization p := by
  classical
  have hnz : ∀ i ∈ univ.erase j, t + i.val ≠ 0 := fun i _ => by omega
  rw [Nat.factorization_prod hnz, Finsupp.finsetSum_apply]
  rw [Nat.factorization_mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _), Finsupp.add_apply]
  let s1 : Finset (Fin k) := univ.filter (fun i : Fin k => i.val < j.val)
  let s2 : Finset (Fin k) := univ.filter (fun i : Fin k => j.val < i.val)
  have hdisj : Disjoint s1 s2 := by
    rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
  have hunion : s1 ∪ s2 = univ.erase j := by
    ext i
    simp only [s1, s2, mem_union, mem_filter, mem_univ, true_and, mem_erase, and_true]
    constructor
    · intro h heq; rcases h with h | h <;> rw [heq] at h <;> omega
    · intro h; have hne : i.val ≠ j.val := fun hv => h (Fin.ext hv); omega
  rw [← hunion, Finset.sum_union hdisj]
  apply Nat.add_le_add
  · have hfac1 : j.val.factorial = ∏ i ∈ s1, (j.val - i.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val - 1 - m < k then ⟨j.val - 1 - m, h⟩ else j)
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [s1, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < j.val := Finset.mem_range.mp hm1
        have h2 : m2 < j.val := Finset.mem_range.mp hm2
        have hk1 : j.val - 1 - m1 < k := by omega
        have hk2 : j.val - 1 - m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
        refine ⟨j.val - 1 - i.val, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val - 1 - (j.val - 1 - i.val) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < j.val := Finset.mem_range.mp hm
        have hmk : j.val - 1 - m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac1, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hij : i.val < j.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inl (by omega))
  · have hfac2 : (k - 1 - j.val).factorial = ∏ i ∈ s2, (i.val - j.val) := by
      rw [Nat.factorial_eq_prod_range_add_one]
      apply Finset.prod_nbij (fun m => if h : j.val + 1 + m < k then ⟨j.val + 1 + m, h⟩ else j)
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [s2, mem_filter, mem_univ, true_and, dif_pos hmk]; omega
      · intro m1 hm1 m2 hm2 heq
        have h1 : m1 < k - 1 - j.val := Finset.mem_range.mp hm1
        have h2 : m2 < k - 1 - j.val := Finset.mem_range.mp hm2
        have hk1 : j.val + 1 + m1 < k := by omega
        have hk2 : j.val + 1 + m2 < k := by omega
        simp only [dif_pos hk1, dif_pos hk2, Fin.mk.injEq] at heq; omega
      · intro i hi
        have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
        refine ⟨i.val - j.val - 1, Finset.mem_range.mpr (by omega), ?_⟩
        have hmk : j.val + 1 + (i.val - j.val - 1) < k := by omega
        simp only [dif_pos hmk]; ext; dsimp only; omega
      · intro m hm
        have hm' : m < k - 1 - j.val := Finset.mem_range.mp hm
        have hmk : j.val + 1 + m < k := by omega
        simp only [dif_pos hmk]; omega
    rw [hfac2, Nat.factorization_prod (fun i hi => by have := (Finset.mem_filter.mp hi).2; omega),
      Finsupp.finsetSum_apply]
    apply Finset.sum_le_sum
    intro i hi
    have hji : j.val < i.val := (Finset.mem_filter.mp hi).2
    exact factorization_le_of_sub_dvd hp (by omega) (hmax i) (Or.inr (by omega))


theorem product_identity {k r : ℕ} (hr : 0 < r) (i : Fin k) :
    (r + i.val) * (∏ j ∈ univ.erase i, (r+j.val)) = k.factorial * ((r - 1) + k).choose k := by
  rw [Finset.mul_prod_erase _ (fun j : Fin k => r + j.val) (mem_univ i)]
  rw [Fin.prod_univ_eq_prod_range (fun j => r + j),
    ← Nat.ascFactorial_eq_prod_range, ← Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.sub_add_cancel hr]

private lemma two_multiples {k r q : ℕ} {i j : Fin k} (hij : i ≠ j)
    (hi : q ∣ r + i.val) (hj : q ∣ r + j.val) :
    ∃ s : ℕ, 0 < s ∧ s + q ≤ k ∧ q ∣ r + s - 1 := by
  have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
  rcases lt_or_gt_of_ne hne with h|h
  · have hq := Nat.le_of_dvd (show 0 < r + j.val - (r + i.val) by omega) (Nat.dvd_sub hj hi)
    exact ⟨i.val + 1, by omega, by omega, by rw [show r + (i.val + 1) - 1 = r + i.val by omega]; exact hi⟩
  · have hq := Nat.le_of_dvd (show 0 < r + i.val - (r + j.val) by omega) (Nat.dvd_sub hi hj)
    exact ⟨j.val + 1, by omega, by omega, by rw [show r + (j.val + 1) - 1 = r + j.val by omega]; exact hj⟩

private lemma carry {n k s q : ℕ} (hs : 0 < s) (ht : s + q ≤ k)
    (hd : q ∣ n + s) (hq : k < 2*q) : q ≤ k % q + n % q := by
  have h : q ≤ n % q + s := by
    by_contra! h'
    have e := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, Nat.mod_eq_of_lt (show s < q by omega), Nat.mod_eq_of_lt h'] at e
    omega
  rw [Nat.mod_eq_sub_mod (show q ≤ k by omega),
    Nat.mod_eq_of_lt (show k - q < q by omega)]
  omega

private lemma carry_factor {r k s p e : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hs : 0 < s) (ht : s + p^e ≤ k) (hd : p^e ∣ r + s - 1)
    (hq : k < 2*p^e) :
    0 < (((r-1)+k).choose k).factorization p := by
  have he : 0 < e := by
    by_contra! h
    rw [show e = 0 by omega, pow_zero] at ht hq
    omega
  have hde : p^e ∣ (r - 1) + s := by rw [show r - 1 + s = r + s - 1 by omega]; exact hd
  let b := Nat.log p (r - 1 + k) + e + 1
  rw [Nat.factorization_choose' hp (show Nat.log p (r - 1 + k) < b by dsimp [b]; omega)]
  apply Finset.card_pos.mpr
  exact ⟨e, mem_filter.mpr ⟨mem_Ico.mpr ⟨he, by dsimp [b]; omega⟩, carry hs ht hde hq⟩⟩

/-- If h*d divides the factorial for every h up to half the length,
then every prime below k occurs to sufficient order in the complement. -/
theorem short_bound {k d r p : ℕ} {i : Fin k} (hr : 0 < r) (h : ∀ p : ℕ, p.Prime → p < k →
      ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial)
    (hp : p.Prime) (hlt : p < k) :
    d.factorization p ≤ ((∏ j ∈ univ.erase i, (r+j.val))).factorization p := by
  obtain ⟨j,hji,hmax⟩ := h p hp hlt
  let e := (r + i.val).factorization p
  have hi : p^e ∣ r + i.val := Nat.ordProj_dvd _ _
  have hj : p^e ∣ r + j.val := (Nat.pow_dvd_pow p hmax).trans (Nat.ordProj_dvd _ _)
  obtain ⟨s,hs,ht,hd⟩ := two_multiples hji hj hi
  have lower (a : ℕ) (ha : p^a ≤ k/2) :
      a + d.factorization p ≤ k.factorial.factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _), pow_add]
    exact (mul_dvd_mul (dvd_refl _) (Nat.ordProj_dvd _ _)).trans
      (hD _ (pow_pos hp.pos _) ha)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  have heq : e + ((∏ j ∈ univ.erase i, (r+j.val))).factorization p =
      k.factorial.factorization p + (((r-1)+k).choose k).factorization p := by
    have eq := congrArg (fun a : ℕ => a.factorization p) (product_identity hr i)
    change ((r + i.val) * (∏ j ∈ univ.erase i, (r+j.val))).factorization p = (k.factorial * ((r-1+k).choose k)).factorization p at eq
    rw [Nat.factorization_mul (by omega) hco.ne', Nat.factorization_mul
      (Nat.factorial_ne_zero _) (Nat.choose_pos (by omega)).ne', Finsupp.add_apply,
      Finsupp.add_apply] at eq
    exact eq
  by_cases hb : p^e ≤ k/2
  · have := lower e hb
    omega
  have hc := carry_factor hp hr hs ht hd (by omega)
  have h1 : 0 < e := by
    by_contra! he
    rw [show e = 0 by omega, pow_zero] at ht hb
    omega
  have h2 : p^(e-1) ≤ k/2 := by
    have hmul := Nat.mul_le_mul_left (p^(e-1)) hp.two_le
    rw [← pow_succ, Nat.sub_add_cancel h1] at hmul
    omega
  have := lower _ h2
  omega

/-- The criterion suffices at every free site in every positive block. -/
theorem universal_of_multiples {k d : ℕ} (hm : d ∣ (k-1).factorial)
    (hD : ∀ h : ℕ, 0 < h → h ≤ k/2 → h * d ∣ k.factorial) :
    ∀ r : ℕ, 0 < r → ∀ i : Fin k,
      (∀ p : ℕ, p.Prime → p < k →
        ∃ j : Fin k, j ≠ i ∧ (r+i.val).factorization p ≤ (r+j.val).factorization p) →
      d ∣ (∏ j ∈ univ.erase i, (r+j.val)) := by
  intro r hr i hi
  have hd : 0 < d := Nat.pos_of_dvd_of_pos hm (Nat.factorial_pos _)
  have hco : 0 < (∏ j ∈ univ.erase i, (r+j.val)) := Finset.prod_pos (fun _ _ => by omega)
  rw [← Nat.factorization_le_iff_dvd hd.ne' hco.ne']
  intro p
  by_cases hp : p.Prime
  · by_cases hlt : p < k
    · exact short_bound hr hi hD hp hlt
    have hle := (Nat.factorization_le_iff_dvd hd.ne' (Nat.factorial_ne_zero _)).mpr hm p
    have hzero : (k - 1).factorial.factorization p = 0 :=
      Nat.factorization_factorial_eq_zero_of_lt (by have := hp.pos; omega)
    exact hle.trans (hzero.le.trans (Nat.zero_le _))
  · exact (Nat.factorization_eq_zero_of_not_prime d hp).le.trans (Nat.zero_le _)

private lemma half_dvd (k : ℕ) : (Icc 1 (k/2)).lcm (id : ℕ → ℕ) ∣ k.factorial := by
  apply Finset.lcm_dvd
  intro h hh
  obtain ⟨ha,hb⟩ := mem_Icc.mp hh
  exact Nat.dvd_factorial (m := h) ha (by omega)

/-- The lower envelope for free complementary products. -/
theorem free_divisor {r k : ℕ} (hr : 0 < r) (i : Fin k)
    (h : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
         (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    Nat.gcd (k-1).factorial (k.factorial / (Icc 1 (k/2)).lcm id) ∣
      (∏ j ∈ univ.erase i, (r+j.val)) := by
  refine universal_of_multiples (Nat.gcd_dvd_left _ _) ?_ r hr i h
  intro x hx hy
  have hv : x ∣ (Icc 1 (k/2)).lcm (id : ℕ → ℕ) :=
    Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hx,hy⟩)
  exact (mul_dvd_mul hv (dvd_refl _)).trans
    ((Nat.dvd_div_iff_mul_dvd (half_dvd k)).mp (Nat.gcd_dvd_right _ _))

/-- A certificate at one maximizing site per short prime suffices. -/
theorem lift_coefficients {k r : ℕ} (hk : 0 < k) (hr : 0 < r) (a : Fin k → ℕ)
    (hd : ∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val))
    (hm : ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) :
    univ.lcm (fun i : Fin k => a i * (r + i.val)) = ∏ j : Fin k, (r + j.val) := by
  have divide (i : Fin k) (w : ℕ) :
      w * (r + i.val) ∣ ∏ j : Fin k, (r + j.val) ↔
        w ∣ ∏ j ∈ univ.erase i, (r + j.val) := by
    rw [← prod_erase_mul _ (fun j : Fin k => r + j.val) (mem_univ i)]
    exact Nat.mul_dvd_mul_iff_right (Nat.add_pos_left hr _)
  have hdv (i : Fin k) : a i * (r + i.val) ∣ ∏ j : Fin k, (r + j.val) :=
    (divide i _).mpr (hd i).2
  have hpos : 0 < ∏ j : Fin k, (r + j.val) := prod_pos (fun _ _ => Nat.add_pos_left hr _)
  refine (lcm_full_iff hk hpos _ hdv).mpr ?_
  intro p hp bad
  have hbad (i : Fin k) : p * a i ∣ ∏ j ∈ univ.erase i, (r + j.val) :=
    (divide i _).mp (by rw [mul_assoc]; exact bad i)
  have hpk := prime_short hp hk fun i => (dvd_mul_right _ _).trans (hbad i)
  obtain ⟨j,hmax,hcap⟩ := hm p hp (by omega)
  have hW_le := factorization_W_le_slotCap hp hr j hmax
  have ha := (hd j).1.ne'
  have hpa := (hp.pow_dvd_iff_le_factorization ha).mp hcap
  have hw : ∏ i ∈ univ.erase j, (r+i.val) ≠ 0 :=
    (prod_pos (fun _ _ => Nat.add_pos_left hr _)).ne'
  have hfac := (Nat.factorization_le_iff_dvd (mul_ne_zero hp.ne_zero ha) hw).mpr (hbad j) p
  rw [Nat.factorization_mul hp.ne_zero ha, Finsupp.add_apply, hp.factorization_self] at hfac
  omega

private lemma top_power {k r p : ℕ} (hr : 0 < r) (hp : p.Prime) (hk : 0 < k) (j : Fin k)
    (hmax : ∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) :
    p ^ Nat.log p k ∣ r + j.val := by
  let q := p ^ Nat.log p k
  have hq : 0 < q := pow_pos hp.pos _
  have hle : q ≤ k := Nat.pow_log_le_self p hk.ne'
  let i : Fin k := ⟨q - 1 - (r-1) % q, by have := Nat.mod_lt (r-1) hq; omega⟩
  have hz : q ∣ r + i.val := by
    apply Nat.dvd_of_mod_eq_zero
    have he : r + i.val = (r-1) + (i.val+1) := by omega
    rw [he, Nat.add_mod, Nat.add_mod_mod]
    have hh : (r-1) % q + (i.val+1) = q := by
      dsimp [i]
      have := Nat.mod_lt (r-1) hq
      omega
    rw [hh, Nat.mod_self]
  exact (hp.pow_dvd_iff_le_factorization (by omega)).mpr
    (((hp.pow_dvd_iff_le_factorization (by omega)).mp hz).trans (hmax i))

private lemma recover_start {n Z S R P : ℕ} (hs : 0 < S) (hz : Z < n)
    (he : n ≡ S * R + Z [MOD S * P]) :
    ∃ r : ℕ, 0 < r ∧ r ≡ R [MOD P] ∧ S*r + Z = n := by
  have hzero : n - Z ≡ S * R [MOD S * P] :=
    Nat.ModEq.add_right_cancel' Z (by rw [Nat.sub_add_cancel hz.le]; exact he)
  have hd : S ∣ n - Z := ((hzero.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_right _ _))
  obtain ⟨r,hr⟩ := hd
  rw [hr] at hzero
  refine ⟨r, ?_, Nat.ModEq.mul_left_cancel' hs.ne' hzero, ?_⟩
  · by_contra! h
    rw [show r = 0 by omega, mul_zero] at hr
    omega
  · rw [← hr, Nat.sub_add_cancel hz.le]

/-- Previously covered lengths, including the least endpoint. -/
def H1 : Prop := ∀ k : ℕ, 3 ≤ k → k ≤ 9 →
    ∃ N : ℕ, 0 < N ∧ N ≤ 2^k-2 ∧ ∀ n : ℕ, sumWithLcm k n ↔ N ≤ n

/-- The next two lengths, both handled by grid certificates. -/
def H2 : Prop := ∀ k n : ℕ, 10 ≤ k → k ≤ 11 → k.factorial ≤ n → sumWithLcm k n

/-- Finite mask covers. A row works at every starting point r ≡ R mod P.
Here T is the common period, the sum of the multipliers is the slope. -/
def H3 : Prop := ∀ k : ℕ, 12 ≤ k → k ≤ 22 →
    let A := fun i : Fin k => i.val.factorial * (k-1-i.val).factorial
    ∃ T : ℕ, 0 < T ∧ ∀ z : ℕ, z < T →
      ∃ P R : ℕ, ∃ a : Fin k → ℕ, 0 < P ∧ R < P ∧
        (∀ i, 0 < a i ∧ a i ∣ A i) ∧
        (∀ p : ℕ, p.Prime → p < k → ∀ i : Fin k,
          Nat.gcd P (p ^ Nat.log p k) ∣ R + i.val →
          p ^ (A i).factorization p ∣ a i) ∧
        (∑ i, a i) ≤ (k-1).factorial ∧ (∑ i, a i) * P ∣ T ∧
        z ≡ (∑ i, a i) * R + (∑ i, a i * i.val) [MOD (∑ i, a i) * P]

/-- A bounded two-moment realization task. In the middle range a free
slot can use the fixed common divisor. The large range may use larger
divisors of the actual complementary product. -/
def H4 : Prop := ∀ k : ℕ, 23 ≤ k →
    let M := (k-1).factorial
    let L := (Icc 1 M).lcm id
    let A := fun i : Fin k => i.val.factorial * (k-1-i.val).factorial
    let G := Nat.gcd M (k.factorial / (Icc 1 (k/2)).lcm id)
    ∀ n : ℕ, k.factorial ≤ n →
    n < k.factorial + L * (L * (Icc 1 (k-1)).lcm id) →
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i ∧ (a i ∣ A i ∨
        (a i ∣ Nat.lcm G (A i) ∧
          ∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k, j ≠ i ∧
            (r+i.val).factorization p ≤ (r+j.val).factorization p) ∨
        (50 ≤ k ∧ a i ∣ Nat.gcd M (∏ j ∈ univ.erase i, (r+j.val))))) ∧
      (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
        (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
        p ^ (A j).factorization p ∣ a j) ∧
      (∑ i, a i) ≤ M ∧
      (∑ i, a i) * r + (∑ i, a i * i.val) = n

theorem residue_moments (k n : ℕ) (hk : 12 ≤ k) (hk' : k ≤ 22) (hn : k.factorial ≤ n)
    (h : H3) :
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
    (∀ i, 0 < a i ∧ a i ∣ ∏ j ∈ univ.erase i, (r+j.val)) ∧
    (∀ p : ℕ, p.Prime → p < k → ∃ j : Fin k,
      (∀ i : Fin k, (r+i.val).factorization p ≤ (r+j.val).factorization p) ∧
      p ^ (j.val.factorial * (k-1-j.val).factorial).factorization p ∣ a j) ∧
    (∑ i, a i) ≤ (k-1).factorial ∧
    (∑ i, a i) * r + (∑ i, a i * i.val) = n := by
  obtain ⟨T,ht,all⟩ := h k hk hk'
  obtain ⟨P,R,a,_,_,ha,mask,hm,hd,he⟩ := all (n%T) (Nat.mod_lt n ht)
  let S := ∑ i, a i
  let Z := ∑ i, a i * i.val
  have hs : 0 < S := (ha ⟨0,by omega⟩).1.trans_le
    (single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ _))
  have hz : Z < n := by
    calc
      Z ≤ S * (k-1) := by
        unfold S Z
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum (fun i _ => Nat.mul_le_mul_left _ (by omega))
      _ < S * k := Nat.mul_lt_mul_of_pos_left (by omega) hs
      _ ≤ (k-1).factorial * k := Nat.mul_le_mul_right _ hm
      _ = k.factorial := by rw [mul_comm, Nat.mul_factorial_pred (by omega)]
      _ ≤ n := hn
  obtain ⟨r,hr,heq,hz'⟩ := recover_start hs hz (((Nat.mod_modEq n T).symm.of_dvd hd).trans he)
  refine ⟨r,hr,a,fun i => ⟨(ha i).1, (ha i).2.trans (slotCap_dvd_W i)⟩,?_,hm,hz'⟩
  intro p hp hpk
  have hne : (univ : Finset (Fin k)).Nonempty := ⟨⟨0,by omega⟩, mem_univ _⟩
  obtain ⟨j,_,hj⟩ := exists_max_image univ (fun i : Fin k => (r+i.val).factorization p) hne
  have mx (i : Fin k) : (r+i.val).factorization p ≤ (r+j.val).factorization p :=
    hj i (mem_univ i)
  refine ⟨j,mx,mask p hp hpk j ?_⟩
  exact ((heq.add_right j.val).dvd_iff (Nat.gcd_dvd_left _ _)).mp
    ((Nat.gcd_dvd_right _ _).trans (top_power hr hp (by omega) j mx))

theorem tail_from_moments (h3 : H3) (h4 : H4) (k : ℕ) (hk : 12 ≤ k)
    (n : ℕ) (hn : k.factorial ≤ n) :
    ∃ r : ℕ, 0 < r ∧ ∃ a : Fin k → ℕ,
      (∀ i, 0 < a i) ∧ (∑ i, a i) ≤ (k-1).factorial ∧
      (∑ i, a i*(r+i.val)) = n ∧
      univ.lcm (fun i => a i*(r+i.val)) = ∏ i : Fin k, (r+i.val) := by
  by_cases h1 : k ≤ 22
  · obtain ⟨r,hr,a,ha,hm,hs,hz⟩ := residue_moments k n hk h1 hn h3
    refine ⟨r,hr,a,fun i => (ha i).1,hs,?_,lift_coefficients (by omega) hr a ha hm⟩
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact hz
  let M := (k-1).factorial
  let L := (Icc 1 M).lcm id
  refine lift_window k k.factorial M L L (period_pos _) (period_pos _) ?_ n hn
  intro u hu htop
  obtain ⟨r,hr,a,ha,hm,hs,hz⟩ := h4 k (by omega) u hu htop
  have sub (i : Fin k) : a i ≤ ∑ j, a j :=
    single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (mem_univ i)
  have pos : 0 < ∑ j, a j := (ha ⟨0, by omega⟩).1.trans_le (sub _)
  refine ⟨r,hr,a, fun i =>
    ⟨(ha i).1,period_dvd (ha i).1 ((sub i).trans hs)⟩,
    period_dvd pos hs,hs,?_,lift_coefficients (by omega) hr a ?_ hm⟩
  · simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    exact hz
  intro i
  refine ⟨(ha i).1,?_⟩
  rcases (ha i).2 with d|⟨d,f⟩|⟨_,d⟩
  · exact d.trans (slotCap_dvd_W i)
  · exact d.trans (Nat.lcm_dvd (free_divisor hr i f) (slotCap_dvd_W i))
  · exact d.trans (Nat.gcd_dvd_right _ _)

theorem main : H1 → H2 → H3 → H4 → OMA.S_mo_507228_c2.Question := by
  intro small grids rows larger k hk
  by_cases hsmall : k ≤ 9
  · obtain ⟨N,hN,ht,hn⟩ := small k hk hsmall
    exact ⟨fun n h => (hn n).mpr (ht.trans h),N,hN,hn⟩
  let N := k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)
  have positive : 0 < N := by dsimp [N]; omega
  have fill (n : ℕ) (hn : N ≤ n) : sumWithLcm k n := by
    by_cases low : n ≤ k.factorial
    · apply factorial_band k n hn
      apply low.trans
      have h := single_le_sum (f := fun i : ℕ => k.factorial / i.factorial)
        (fun _ _ => Nat.zero_le _) (mem_range.mpr (show 0 < k by omega))
      simpa using h
    by_cases hgrid : k ≤ 11
    · exact grids k n (by omega) hgrid (by omega)
    obtain ⟨r,hr,a,h,_,he,hl⟩ :=
      tail_from_moments rows larger k (by omega) n (by omega)
    exact ⟨r,hr,fun i => a i*(r+i.val),
      fun i => Nat.mul_pos (h i) (Nat.add_pos_left hr _),he,hl⟩
  exact ⟨fun n h => fill n ((minimum_le_threshold k hk).trans h), N,positive,
    fun n => ⟨fun h => lower_bound h,fill n⟩⟩

end OMA.R_mo_507228_c2_R2

#print axioms OMA.R_mo_507228_c2_R2.main
