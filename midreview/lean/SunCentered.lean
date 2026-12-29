import SunMidCircle

/-!
# Paying the prime owners while controlling the centered moment

The center is (k−1)/2. Both inequalities are kept integral by doubling
the moment, and the actual integer endpoint h determines its weight.
-/

namespace SunMiddle
open SunTotals SunStart Finset
set_option maxHeartbeats 1200000

def deviation (K i : ℕ) : ℕ := (2*i-K)+(K-2*i)

private theorem weightBudget {α : Type*} {M C K : ℕ} (s : Finset α)
    (f g : α → ℕ) (hm : 0 < M) (all : (∏ i ∈ s, f i) ∣ M)
    (bounded : ∀ i ∈ s, g i ≤ K) (cost : ∀ i ∈ s, g i * f i ≤ C) :
    ∑ i ∈ s, g i * f i ≤ C + K*(s.card * Nat.sqrt M) := by
  classical
  rcases s.eq_empty_or_nonempty with e|ne
  · simp [e]
  obtain ⟨j,hj,h⟩ := Finset.exists_max_image s f ne
  have each (i) (hi : i ∈ s.erase j) : g i * f i ≤ K*Nat.sqrt M := by
    obtain ⟨e,mem⟩ := Finset.mem_erase.mp hi
    apply Nat.mul_le_mul (bounded i mem)
    apply Nat.le_sqrt.mpr
    refine (Nat.mul_le_mul_left (f i) (h i mem)).trans (Nat.le_of_dvd hm ?_)
    have sub : ({i,j} : Finset α) ⊆ s := by
      intro t ht
      simp only [mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact mem
      · exact hj
    have d := (Finset.prod_dvd_prod_of_subset _ _ f sub).trans all
    simpa [Finset.prod_insert,e] using d
  rw [← Finset.add_sum_erase _ (fun i => g i * f i) hj]
  apply Nat.add_le_add (cost j hj)
  calc
    _ ≤ ∑ _i ∈ s.erase j, K*Nat.sqrt M := Finset.sum_le_sum each
    _ = (s.erase j).card * (K*Nat.sqrt M) := by simp
    _ ≤ s.card * (K*Nat.sqrt M) :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (erase_subset _ _))
    _ = _ := by ring

theorem rows_moment {k : ℕ} (J : ℕ → Fin k) :
    moment (rows J) = ∑ i ∈ owners J, i.val*payment J i := by
  have e (is : List (Fin k)) :
      moment (is.map (fun i => (i.val,payment J i))) =
        (is.map (fun i => i.val*payment J i)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,moment,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)

def Centered (K M Z : ℕ) (rs : List Row) : Prop :=
  mass rs ≤ M ∧ 2*moment rs ≤ K*mass rs+Z ∧ K*mass rs ≤ 2*moment rs+Z

theorem centeredOfWeights {k C Z : ℕ} {J : ℕ → Fin k}
    (m : mass (rows J) ≤ C)
    (cost : ∑ i ∈ owners J, deviation (k-1) i.val * payment J i ≤ Z) :
    Centered (k-1) C Z (rows J) := by
  refine ⟨m,?_,?_⟩
  · apply le_trans _ (Nat.add_le_add_left cost _)
    rw [rows_mass,rows_moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : 2*i.val ≤ (k-1)+deviation (k-1) i.val := by unfold deviation; omega
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h
  · apply le_trans _ (Nat.add_le_add_left cost _)
    rw [rows_mass,rows_moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : k-1 ≤ 2*i.val+deviation (k-1) i.val := by unfold deviation; omega
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h

def peak (k h : ℕ) := h.factorial * (k-1-h).factorial

def oddPart (k : ℕ) := (k-1).factorial / 2^((k-1).factorial.factorization 2)

def incidental (k : ℕ) := k.primeCounting' * Nat.sqrt (k-1).factorial

def ownerMass (k h : ℕ) := max (peak k h) (oddPart k) + incidental k

def ownerMoment (k h : ℕ) :=
  max ((k-1-2*h)*peak k h) ((k-1)*oddPart k) + (k-1)*incidental k

theorem centered {k h : ℕ} (J : ℕ → Fin k)
    (lo : h ≤ (J 2).val) (hi : h ≤ k-1-(J 2).val) :
    Centered (k-1) (ownerMass k h) (ownerMoment k h) (rows J) := by
  let g := fun i : Fin k => deviation (k-1) i.val
  have bounded (i : Fin k) (_ : i ∈ owners J) : g i ≤ k-1 := by
    unfold g deviation
    omega
  have cost (i : Fin k) (hi' : i ∈ owners J) :
      g i * payment J i ≤ max ((k-1-2*h)*peak k h) ((k-1)*oddPart k) := by
    by_cases e : J 2 = i
    · subst i
      apply le_trans _ (le_max_left _ _)
      apply Nat.mul_le_mul (by unfold g deviation;omega)
      exact (Nat.le_of_dvd (cap_pos _) (pay_cap _ _)).trans (opposite_bound lo (by omega))
    · apply le_trans _ (le_max_right _ _)
      exact Nat.mul_le_mul (bounded i hi') (pay_small J e)
  apply centeredOfWeights (cost_exact J lo hi)
  have bill := weightBudget (owners J) (payment J) g (Nat.factorial_pos _)
    (pay_product J) bounded cost
  exact bill.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (owner_exact J))) _)

/-- Prime-owner initialization for lengths 33 through 49, uniform in n. -/
theorem initialOwners {k w s h n : ℕ} (hk : 33 ≤ k) (hn : k.factorial ≤ n)
    (hw : 1 ≤ w) (ps : 0 < s) (div : (Finset.Icc 1 w).lcm id ∣ s)
    (lim : s ≤ (k-1).factorial)
    (window : (w+1)*(2*h)+64 < (w+1)*k) (unique : k-1-h < 32) :
    ∃ q r : ℕ, ∃ fixed : List Row, 1 ≤ q ∧ q ≤ w ∧ 0 < r ∧
      (2*r+(k-1)-1)*(s/q) ≤ 2*n ∧ 2*n ≤ (2*r+(k-1)+1)*(s/q) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧
      fixed.length ≤ k.primeCounting' ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      Centered (k-1) (ownerMass k h) (ownerMoment k h) fixed := by
  obtain ⟨q,r,J,ql,qu,hr,mx,lo,hi,left,right⟩ := position hk hn hw ps div lim window unique
  refine ⟨q,r,rows J,ql,qu,hr,left,right,distinct J,all_lt J,?_,fixed_goods J,
    protected_rows mx,centered J lo hi⟩
  rw [rows,List.length_map,Finset.length_toList]
  exact owner_exact J

#print axioms SunMiddle.centered
#print axioms SunMiddle.initialOwners
end SunMiddle
