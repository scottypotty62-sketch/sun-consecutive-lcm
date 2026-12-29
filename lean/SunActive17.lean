import SunFree17
import SunPrices

/-!
# Keeping only the five active primes at length 17

The full owner payment map is retained for the upper estimates. The
sublist actually paid contains just the sites charged for primes other than 13.
Lower estimates use the charges of primes forced to the new anchor.
-/

namespace SunAdjust17
open Finset SunAdjust SunStart SunMiddle SunTotals SunRelax SunBlock
set_option maxHeartbeats 1800000

def active {k : ℕ} (J : ℕ → Fin k) : Finset (Fin k) :=
  (k.primesBelow.erase 13).image J

noncomputable def fixed {k : ℕ} (J : ℕ → Fin k) : List Row :=
  (active J).toList.map fun i => (i.val, payment J i)

theorem part {k : ℕ} (J : ℕ → Fin k) : active J ⊆ owners J := by
  apply Finset.image_mono
  exact Finset.erase_subset _ _

theorem count17 (J : ℕ → Fin 17) : (active J).card ≤ 5 :=
  Finset.card_image_le.trans (by decide +kernel : ((17:ℕ).primesBelow.erase 13).card ≤ 5)

theorem distinct {k : ℕ} (J : ℕ → Fin k) : ((fixed J).map Prod.fst).Nodup := by
  simp only [fixed, List.map_map,Function.comp_def]
  exact (active J).nodup_toList.map Fin.val_injective

theorem all_lt {k : ℕ} (J : ℕ → Fin k) : ∀ x ∈ fixed J, x.1 < k := by
  intro x hx
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact i.isLt

theorem fixed_goods {k : ℕ} (J : ℕ → Fin k) (i : Fin k) (x : ℕ)
    (h : (i.val,x) ∈ fixed J) : 0 < x ∧ x ∣ SunBlock.cap i := by
  obtain ⟨j,_,e⟩ := List.mem_map.mp h
  obtain ⟨eq,ex⟩ := Prod.mk.inj e
  have ji : j = i := Fin.ext eq
  subst j
  subst x
  exact ⟨pay_pos J i,pay_cap J i⟩

theorem protected_fixed {k r : ℕ} {J : ℕ → Fin k} (mx : Maxima r J) :
    SunRelax.Protected17 k r (fixed J) := by
  intro p hp lt ne
  have mem : J p ∈ active J := mem_image_of_mem J (mem_erase.mpr ⟨ne,Nat.mem_primesBelow.mpr ⟨lt,hp⟩⟩)
  exact ⟨J p,mx p,payment J (J p),List.mem_map.mpr
    ⟨J p,Finset.mem_toList.mpr mem,rfl⟩,pay_max J hp (by omega)⟩

theorem fixed_mass {k : ℕ} (J : ℕ → Fin k) :
    SunTotals.mass (fixed J) = ∑ i ∈ active J, payment J i := by
  have e (is : List (Fin k)) :
      SunTotals.mass (is.map (fun i => (i.val,payment J i))) = (is.map (payment J)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,SunTotals.mass,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)

theorem fixed_moment {k : ℕ} (J : ℕ → Fin k) :
    moment (fixed J) = ∑ i ∈ active J, i.val*payment J i := by
  have e (is : List (Fin k)) :
      moment (is.map (fun i => (i.val,payment J i))) =
        (is.map (fun i => i.val*payment J i)).sum := by
    induction is with
    | nil => rfl
    | cons a as ih => simp only [List.map_cons,moment,List.sum_cons,ih]
  exact (e _).trans (Finset.sum_map_toList _ _)


theorem centeredOfWeights {k C Z : ℕ} {J : ℕ → Fin k}
    (m : mass (fixed J) ≤ C)
    (cost : ∑ i ∈ active J, deviation (k-1) i.val * payment J i ≤ Z) :
    Centered (k-1) C Z (fixed J) := by
  refine ⟨m,?_,?_⟩
  · apply le_trans _ (Nat.add_le_add_left cost _)
    rw [fixed_mass,fixed_moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : 2*i.val ≤ (k-1)+deviation (k-1) i.val := by unfold deviation; omega
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h
  · apply le_trans _ (Nat.add_le_add_left cost _)
    rw [fixed_mass,fixed_moment,mul_sum,mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have h : k-1 ≤ 2*i.val+deviation (k-1) i.val := by unfold deviation; omega
    rw [← Nat.mul_assoc,← Nat.add_mul]
    exact Nat.mul_le_mul_right _ h

theorem upper {k P u v c M : ℕ} {J : ℕ → Fin k}
    {i : Fin k} (peak : Peak J i) (price : payment J i ≤ c)
    (bound : k.primeCounting' ≤ P)
    (pos : 0 < M) (total : ∏ j ∈ owners J, payment J j ∣ M)
    (sq : M < (u+1)*(u+1)) (cube : M ≤ v*v*v) :
    Centered (k-1) (c+(u+P*v)) (deviation (k-1) i.val*c+(k-1)*(u+P*v)) (fixed J) := by
  have budget := (rest (payment J) pos total sq cube
    peak.1 peak.2).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ ((owner_exact J).trans bound)) u)
  apply centeredOfWeights
  · rw [fixed_mass]
    apply (sum_le_sum_of_subset (f:=payment J) (part J)).trans
    rw [← add_sum_erase _ _ peak.1]
    exact Nat.add_le_add price budget
  · apply (sum_le_sum_of_subset (f:=fun t => deviation (k-1) t.val * payment J t) (part J)).trans
    rw [← add_sum_erase _ _ peak.1]
    refine Nat.add_le_add (Nat.mul_le_mul_left _ price) (le_trans ?_ (Nat.mul_le_mul_left _ budget))
    rw [mul_sum]
    exact sum_le_sum fun j _ => Nat.mul_le_mul_right _ (by unfold deviation;omega)

theorem absent {J : ℕ → Fin 17} {r : ℕ} (hr : 0 < r) (avoid : Sun17Criterion.Safe r)
    (mx : Maxima r J) (i : Fin 17) : ¬ 13 ∣ payment J i := by
  intro d
  have p13 : Nat.Prime 13 := by decide
  obtain ⟨p,hp,dv⟩ := p13.prime.exists_mem_finset_dvd d
  obtain ⟨prime,own⟩ := mem_filter.mp hp
  have eq : 13 = p := ((Nat.dvd_prime (Nat.prime_of_mem_primesBelow prime)).mp
    (p13.dvd_of_dvd_pow dv)).resolve_left p13.ne_one
  subst p
  have hit : 13 ∣ r+i.val := by
    rw [← own]
    exact gets_power (a:=1) hr p13 mx (by decide)
  have notCap : ∀ t : Fin 17, 4 ≤ t.val → t.val < 13 → ¬13 ∣ cap t := by decide +kernel
  have loc := Sun17Criterion.unique avoid i.isLt hit
  unfold Sun17Criterion.Safe at avoid
  exact notCap i (by omega) (by omega) (d.trans (pay_cap J i))

theorem price17 {k y w : ℕ} {J : ℕ → Fin k} {i : Fin k} {xs : List Cell}
    (no : ¬13 ∣ payment J i) (state : State k y xs) (bound : (k-1).factorial < 2^w)
    {f : Cell → Bool} (adm : ∀ x ∈ xs, x.p.Prime → x.p ≠ 13 → J x.p = i → f x = true) :
    payment J i ≤ bill k i.val w xs f := by
  let u := ((xs.filter f).map Cell.p).prod
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left (u^w) (cap_pos i))
  apply Nat.dvd_gcd (pay_cap J i)
  by_cases z : u^w = 0
  · rw [z]
    exact dvd_zero _
  apply (Nat.factorization_le_iff_dvd (pay_pos J i).ne' z).mp
  intro p
  by_cases pr : p.Prime
  · by_cases d : p ∣ payment J i
    · obtain ⟨q,hq,dq⟩ := pr.prime.exists_mem_finset_dvd d
      obtain ⟨qprime,own⟩ := mem_filter.mp hq
      have eq : p = q := ((Nat.dvd_prime (Nat.prime_of_mem_primesBelow qprime)).mp
        (pr.dvd_of_dvd_pow dq)).resolve_left pr.ne_one
      subst q
      obtain ⟨x,hx,ex⟩ := state.2 p qprime
      have pn : p ≠ 13 := fun e => no (by rw [← e];exact d)
      have ok := adm x hx (by rwa [ex]) (by rwa [ex]) (by rwa [ex])
      have dp : p ∣ u := List.dvd_prod (List.mem_map.mpr
        ⟨x,List.mem_filter.mpr ⟨hx,ok⟩,ex⟩)
      have cap : p ^ (payment J i).factorization p ≤ (k-1).factorial := by
        apply Nat.le_of_dvd (Nat.factorial_pos _)
        exact (Nat.ordProj_dvd _ _).trans ((pay_cap J i).trans (cap_budget i))
      have lt : (payment J i).factorization p ≤ w := by
        by_contra! gt
        exact bound.not_ge (((Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) gt.le).trans
          (Nat.pow_le_pow_left pr.two_le _)).trans cap)
      exact (pr.pow_dvd_iff_le_factorization z).mp
        ((Nat.pow_dvd_pow p lt).trans (pow_dvd_pow_of_dvd dp w))
    · have hz : (payment J i).factorization p = 0 := by
        by_contra ne
        have one := (pr.pow_dvd_iff_le_factorization (pay_pos J i).ne').mpr
          (show 1 ≤ (payment J i).factorization p from Nat.pos_of_ne_zero ne)
        rw [pow_one] at one
        exact d one
      simp [hz]
  · simp [Nat.factorization_eq_zero_of_not_prime _ pr]


theorem cheaper {J : ℕ → Fin 17} {r : ℕ} (hr : 0 < r) (avoid : Sun17Criterion.Safe r)
    (mx : Maxima r J) :
    ∏ i ∈ owners J, payment J i ∣ 1609445376000 := by
  have p13 : Nat.Prime 13 := by decide
  have no : ¬13 ∣ ∏ i ∈ owners J, payment J i := by
    intro d
    obtain ⟨i,_,hi⟩ := p13.prime.exists_mem_finset_dvd d
    exact absent hr avoid mx i hi
  have co := (p13.coprime_iff_not_dvd.mpr no).symm
  apply co.dvd_of_dvd_mul_left
  exact (pay_product J).trans (by decide +kernel : (17-1).factorial ∣ 13 * 1609445376000)

end SunAdjust17
#print axioms SunAdjust17.cheaper
#print axioms SunAdjust17.upper
