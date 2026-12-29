import SunFree18
import SunPrices

/-!
# Keeping only the six smaller primes at length 18

The full owner payment map is retained for the upper estimates. The
sublist actually paid contains just the sites charged for primes below 17.
Lower estimates use the charges of primes forced to the new anchor.
-/

namespace SunAdjust18
open Finset SunAdjust SunStart SunMiddle SunTotals SunRelax SunBlock
set_option maxHeartbeats 1800000

def active {k : ℕ} (J : ℕ → Fin k) : Finset (Fin k) :=
  (k-1).primesBelow.image J

noncomputable def fixed {k : ℕ} (J : ℕ → Fin k) : List Row :=
  (active J).toList.map fun i => (i.val, payment J i)

theorem part {k : ℕ} (J : ℕ → Fin k) : active J ⊆ owners J := by
  apply Finset.image_mono
  intro p h
  obtain ⟨l,hp⟩ := Nat.mem_primesBelow.mp h
  exact Nat.mem_primesBelow.mpr ⟨by omega,hp⟩

theorem count18 (J : ℕ → Fin 18) : (active J).card ≤ 6 :=
  Finset.card_image_le.trans (by decide +kernel : (17:ℕ).primesBelow.card ≤ 6)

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
    SunRelax.Protected18 k r (fixed J) := by
  intro p hp lt
  have mem : J p ∈ active J := mem_image_of_mem J (Nat.mem_primesBelow.mpr ⟨lt,hp⟩)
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

theorem upper {k P u v c : ℕ} {J : ℕ → Fin k}
    {i : Fin k} (peak : Peak J i) (price : payment J i ≤ c)
    (bound : k.primeCounting' ≤ P)
    (sq : (k-1).factorial < (u+1)*(u+1)) (cube : (k-1).factorial ≤ v*v*v) :
    Centered (k-1) (c+(u+P*v)) (deviation (k-1) i.val*c+(k-1)*(u+P*v)) (fixed J) := by
  have budget := (rest (payment J) (Nat.factorial_pos _) (pay_product J) sq cube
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

theorem absent {J : ℕ → Fin 18} {r : ℕ} (hr : 0 < r) (avoid : ¬17 ∣ r)
    (mx : Maxima r J) (i : Fin 18) : ¬ 17 ∣ payment J i := by
  intro d
  have p17 : Nat.Prime 17 := by decide
  obtain ⟨p,hp,dv⟩ := p17.prime.exists_mem_finset_dvd d
  obtain ⟨prime,own⟩ := mem_filter.mp hp
  have eq : 17 = p := ((Nat.dvd_prime (Nat.prime_of_mem_primesBelow prime)).mp
    (p17.dvd_of_dvd_pow dv)).resolve_left p17.ne_one
  subst p
  have hit : 17 ∣ r+i.val := by
    rw [← own]
    exact gets_power (a:=1) hr p17 mx (by decide)
  have notCap : ∀ t : Fin 18, 0 < t.val → t.val < 17 → ¬17 ∣ cap t := by decide +kernel
  exact notCap i (by omega) (by omega) (d.trans (pay_cap J i))

theorem price18 {k y w : ℕ} {J : ℕ → Fin k} {i : Fin k} {xs : List Cell}
    (no : ¬17 ∣ payment J i) (state : State k y xs) (bound : (k-1).factorial < 2^w)
    {f : Cell → Bool} (adm : ∀ x ∈ xs, x.p.Prime → x.p ≠ 17 → J x.p = i → f x = true) :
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
      have pn : p ≠ 17 := fun e => no (by rw [← e];exact d)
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

theorem few {k r m : ℕ} {J : ℕ → Fin k} {j : Fin k} {xs : List Cell}
    (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    (state : State k (m*(r+j.val)) xs) :
    (active J).card ≤ (xs.filter (fun x => decide (x.p < k-1) && elsewhere (k-1) m j.val x)).length + 1 := by
  let ys := xs.filter (fun x => decide (x.p < k-1) && elsewhere (k-1) m j.val x)
  have sub : active J ⊆ insert j ((ys.map (fun x => J x.p)).toFinset) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    by_cases eq : J p = j
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨lt,hp'⟩ := Nat.mem_primesBelow.mp hp
    obtain ⟨x,hx,e⟩ := state.2 p (Nat.mem_primesBelow.mpr ⟨by omega,hp'⟩)
    have pr : x.p.Prime := by rw [e];exact Nat.prime_of_mem_primesBelow hp
    have d := can_leave hr hm mx pr (by rw [e] : J x.p = J p) (state.1 x hx) eq
    exact mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨hx,by simp only [Bool.and_eq_true,decide_eq_true_eq];exact ⟨by rw [e];exact lt,d⟩⟩,congrArg J e⟩)))
  apply (card_le_card sub).trans
  apply (card_insert_le ..).trans
  simpa only [List.length_map] using Nat.add_le_add_right
    (List.toFinset_card_le (ys.map (fun x => J x.p))) 1

def locked (k m j : ℕ) (xs : List Cell) : Finset ℕ :=
  (k-1).primesBelow.filter fun p =>
    xs.any (fun x => x.p == p && !(elsewhere (k-1) m j x))

def charge (k m j : ℕ) (xs : List Cell) : ℕ :=
  ∏ p ∈ locked k m j xs, p ^ (j.factorial * (k-1-j).factorial).factorization p

theorem lower {k r m : ℕ} {J : ℕ → Fin k} {j : Fin k} {xs : List Cell}
    (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    (state : State k (m*(r+j.val)) xs) (live : (locked k m j.val xs).Nonempty) :
    charge k m j.val xs ≤ mass (fixed J) := by
  have each : ∀ p ∈ locked k m j.val xs, p ∈ (k-1).primesBelow ∧ J p = j := by
    intro p hp
    obtain ⟨sm,found⟩ := mem_filter.mp hp
    obtain ⟨x,hx,eq⟩ := List.any_eq_true.mp found
    simp only [Bool.and_eq_true,beq_iff_eq] at eq
    refine ⟨sm,?_⟩
    by_contra ne
    have pr : x.p.Prime := by rw [eq.1];exact Nat.prime_of_mem_primesBelow sm
    have move := can_leave hr hm mx pr (by rw [eq.1] : J x.p = J p) (state.1 x hx) ne
    have bad := eq.2
    simp [move] at bad
  have inActive : j ∈ active J := by
    obtain ⟨p,hp⟩ := live
    exact mem_image.mpr ⟨p,each p hp |>.1,each p hp |>.2⟩
  have dv : charge k m j.val xs ∣ payment J j := by
    apply Finset.prod_dvd_prod_of_subset
    intro p hp
    obtain ⟨sm,own⟩ := each p hp
    obtain ⟨lt,pr⟩ := Nat.mem_primesBelow.mp sm
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega,pr⟩,own⟩
  rw [fixed_mass]
  exact (Nat.le_of_dvd (pay_pos J j) dv).trans
    (single_le_sum (f:=payment J) (fun _ _ => Nat.zero_le _) inActive)

end SunAdjust18
#print axioms SunAdjust18.upper
#print axioms SunAdjust18.price18
#print axioms SunAdjust18.few
#print axioms SunAdjust18.lower
