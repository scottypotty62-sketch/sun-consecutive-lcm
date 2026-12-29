import SunWindow
/-!
# Upper bounds for the price of the owner rows

The admissible mask is a product of possible prime divisors. Taking
the gcd of the cap with a large power of this mask avoids factoring
any factorial in the executable checker.
-/
open Finset SunStart SunMiddle
namespace SunAdjust
set_option maxHeartbeats 1200000

def bill (k i w : ℕ) (xs : List Cell) (f : Cell → Bool) :=
  let A := i.factorial * (k-1-i).factorial
  let u := ((xs.filter f).map Cell.p).prod
  Nat.gcd A (u^w)

variable {k r m w y : ℕ} {J : ℕ → Fin k} {i j : Fin k} {xs : List Cell}

theorem price (state : State k y xs) (bound : (k-1).factorial < 2^w)
    {f : Cell → Bool} (adm : ∀ x ∈ xs, x.p.Prime → J x.p = i → f x = true) :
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
      have ok := adm x hx (by rwa [ex]) (by rwa [ex])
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

def elsewhere (K m j : ℕ) (x : Cell) : Bool :=
  let Q := x.p^x.b
  decide (Q ≤ Nat.gcd Q m * max j (K-j))

theorem can_leave (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    {x : Cell} (prime : x.p.Prime) (owner : J x.p = i) (cell : x.good k (m*(r+j.val)))
    (ne : i ≠ j) : elsewhere (k-1) m j.val x = true := by
  have a := Nat.dvd_gcd_mul_iff_dvd_mul.mpr (lower_at hr hm mx prime owner cell)
  have pos : 0 < gap i.val j.val := by
    have t : i.val ≠ j.val := fun h => ne (Fin.ext h)
    unfold gap
    omega
  exact decide_eq_true (le_trans
    (Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left m (pow_pos prime.pos _)) pos) a)
    (Nat.mul_le_mul_left _ (by unfold gap;omega)))

theorem size_bound (hr : 0 < r) (hm : 0 < m) (mx : Maxima r J)
    (state : State k (m*(r+j.val)) xs) :
    (owners J).card ≤ (xs.filter (elsewhere (k-1) m j.val)).length + 1 := by
  let ys := xs.filter (elsewhere (k-1) m j.val)
  have sub : owners J ⊆ insert j ((ys.map (fun x => J x.p)).toFinset) := by
    intro i hi
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
    by_cases eq : J p = j
    · exact mem_insert.mpr (Or.inl eq)
    obtain ⟨x,hx,e⟩ := state.2 p hp
    have pr : x.p.Prime := by rw [e];exact Nat.prime_of_mem_primesBelow hp
    have d := can_leave hr hm mx pr (by rw [e] : J x.p = J p) (state.1 x hx) eq
    exact mem_insert.mpr (Or.inr (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨x,List.mem_filter.mpr ⟨hx,d⟩,congrArg J e⟩)))
  apply (card_le_card sub).trans
  apply (card_insert_le ..).trans
  simpa only [List.length_map] using Nat.add_le_add_right
    (List.toFinset_card_le (ys.map (fun x => J x.p))) 1

end SunAdjust
#print axioms SunAdjust.price
#print axioms SunAdjust.size_bound
