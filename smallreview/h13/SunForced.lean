import SunRows

/-!
# Necessary conditions at small residues of a mixed-slope cover

Scott Patterson with OpenAI Codex. All claims below concern the reduction
in SunRows. The argument does not constrain other approaches to the
underlying representation problem.
-/

namespace SunForced
open Finset SunRows

def middle (k : ℕ) : ℕ :=
  ((k-1)/2).factorial * (k-1-(k-1)/2).factorial

def primorialHalf (k : ℕ) : ℕ :=
  ∏ p ∈ range (k/2+1) with p.Prime, p

theorem middle_pos (k : ℕ) : 0 < middle k :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem middle_le {k : ℕ} (i : Fin k) : middle k ≤ Cap i := by
  have hi : i.val ≤ k-1 := by omega
  have hc : (k-1)/2 ≤ k-1 := by omega
  have left : (k-1).choose ((k-1)/2) * middle k = (k-1).factorial := by
    rw [middle, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hc]
  have right : (k-1).choose i.val * Cap i = (k-1).factorial := by
    rw [Cap, ← Nat.mul_assoc, Nat.choose_mul_factorial_mul_factorial hi]
  apply Nat.le_of_mul_le_mul_left _ (Nat.choose_pos hi)
  exact (Nat.mul_le_mul_right (middle k) (Nat.choose_le_middle i.val (k-1))).trans
    (left.trans right.symm).le

variable {k P R S W z p : ℕ} {c : Fin k → ℕ}

theorem cap_pos (i : Fin k) : 0 < Cap i :=
  Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)

theorem cap_prime (i : Fin k) (hp : p.Prime) (d : p ∣ Cap i) : p < k := by
  rcases hp.dvd_mul.mp d with e | e
  · exact (hp.dvd_factorial.mp e).trans_lt i.isLt
  · have := hp.dvd_factorial.mp e
    omega

theorem full_cap (i : Fin k) (g : Guard P R c) (d : P ∣ R+i.val) :
    Cap i ∣ c i := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q m hq hm
  by_cases e : m = 0
  · simp [e]
  have l := cap_prime i hq ((dvd_pow_self _ e).trans hm)
  have bound := (hq.pow_dvd_iff_le_factorization (cap_pos i).ne').mp hm
  exact (pow_dvd_pow _ bound).trans (g _ hq l i ((Nat.gcd_dvd_left _ _).trans d))

theorem force (hk : 2 ≤ k) (hz : z < k) (g : Guard P R c)
    (legal : ∀ j, 0 < c j ∧ c j ∣ Cap j)
    (mass : (∑ j, c j) = S) (moment : (∑ j, c j*j.val) = W)
    (cong : z ≡ S*R+W [MOD S*P]) :
    ∃ i : Fin k, W = z + S*i.val ∧ P ∣ R+i.val ∧ c i = Cap i ∧
      middle k + (k-1) ≤ S := by
  have sl : k ≤ S := by
    rw [← mass]
    simpa using sum_le_sum (s := (univ : Finset (Fin k)))
      (f := fun _ => 1) (g := c) (fun j _ => (legal j).1)
  have sp : 0 < S := by omega
  have wl : z ≤ W := by
    let m : Fin k := ⟨k-1, by omega⟩
    calc
      z ≤ k-1 := by omega
      _ ≤ c m * m.val := by simpa [m] using Nat.mul_le_mul_right (k-1) (legal m).1
      _ ≤ W := by
        rw [← moment]
        exact single_le_sum (f := fun j => c j * j.val)
          (fun _ _ => Nat.zero_le _) (mem_univ m)
  have wr : W ≤ S*(k-1) := by
    rw [← mass, ← moment, Finset.sum_mul]
    exact sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (by omega))
  have h : S*P ∣ S*R+(W-z) := by
    rw [← Nat.add_sub_assoc wl]
    exact (Nat.modEq_iff_dvd' (by omega)).mp cong
  have hd : S ∣ W-z :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right S R)).mpr ((Nat.dvd_mul_right S P).trans h)
  obtain ⟨a, he⟩ := hd
  have ha : a ≤ k-1 := Nat.le_of_mul_le_mul_left (by rw [← he]; omega) sp
  let i : Fin k := ⟨a, by omega⟩
  rw [he, ← Nat.mul_add] at h
  have div : P ∣ R+i.val := Nat.dvd_of_mul_dvd_mul_left sp h
  have forced := Nat.dvd_antisymm (legal i).2 (full_cap i g div)
  refine ⟨i, by dsimp [i]; omega, div, forced, ?_⟩
  have rest : k-1 ≤ ∑ j ∈ univ.erase i, c j := by
    simpa [Finset.card_erase_of_mem] using sum_le_sum
      (s := univ.erase i) (f := fun _ => 1) (g := c) (fun j _ => (legal j).1)
  calc
    _ ≤ c i + ∑ j ∈ univ.erase i, c j :=
      Nat.add_le_add (by rw [forced]; exact middle_le i) rest
    _ = S := (add_sum_erase univ c (mem_univ i)).trans mass

theorem forced_prime (hp : p.Prime) (lt : p < k) (no : ¬ p ∣ P)
    (g : Guard P R c) (i : Fin k) (d : p ∣ Cap i) : p ∣ c i := by
  have one : Nat.gcd P (p ^ Nat.log p k) = 1 :=
    ((hp.coprime_iff_not_dvd.mpr no).symm.pow_right _).gcd_eq_one
  have le : 1 ≤ (Cap i).factorization p :=
    (hp.pow_dvd_iff_le_factorization (cap_pos i).ne').mp (by simpa using d)
  exact (dvd_pow_self _ (by omega : (Cap i).factorization p ≠ 0)).trans
    (g p hp lt i (by rw [one]; exact one_dvd _))

theorem at_one (g : Guard P R c)
    (mass : (∑ j, c j) = S) (moment : (∑ j, c j*j.val) = W)
    (cong : 1 ≡ S*R+W [MOD S*P]) : primorialHalf k ∣ P := by
  refine prod_primes_dvd P (fun _ h => (mem_filter.mp h).2.prime) ?_
  intro q hq
  obtain ⟨h, hp⟩ := mem_filter.mp hq
  have h' := mem_range.mp h
  have positive := hp.two_le
  by_contra no
  have dc (j : Fin k) : q ∣ c j := by
    apply forced_prime hp (by omega) no g j
    by_cases e : q ≤ j.val
    · exact dvd_mul_of_dvd_left (hp.dvd_factorial.mpr e) _
    · exact dvd_mul_of_dvd_right (hp.dvd_factorial.mpr (by omega)) _
  have ds : q ∣ S := by rw [← mass]; exact dvd_sum (fun j _ => dc j)
  have dw : q ∣ W := by
    rw [← moment]
    exact dvd_sum (fun j _ => dvd_mul_of_dvd_left (dc j) _)
  have hd : q ∣ 1 := Nat.modEq_zero_iff_dvd.mp
    ((cong.of_dvd (dvd_mul_of_dvd_left ds _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_left ds _) dw)))
  exact hp.not_dvd_one hd

theorem at_odd_prime (hp : p.Prime) (hk : k+1 = 2*p) (no : ¬p ∣ P)
    (g : Guard P R c) (mass : (∑ j, c j) = S) (moment : (∑ j, c j*j.val) = W) :
    W ≡ S*(p-1) [MOD p] := by
  have positive := hp.two_le
  have local_eq (j : Fin k) : c j*j.val ≡ c j*(p-1) [MOD p] := by
    by_cases e : j.val = p-1
    · rw [e]
    have d : p ∣ c j := by
      apply forced_prime hp (by omega) no g j
      by_cases b : p ≤ j.val
      · exact dvd_mul_of_dvd_left (hp.dvd_factorial.mpr b) _
      · exact dvd_mul_of_dvd_right (hp.dvd_factorial.mpr (by omega)) _
    exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d _)).symm
  have aux (J : Finset (Fin k)) :
      (∑ j ∈ J, c j*j.val) ≡ (∑ j ∈ J, c j*(p-1)) [MOD p] := by
    induction J using Finset.induction_on with
    | empty => simp [Nat.ModEq]
    | @insert j J h ih =>
      rw [sum_insert h, sum_insert h]
      exact (local_eq j).add ih
  rw [← mass, ← moment, Finset.sum_mul]
  exact aux univ

theorem period {T : ℕ} (hk : 2 ≤ k) (ht : 0 < T)
    (all : ∀ z : ℕ, z < T → Hit k T z) :
    primorialHalf k ∣ T ∧ primorialHalf k * (middle k + (k-1)) ≤ T := by
  have enough : 1 < T := by
    obtain ⟨P,R,c,hp,_,legal,g,_,period,cong⟩ := all 0 ht
    obtain ⟨_,_,_,_,b⟩ := force hk (by omega) g legal rfl rfl cong
    have s := b.trans (Nat.le_mul_of_pos_right _ hp)
    have t := s.trans (Nat.le_of_dvd ht period)
    have := middle_pos k
    omega
  obtain ⟨P,R,c,hp,_,legal,g,_,per,cong⟩ := all 1 enough
  obtain ⟨_,_,_,_,b⟩ := force hk (by omega) g legal rfl rfl cong
  have dvd := at_one g rfl rfl cong
  refine ⟨dvd.trans ((Nat.dvd_mul_left _ _).trans per), ?_⟩
  rw [Nat.mul_comm]
  exact (Nat.mul_le_mul b (Nat.le_of_dvd hp dvd)).trans (Nat.le_of_dvd ht per)

/-- The five starting moduli used in the length-13 certificate cannot be
interchanged freely. The class z = 2 forces the modulus 60. -/
theorem at_two {c : Fin 13 → ℕ}
    (choice : P = 60 ∨ P = 90 ∨ P = 120 ∨ P = 180 ∨ P = 360)
    (g : Guard P R c) (legal : ∀ j, 0 < c j ∧ c j ∣ Cap j)
    (mass : (∑ j, c j) = S) (moment : (∑ j, c j*j.val) = W)
    (per : S*P ∣ 81259200) (cong : 2 ≡ S*R+W [MOD S*P]) : P = 60 := by
  obtain ⟨i, eq, _, forced, bound⟩ := force (by decide) (by decide) g legal mass moment cong
  rw [show middle 13 = 518400 by decide +kernel] at bound
  by_contra no
  have p90 : 90 ≤ P := by omega
  have huge := Nat.mul_le_mul (show 518412 ≤ S by omega) p90
  obtain ⟨d, h⟩ := per
  have hd : d = 1 := by
    by_cases z : d = 0
    · simp [z] at h
    by_contra e
    have q := Nat.mul_le_mul_left (S*P) (show 2 ≤ d by omega)
    omega
  rw [hd, Nat.mul_one] at h
  have ss : S = 677160 ∨ S = 902880 := by
    rcases choice with rfl|rfl|rfl|rfl|rfl <;> omega
  have cap_bound : Cap i ≤ S := by
    rw [← forced, ← mass]
    exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
  have mini : ∀ a : Fin 13, Cap a ≤ 902880 →
      a.val = 5 ∨ a.val = 6 ∨ a.val = 7 := by decide +kernel
  have cases := mini i (by omega)
  have away : ¬7 ∣ P := by
    rcases choice with rfl|rfl|rfl|rfl|rfl <;> decide
  have he := at_odd_prime (by decide : Nat.Prime 7) (by decide) away g mass moment
  rw [eq] at he
  unfold Nat.ModEq at he
  rcases ss with rfl|rfl <;> omega

#print axioms SunForced.at_two
#print axioms SunForced.force
#print axioms SunForced.at_one
#print axioms SunForced.at_odd_prime
#print axioms SunForced.period
end SunForced
