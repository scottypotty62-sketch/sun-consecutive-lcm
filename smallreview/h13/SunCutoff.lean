import SunForced
import SunReflect

/-!
# How short can a mixed-slope certificate be at length thirteen?

Three residues coprime to 30 detect all nonzero residues modulo 7 up
to sign. For one of them, total mass and the mandatory coefficient
factors leave only the case P = 60 with a forced site at 4 or 8.
Two discrete divisor gaps in that case supply the lower bound.
-/

set_option maxHeartbeats 12000000
set_option maxRecDepth 5000

namespace SunCutoff
open Finset SunForced SunRows

abbrev I := Fin 13

structure Anchor (T z : ℕ) where
  P : ℕ
  R : ℕ
  S : ℕ
  c : I → ℕ
  i : I
  m : ℕ
  d : ℕ
  hp : P = 30*m
  mp : 0 < m
  ml : m ≤ d
  dh : d ≤ 5
  eq : T = 30*(S*d)
  legal : ∀ j, 0 < c j ∧ c j ∣ Cap j
  rules : Guard P R c
  mass : (∑ j, c j) = S
  moment : (∑ j, c j*j.val) = z + S*i.val
  forced : P ∣ R+i.val
  big : Cap i ≤ S
  mod7 : z + S*i.val ≡ S*6 [MOD 7]

variable {P R S T z : ℕ} {c : I → ℕ}

theorem all_three (good : z = 1 ∨ z = 11 ∨ z = 19)
    (g : Guard P R c) (mass : (∑ j, c j) = S)
    (cong : z ≡ S*R + (∑ j, c j*j.val) [MOD S*P]) : 30 ∣ P := by
  rw [show 30 = primorialHalf 13 by decide +kernel]
  refine prod_primes_dvd P (fun _ h => (mem_filter.mp h).2.prime) ?_
  intro p h
  obtain ⟨h,hp⟩ := mem_filter.mp h
  have lt : p < 7 := mem_range.mp h
  have cop : ∀ q : Fin 7, q.val.Prime → ¬ q.val ∣ z := by
    rcases good with rfl|rfl|rfl <;> decide +kernel
  by_contra no
  have dc (j : I) : p ∣ c j := by
    apply forced_prime hp (by omega) no g j
    by_cases e : p ≤ j.val
    · exact dvd_mul_of_dvd_left (hp.dvd_factorial.mpr e) _
    · exact dvd_mul_of_dvd_right (hp.dvd_factorial.mpr (by omega)) _
  have ds : p ∣ S := by rw [←mass]; exact dvd_sum (fun j _ => dc j)
  have dw : p ∣ (∑ j, c j*j.val) := dvd_sum (fun j _ => dvd_mul_of_dvd_left (dc j) _)
  exact cop ⟨p,lt⟩ hp (Nat.modEq_zero_iff_dvd.mp
    ((cong.of_dvd (dvd_mul_of_dvd_left ds _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_add (dvd_mul_of_dvd_left ds _) dw))))

theorem anchor (ht : T ≤ 81259200) (good : z = 1 ∨ z = 11 ∨ z = 19)
    (hit : Hit 13 T z) (pos : 0 < T) : Nonempty (Anchor T z) := by
  obtain ⟨P,R,c,hp,_,legal,g,_,period,cong⟩ := hit
  let s : ℕ := ∑ j, c j
  let w : ℕ := ∑ j, c j*j.val
  have wl : z ≤ w := by
    calc
      z ≤ 78 := by omega
      _ = (∑ j : I, 1*j.val) := by decide +kernel
      _ ≤ w := sum_le_sum (fun j _ => Nat.mul_le_mul_right _ (legal j).1)
  have wr : w ≤ s*12 := by
    unfold w s
    rw [Finset.sum_mul]
    exact sum_le_sum (fun j _ => Nat.mul_le_mul_left _ (by omega))
  have sp : 0 < s := by omega
  have h : s*P ∣ s*R+(w-z) := by
    rw [← Nat.add_sub_assoc wl]
    exact (Nat.modEq_iff_dvd' (by omega : z ≤ s*R+w)).mp cong
  have hd : s ∣ w-z :=
    (Nat.dvd_add_iff_right (Nat.dvd_mul_right s R)).mpr ((Nat.dvd_mul_right s P).trans h)
  obtain ⟨a,he⟩ := hd
  have ha : a ≤ 12 := Nat.le_of_mul_le_mul_left (by rw [←he];omega) sp
  let i : I := ⟨a,by omega⟩
  rw [he,← Nat.mul_add] at h
  have forced : P ∣ R+i.val := Nat.dvd_of_mul_dvd_mul_left sp h
  have big : Cap i ≤ s :=
    (Nat.le_of_dvd (legal i).1 (full_cap i g forced)).trans
      (single_le_sum (fun j _ => Nat.zero_le (c j)) (mem_univ i))
  have sb := (middle_le i).trans big
  rw [show middle 13 = 518400 by decide +kernel] at sb
  obtain ⟨m,pm⟩ := all_three good g rfl cong
  obtain ⟨u,step⟩ := period
  let d := m*u
  have eq : T = 30*(s*d) := by
    rw [step,pm]
    unfold s d
    ac_rfl
  have mp : 0 < m := by omega
  have dp : 0 < d := by
    by_contra h
    rw [show d = 0 by omega,Nat.mul_zero] at eq
    omega
  have ml : m ≤ d := Nat.le_of_dvd dp (Nat.dvd_mul_right m u)
  have dh : d ≤ 5 := by
    by_contra h
    have hi := Nat.mul_le_mul sb (show 6 ≤ d by omega)
    omega
  have nodiv : ¬ 7 ∣ P := by omega
  have mom : w = z+s*i.val := by dsimp only [i];omega
  have mod : w ≡ s*6 [MOD 7] :=
    at_odd_prime (by decide) (by decide) nodiv g rfl rfl
  rw [mom] at mod
  exact ⟨⟨P,R,s,c,i,m,d,pm,mp,ml,dh,eq,legal,g,rfl,mom,forced,big,mod⟩⟩

theorem nonzero (x : Anchor T 1) : T/30 % 7 ≠ 0 := by
  intro h
  have d := Nat.dvd_of_mod_eq_zero h
  rw [x.eq,Nat.mul_div_cancel_left _ (by decide)] at d
  rcases (show Nat.Prime 7 by decide).dvd_mul.mp d with hs|hd
  · have hm := x.mod7
    have zero : x.S ≡ 0 [MOD 7] := Nat.modEq_zero_iff_dvd.mpr hs
    have bad : 1+0*x.i.val ≡ 0*6 [MOD 7] :=
      ((zero.mul_right x.i.val).add_left 1).symm.trans (hm.trans (zero.mul_right 6))
    simp [Nat.ModEq] at bad
  · have a := x.mp
    have b := x.ml
    have c := x.dh
    omega

private theorem table : ∀ i : I, ∀ s : Fin 7, ∀ d : Fin 6,
    0 < d.val → Cap i * d.val ≤ 2708640 → (s.val*d.val)%7 ≠ 0 →
    (((s.val*d.val)%7 + s.val*i.val)%7 = (s.val*6)%7 ∨
      (7-(s.val*d.val)%7 + s.val*i.val)%7 = (s.val*6)%7) →
    (d.val = 1 ∧ (i.val = 5 ∨ i.val = 7)) ∨
    (d.val = 2 ∧ (i.val = 4 ∨ i.val = 8)) := by decide +kernel

theorem alternatives (x : Anchor T z) (ht : T ≤ 81259200) (nz : T/30 % 7 ≠ 0)
    (sel : z%7 = T/30%7 ∨ z%7 = 7-T/30%7) :
    (x.d = 1 ∧ (x.i.val = 5 ∨ x.i.val = 7)) ∨
    (x.d = 2 ∧ (x.i.val = 4 ∨ x.i.val = 8)) := by
  have l : x.S*x.d ≤ 2708640 := by have := x.eq;omega
  have h := (Nat.mul_le_mul_right x.d x.big).trans l
  have s := Nat.mod_modEq x.S 7
  have k : (x.S%7*x.d)%7 = T/30%7 := by
    have div : T/30 = x.S*x.d := by have := x.eq; omega
    rw [div]
    exact s.mul_right _
  have u : (z%7+x.S%7*x.i.val)%7 = (x.S%7*6)%7 :=
    ((Nat.mod_modEq z 7).add (s.mul_right _)).trans (x.mod7.trans (s.mul_right _).symm)
  apply table x.i ⟨x.S%7,Nat.mod_lt _ (by decide)⟩ ⟨x.d,Nat.lt_succ_of_le x.dh⟩
    (x.mp.trans_le x.ml) h
  · exact fun e => nz (k.symm.trans e)
  · change ((x.S%7*x.d)%7+x.S%7*x.i.val)%7 = _ ∨
      (7-(x.S%7*x.d)%7+x.S%7*x.i.val)%7 = _
    rw [k]
    rcases sel with a|a
    · exact Or.inl (by rwa [←a])
    · exact Or.inr (by rwa [←a])

def Local (P S a : ℕ) : Prop :=
  ∃ R : ℕ, ∃ c : I → ℕ, P ∣ R+a ∧ Guard P R c ∧ (∀ j, 0 < c j ∧ c j ∣ Cap j) ∧
    (∑ j, c j) = S ∧ (∑ j, c j*j.val) ≤ S*a + 19

theorem orient (x : Anchor T z) {a : ℕ} (hz : z ≤ 19)
    (hi : x.i.val = a ∨ x.i.val + a = 12) : Local x.P x.S a := by
  rcases hi with e|e
  · exact ⟨x.R,x.c,by rw [←e]; exact x.forced,x.rules,x.legal,x.mass,
      by rw [x.moment,e];omega⟩
  · have pos : 1 ≤ x.P := by have := x.mp;have := x.hp;omega
    let q := x.P*(x.R+12) - (x.R+12)
    have div : x.P ∣ x.R+q+12 := by
      have base := Nat.mul_le_mul_right (x.R+12) pos
      rw [Nat.one_mul] at base
      exact ⟨x.R+12,by unfold q;omega⟩
    have d := Nat.dvd_sub div x.forced
    rw [show x.R+q+12-(x.R+x.i.val) = q+a by omega] at d
    have guard := rev_guard (Q := q) x.rules div
    refine ⟨q,fun j => x.c j.rev,d,guard,?_,?_,?_⟩
    · intro j
      have caprev : ∀ i : I, Cap i.rev = Cap i := by decide +kernel
      simpa only [caprev] using x.legal j.rev
    · exact (Equiv.sum_comp Fin.revPerm x.c).trans x.mass
    · change (∑ j : I, x.c j.rev * j.val) ≤ x.S*a + 19
      have idn := rev_moment x.c
      rw [x.mass,x.moment] at idn
      have same : z+x.S*x.i.val + (∑ j : I, x.c j.rev * j.val) = x.S*12 := idn
      have eq : x.S*x.i.val + x.S*a = x.S*12 := by rw [←Nat.mul_add,e]
      omega

def Compulsory (P a : ℕ) (B : I → ℕ) : Prop :=
  ∀ j : I, B j ∣ Cap j ∧ ∀ p : I, p.val.Prime → p.val ∣ B j →
    j.val ≡ a [MOD Nat.gcd P (p.val ^ Nat.log p.val 13)]

theorem compulsory {a : ℕ} {B : I → ℕ} (valid : Compulsory P a B)
    (forced : P ∣ R+a) (g : Guard P R c) (j : I) : B j ∣ c j := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro p m hp hm
  by_cases e : m = 0
  · simp [e]
  have div := (dvd_pow_self _ e).trans hm
  have in_cap := hm.trans (valid j).1
  have lt := cap_prime j hp (div.trans (valid j).1)
  have rel := (valid j).2 ⟨p,lt⟩ hp div
  have d := (Nat.gcd_dvd_left P (p ^ Nat.log p 13)).trans forced
  have h := Nat.modEq_zero_iff_dvd.mp ((rel.add_left R).trans (Nat.modEq_zero_iff_dvd.mpr d))
  have bound := (hp.pow_dvd_iff_le_factorization (cap_pos j).ne').mp in_cap
  exact (pow_dvd_pow _ bound).trans (g _ hp lt j h)

private def pivotFive (i : I) : ℕ := if i.val = 11 then 1596672 else 1

private def pivotThirty : I → ℕ :=
  ![78848,1,1,1,967680,1,1,1,1,1,290304,1,78848]

private def pivotSixty : I → ℕ :=
  ![78848,6237,7,7,967680,7,1,189,7168,35,567,77,78848]

private theorem validFive : Compulsory 30 5 pivotFive := by
  unfold Compulsory
  decide +kernel

private theorem validThirty : Compulsory 30 4 pivotThirty := by
  unfold Compulsory
  decide +kernel

private theorem validSixty : Compulsory 60 4 pivotSixty := by
  unfold Compulsory
  decide +kernel

theorem impossibleFive (limit : S ≤ 2708640) (h : Local 30 S 5) : False := by
  obtain ⟨r,c,f,g,legal,_,w⟩ := h
  let j : I := 11
  have lb : 1596672 ≤ c j := Nat.le_of_dvd (legal j).1 (compulsory validFive f g j)
  have term := single_le_sum (f := fun i => c i*i.val) (fun _ _ => Nat.zero_le _) (mem_univ j)
  change c j*11 ≤ _ at term
  omega

theorem impossibleThirty (limit : S ≤ 1354320) (h : Local 30 S 4) : False := by
  obtain ⟨r,c,f,g,legal,mass,_⟩ := h
  have lb : (∑ i, pivotThirty i) ≤ ∑ i, c i :=
    sum_le_sum (fun i _ => Nat.le_of_dvd (legal i).1 (compulsory validThirty f g i))
  have hi : 1354320 < ∑ i, pivotThirty i := by decide +kernel
  omega

theorem moment_floor (e : I → ℕ) :
    2*(∑ i, e i) ≤ (∑ i, e i*i.val) + 2*e 0 + e 1 := by
  have aux (i : I) : 2*e i ≤ e i*i.val +
      (if i = 0 then 2*e 0 else 0) + (if i = 1 then e 1 else 0) := by
    by_cases h0 : i = 0
    · subst i
      simp
    by_cases h1 : i = 1
    · subst i
      simp
      omega
    simp only [if_neg h0,if_neg h1,Nat.add_zero]
    rw [Nat.mul_comm]
    have n0 : i.val ≠ 0 := fun h => h0 (Fin.ext h)
    have n1 : i.val ≠ 1 := fun h => h1 (Fin.ext h)
    exact Nat.mul_le_mul_left _ (by omega)
  have h := sum_le_sum (s := univ) (fun i _ => aux i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib] at h
  simpa only [Finset.sum_ite_eq',mem_univ,if_true] using h

theorem atSixty (h : Local 60 S 4) : 1257896 ≤ S := by
  obtain ⟨r,c,f,g,legal,mass,w⟩ := h
  have dv := compulsory validSixty f g
  let e := fun j : I => c j - pivotSixty j
  have split (j : I) : pivotSixty j + e j = c j :=
    Nat.add_sub_of_le (Nat.le_of_dvd (legal j).1 (dv j))
  have total : 1139671 + (∑ j, e j) = S := by
    rw [←show (∑ j, pivotSixty j) = 1139671 by decide +kernel,
      ←Finset.sum_add_distrib,←mass]
    exact sum_congr rfl (fun j _ => split j)
  have floor : 4888708 + (∑ j, e j*j.val) ≤ S*4+19 := by
    rw [←show (∑ j, pivotSixty j*j.val) = 4888708 by decide +kernel, ←Finset.sum_add_distrib]
    apply le_trans _ w
    exact sum_le_sum (fun j _ => by rw [←Nat.add_mul,split])
  by_contra bad
  have ub (j : I) : e j < 118225 := by
    have single := single_le_sum (f := e) (fun _ _ => Nat.zero_le _) (mem_univ j)
    omega
  have zero : e 0 = 0 := by
    have s : 78848 + e 0 = c 0 := split 0
    have d : 78848 ∣ c 0 := dv 0
    have small := ub 0
    have no : c 0 ≠ 157696 := by
      intro eq
      have z := (legal 0).2
      rw [eq] at z
      exact (by decide +kernel : ¬ 157696 ∣ Cap (0 : I)) z
    omega
  have one : e 1 ≤ 93555 := by
    have s : 6237 + e 1 = c 1 := split 1
    have d : 6237 ∣ c 1 := dv 1
    obtain ⟨m,eq⟩ := d
    have small := ub 1
    have menu : ∀ a : Fin 20, 6237*a.val ∣ Cap (1 : I) → a.val ≤ 16 := by decide +kernel
    have hm : m ≤ 16 := menu ⟨m,by omega⟩ (by
      change 6237*m ∣ _
      rw [←eq]
      exact (legal 1).2)
    omega
  have lb := moment_floor e
  omega

theorem period_bound (ht : 0 < T) (all : ∀ z : ℕ, z < T → Hit 13 T z) :
    75473760 ≤ T := by
  by_cases upper : T ≤ 81259200
  · have enough := (period (by decide : 2 ≤ 13) ht all).2
    rw [show primorialHalf 13 * (middle 13 + (13-1)) = 15552360 by decide +kernel] at enough
    obtain ⟨first⟩ := anchor upper (Or.inl rfl) (all 1 (by omega)) ht
    have nz := nonzero first
    have pick : ∃ z : ℕ, (z=1 ∨ z=11 ∨ z=19) ∧
        (z%7=T/30%7 ∨ z%7=7-T/30%7) := by
      by_cases a : T/30%7 = 1 ∨ T/30%7 = 6
      · exact ⟨1,by decide,by omega⟩
      by_cases b : T/30%7 = 3 ∨ T/30%7 = 4
      · exact ⟨11,by decide,by omega⟩
      exact ⟨19,by decide,by omega⟩
    obtain ⟨z,hz,sel⟩ := pick
    obtain ⟨x⟩ := anchor upper hz (all z (by omega)) ht
    have md := x.ml
    have mp := x.mp
    have pm := x.hp
    have eq := x.eq
    rcases alternatives x upper nz sel with ⟨d,i⟩|⟨d,i⟩
    · have v := orient x (a := 5) (by omega) (by omega)
      rw [show x.P=30 by omega] at v
      rw [d,Nat.mul_one] at eq
      exact False.elim (impossibleFive (by omega) v)
    · have v := orient x (a := 4) (by omega) (by omega)
      rw [d] at eq
      rcases (show x.P=30 ∨ x.P=60 by omega) with e|e
      · rw [e] at v
        exact False.elim (impossibleThirty (by omega) v)
      · rw [e] at v
        have := atSixty v
        omega
  · omega

#print axioms SunCutoff.period_bound
end SunCutoff
