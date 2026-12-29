import SunRows

/-!
# Reflection in the progression argument, including a possibly zero residue

The operation reverses the multiplier vector and chooses a canonical positive
modulus representative for the reflected start. A single hit is enough.
-/

namespace SunRows
open Finset

private theorem rev_cap {k : ℕ} (i : Fin k) : Cap i.rev = Cap i := by
  unfold Cap
  have u : k-1-i.rev.val = i.val := by rw [Fin.val_rev]; omega
  have v : i.rev.val = k-1-i.val := by rw [Fin.val_rev]; omega
  rw [u,v,mul_comm]

theorem rev_guard {k P R Q : ℕ} {a : Fin k → ℕ} (g : Guard P R a)
    (q : P ∣ R + Q + (k-1)) : Guard P Q (fun i => a i.rev) := by
  intro p hp pk i h
  rw [← rev_cap i]
  apply g p hp pk
  have s := Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans q) h
  rwa [show R+Q+(k-1) - (Q+i.val) = R+i.rev.val by rw [Fin.val_rev]; omega] at s

theorem rev_moment {k : ℕ} (a : Fin k → ℕ) :
    (∑ i, a i * i.val) + (∑ i : Fin k, a i.rev * i.val) = (∑ i, a i) * (k-1) := by
  have h := Equiv.sum_comp Fin.revPerm (fun i : Fin k => a i.rev * i.val)
  change ∑ i : Fin k, a i.rev.rev * i.rev.val = ∑ i : Fin k, a i.rev * i.val at h
  simp only [Fin.rev_rev] at h
  rw [← h, ← Finset.sum_add_distrib, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Nat.mul_add]
  congr 1
  rw [Fin.val_rev]
  omega

theorem reflect {k T z w : ℕ} (h : Hit k T z) (e : T ∣ z+w) : Hit k T w := by
  obtain ⟨P,R,a,hp,_,ha,g,small,per,hz⟩ := h
  let Q := (P - (R + (k-1)) % P) % P
  have q : P ∣ R+Q+(k-1) := by
    apply Nat.dvd_of_mod_eq_zero
    let u := R+(k-1)
    have s := Nat.mod_lt u hp
    rw [show R+Q+(k-1) = u + ((P-u%P)%P) by dsimp [Q,u]; omega]
    rw [Nat.add_mod_mod,Nat.add_mod,Nat.add_mod_mod,
      Nat.add_sub_of_le s.le,Nat.mod_self]
  have mass : (∑ i : Fin k, a i.rev) = ∑ i, a i := Equiv.sum_comp Fin.revPerm a
  refine ⟨P,Q,(fun i => a i.rev),hp,Nat.mod_lt _ hp,?_,rev_guard g q,?_,?_,?_⟩
  · intro i
    simpa only [rev_cap] using ha i.rev
  · rwa [mass]
  · rwa [mass]
  rw [mass]
  apply Nat.ModEq.add_left_cancel hz
  apply (Nat.modEq_zero_iff_dvd.mpr (per.trans e)).trans
  symm
  apply Nat.modEq_zero_iff_dvd.mpr
  have idn :
      (∑ i, a i) * R + (∑ i, a i * i.val) +
        ((∑ i, a i) * Q + (∑ i : Fin k, a i.rev * i.val)) =
        (∑ i, a i) * (R+Q+(k-1)) := by
    rw [Nat.mul_add, Nat.mul_add, ← rev_moment a]
    omega
  rw [idn]
  exact Nat.mul_dvd_mul_left _ q

end SunRows
#print axioms SunRows.reflect
