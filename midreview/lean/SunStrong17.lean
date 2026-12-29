import SunGapArrange
import SunGap18P6
import SunGap19P6
import SunGap17P6

/-! # Length seventeen with the enhanced terminal separation -/

namespace SunSpacing
open SunGaps

private theorem monotone {k l n d : ℕ} (h : k ≤ l)
    (ok : Covered l n d 0 (2^n)) : Covered k n d 0 (2^n) := by
  intro m lo hi
  obtain ⟨w,dv⟩ := ok m lo hi
  refine ⟨w,?_⟩
  simp only [verify,Bool.or_eq_true,decide_eq_true_eq] at dv ⊢
  exact dv.imp_left (fun g => h.trans g)

def Strong17 (z : Pattern) : Prop :=
  z.k=17 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
    (z.D₀ + 2*z.s + 2*z.P + 2 ≤ z.k ∨ Extra z ∨
      (z.s = 1 ∨ z.s = 2) ∧
        (z.P=6 ∧ z.D₀≤3 ∨ z.P=5 ∧ z.D₀≤4 ∨ z.P=4 ∧ z.D₀≤5)) ∧
    2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

instance (z : Pattern) : Decidable (Strong17 z) := by unfold Strong17; infer_instance

theorem strong17 {z : Pattern} (ok : Strong17 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i<z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 15 ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  obtain ⟨hk,positive,adj,space,budget⟩ := ok
  have ready : z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z ∨
       z.P+8 ≤ z.k ∧ (z.s = 1 ∨ z.s = 2) ∧ ∃ d, z.D₀ ≤ d ∧ Covered z.k (z.k-z.P-1) d 0 (2^(z.k-z.P-1)) := by
    rcases space with normal|extra|⟨step,profile⟩
    · exact Or.inl normal
    · exact Or.inr (Or.inl extra)
    · refine Or.inr (Or.inr ⟨by omega,step,?_⟩)
      rw [hk]
      rcases profile with ⟨h,b⟩|⟨h,b⟩|⟨h,b⟩ <;> rw [h]
      · exact ⟨3,b,gaps17_10_3⟩
      · exact ⟨4,b,monotone (by decide : 17 ≤ 18) gaps18_11_4⟩
      · exact ⟨5,b,monotone (by decide : 17 ≤ 19) gaps19_12_5⟩
  obtain ⟨xs,p,D,len,sp,lo,hi,room,all⟩ := place positive adj ready budget nd inBounds few
  exact ⟨xs,p,D,len,sp,lo,by omega,room,all⟩

#print axioms SunSpacing.strong17
end SunSpacing
