import SunGapArrange
import SunGap19P7
import SunGap19P6
import SunGap19P5

/-! # Length nineteen with the enhanced terminal separation -/

namespace SunSpacing
open SunGaps

def Strong19 (z : Pattern) : Prop :=
  z.k=19 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
    (z.D₀ + 2*z.s + 2*z.P + 2 ≤ z.k ∨ Extra z ∨
      (z.s = 1 ∨ z.s = 2) ∧
        (z.P=7 ∧ z.D₀≤3 ∨ z.P=6 ∧ z.D₀≤5 ∨ z.P=5 ∧ z.D₀≤6)) ∧
    2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

instance (z : Pattern) : Decidable (Strong19 z) := by unfold Strong19; infer_instance

theorem strong19 {z : Pattern} (ok : Strong19 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i<z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 17 ∧ p+D+1 ≤ z.k-1 ∧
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
      · exact ⟨3,b,gaps19_11_3⟩
      · exact ⟨5,b,gaps19_12_5⟩
      · exact ⟨6,b,gaps19_13_6⟩
  obtain ⟨xs,p,D,len,sp,lo,hi,room,all⟩ := place positive adj ready budget nd inBounds few
  exact ⟨xs,p,D,len,sp,lo,by omega,room,all⟩

#print axioms SunSpacing.strong19
end SunSpacing
