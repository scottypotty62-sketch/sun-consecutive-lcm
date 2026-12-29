import SunPlacement20

/-!
# Specialization of the twelve-site placement theorem to length nineteen
-/

namespace SunSpacing

def Enough19 (z : Pattern) : Prop :=
  z.k = 19 ∧ 1 ≤ z.g ∧ 2 ≤ z.D₀ ∧
  (z.D₀+2*z.s+2*z.P+2 ≤ z.k ∨ Extra z) ∧ 2*z.s+z.P+4+2*z.J+z.g ≤ z.k+1

instance (z : Pattern) : Decidable (Enough19 z) := by unfold Enough19; infer_instance

theorem placement19 {z : Pattern} (ok : Enough19 z) {paid : List ℕ}
    (nd : paid.Nodup) (inBounds : ∀ i ∈ paid, i < z.k) (few : paid.length ≤ z.P) :
    ∃ (xs : List Pair) (p D : ℕ), xs.length=z.s+z.J ∧ Sequence z 0 xs ∧
      z.D₀ ≤ D ∧ D ≤ 17 ∧ p+D+1 ≤ z.k-1 ∧
      Fresh (Finset.range z.k) (paid ++ (sites xs ++ four p D)) := by
  obtain ⟨hk,positive,adj,space,budget⟩ := ok
  obtain ⟨xs,p,D,len,sp,lo,up,hi,all⟩ := extraPlacement positive adj space budget nd inBounds few
  exact ⟨xs,p,D,len,sp,lo,by omega,hi,all⟩

#print axioms SunSpacing.placement19
end SunSpacing
