import SunLanes
import SunBatches

/-!
# Soundness of the restricted four-site test

Only sums that can occur after the explicit virtual baseline are
required. The restriction D*(S-2L-4) ≤ budget permits a smaller
height search at larger totals. Reflection halves the height search.
-/

namespace SunPack
set_option maxHeartbeats 1000000

structure Good (p : Plan) : Prop where
  data : Sound p.d
  mask : ∀ a : ℕ, p.L ≤ a → a ≤ p.U → p.mask.testBit (13*a) = true

private theorem askOn {p : Plan} (data : Good p) {a S : ℕ}
    (lo : p.L ≤ a) (hi : a ≤ p.U) (other : a+p.L ≤ S) :
    (askAt p S).testBit (13*a) = true := by
  unfold askAt
  rw [Nat.testBit_and,data.mask a lo hi,Nat.shiftLeft_eq,Nat.one_mul,
    Nat.testBit_two_pow_sub_one]
  simp only [Bool.true_and,decide_eq_true_eq]
  omega

private theorem radiusOK {p : Plan} {D S : ℕ} (top : D ≤ p.hi)
    (cost : (S-(2*p.L+4))*D ≤ p.budget) : D ≤ radius p S := by
  unfold radius
  split
  · exact top
  · rename_i h
    have pos : 0 < S-(2*p.L+4) := by omega
    refine le_min top ((Nat.le_div_iff_mul_le pos).2 ?_)
    exact (Nat.mul_comm _ _).le.trans cost

private theorem halfRow {p : Plan} {D a b S t : ℕ}
    (good : Good p) (ok : row p S = true)
    (top : D ≤ radius p S) (low : p.lo ≤ D) (pos : 0 < D)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (sum : a+b=S)
    (ht : t ≤ S/2) (near : 2*(S/2-t) ≤ D) : Solves p.d.F S t D a := by
  have on := askOn good alo ahi (S := S) (by omega)
  have got := heightSound good.data on pos low top near (by omega : S/2-t < radius p S / 2 + 1) ok
  rwa [show S/2-(S/2-t)=t by omega] at got

theorem rowSound {p : Plan} {D a b S t : ℕ}
    (good : Good p) (ok : row p S = true)
    (low : p.lo ≤ D) (top : D ≤ p.hi) (pos : 0 < D)
    (cost : (S-(2*p.L+4))*D ≤ p.budget)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (bhi : b ≤ p.U)
    (sum : a+b=S) (ht : t ≤ S) (near : 2*(S/2-t) ≤ D) (near' : 2*(t-S/2) ≤ D) :
    Solves p.d.F S t D a := by
  have upper := radiusOK top cost
  by_cases below : t ≤ S/2
  · exact halfRow good ok upper low pos alo ahi blo sum below near
  · apply reflect sum ht
    exact halfRow good ok upper low pos blo bhi alo (by omega) (by omega) (by omega)

/-- A full batch certificate entails the exact four-site identity for
every admissible distance, total, pair decomposition and signed offset. -/
theorem split {p : Plan} (good : Good p)
    (checked : RangeOK p (2*p.L) (p.L+p.U+2))
    {D a b : ℕ} (pos : 0 < D) (low : p.lo ≤ D) (top : D ≤ p.hi)
    (wide : D ≤ 2*p.L)
    (alo : p.L ≤ a) (ahi : a ≤ p.U) (blo : p.L ≤ b) (bhi : b ≤ p.U)
    (size : a+b ≤ p.L+p.U+1) (cost : (a+b-(2*p.L+4))*D ≤ p.budget)
    (h : ℤ) (hn : -(D : ℤ) ≤ 2*h) (hp : 2*h ≤ D) :
    ∃ u x v y : ℕ, (0 < u ∧ u ∣ p.d.F) ∧ (0 < x ∧ x ∣ p.d.F) ∧
      (0 < v ∧ v ∣ p.d.F) ∧ (0 < y ∧ y ∣ p.d.F) ∧ u+x+v+y = a+b ∧
      ((D*(v+y)+x+y : ℕ) : ℤ) = ((D*b+(a+b)/2 : ℕ) : ℤ)+h := by
  let t := (((a+b)/2 : ℕ) + h).toNat
  have ok := checked (a+b) (by omega) (by omega)
  obtain ⟨u,x,v,y,hu,hx,hv,hy,hm,he⟩ :=
    rowSound (a := a) (b := b) (t := t) good ok low top pos cost alo ahi blo bhi
      rfl (by unfold t; omega) (by unfold t; omega) (by unfold t; omega)
  refine ⟨u,x,v,y,hu,hx,hv,hy,hm,?_⟩
  rw [Nat.mul_add D a b] at he
  unfold t at he
  omega

#print axioms SunPack.split
end SunPack
