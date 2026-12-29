import SunDistances
import SunFields

/-!
# A numerical row certifies every admissible pair transition

All sites use the same target interval and affine error allowance.
The interval depends only on the rank of a pair. The arithmetic check
uses the next row's initial region but no actual site coordinates.
-/

namespace SunGeo
open SunSpacing SunAffine SunRouting
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000

structure Row where
  h : Head
  δ : ℚ
  E : ℚ
  a : ℚ
  b : ℚ
  t : ℚ
  c : ℚ
  lo : ℚ
  hi : ℚ
  first : ℕ
  last : ℕ

def site (k i : ℕ) (r : Row) : Site :=
  ⟨i,SunProfile.modulus k i,r.lo,r.hi⟩

def make (k : ℕ) (x y : SunSpacing.Pair) (r : Row) (h : Head) : Move :=
  ⟨⟨site k x.p r,site k x.q r,(frame h y).low,(frame h y).high,r.δ*r.E,r.a,r.b⟩,
    r.E,distance h y r.δ,h.minimum,h.cap⟩

def Quant (z : Pattern) (j : ℕ) (r : Row) (h : Head) : Prop :=
  0 ≤ r.h.minimum ∧ r.h.minimum ≤ r.h.cap ∧ 0 ≤ r.h.trim ∧ 2*r.h.trim ≤ 1 ∧
  0 ≤ r.δ ∧ 0 ≤ r.E ∧ 0 ≤ r.a ∧ 0 ≤ r.b ∧
  0 ≤ r.t ∧ r.t ≤ 1 ∧ 1 ≤ r.lo ∧
  r.lo ≤ 1+r.t*r.h.minimum-r.c*(r.δ*r.E) ∧
  (if j < z.s then 1+(1-r.t)*r.h.cap ≤ r.hi else 1+(r.h.cap : ℚ) ≤ r.hi) ∧
  0 ≤ h.trim ∧ 2*h.trim ≤ 1 ∧
  h.minimum ≤ r.δ*r.E ∧ r.δ*r.E+r.E < h.cap+1 ∧
  r.a*(r.h.cap+2-r.δ*r.E)+2*r.b ≤ r.E ∧
  Accept z j r.h.trim r.t ∧
  Limit z j r.c ∧
  Push z j (r.δ*(1-2*h.trim)-h.trim)

instance (z : Pattern) (j : ℕ) (r : Row) (h : Head) : Decidable (Quant z j r h) := by
  unfold Quant Accept Limit Push
  infer_instance

def rowTest (z : Pattern) (p : SunProfile.Grid) (j : ℕ) (r : Row) (h : Head) : Bool :=
  decide (Quant z j r h) && SunProfile.test p r.a r.b r.lo r.hi r.first r.last

theorem uses {k : ℕ} {x y : SunSpacing.Pair} {r : Row} {h : Head} :
    Uses k x (make k x y r h) :=
  ⟨rfl,rfl,SunProfile.fits rfl,SunProfile.fits rfl⟩

theorem row {z : Pattern} {p : SunProfile.Grid} {j : ℕ}
    {x y : SunSpacing.Pair} {r : Row} {h : Head}
    (cert : SunProfile.Field z.k p) (hs : 1 ≤ z.s)
    (hx : Zone z j x) (rel : Directed z j x y) (checked : rowTest z p j r h = true) :
    Legal (incoming z j r.h x) (make z.k x y r h) := by
  rw [rowTest] at checked
  obtain ⟨test,net⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨mass,cap,trim,half,d,e,a,b,t,small,one,low,large,q,u,under,over,err,
    accept,limit,push⟩ := of_decide_eq_true test
  obtain ⟨order,left,right⟩ := shares hs hx trim half t small accept
  obtain ⟨first,ord,_⟩ := frame_bounds (ordered hx rel) q u
  obtain ⟨l,g⟩ := retention hx rel limit q u
  have pos := mul_nonneg d e
  have guard : Guard (incoming z j r.h x) (make z.k x y r h).step r.t r.c := by
    refine ⟨mass,cap,order,width_pos hx.1,t,small,pos,left,right,ord,l,g,one,one,low,low,?_⟩
    split at large
    next outer =>
      obtain ⟨lb,ub⟩ := exterior hx rel outer q u
      exact .inr ⟨lb,ub,large,large⟩
    · exact .inl ⟨large,large⟩
  have dx := range hx rel q u d push (i := x.p) le_rfl hx.1.le
  have dy := range hx rel q u d push (i := x.q) hx.1.le le_rfl
  have bound : distance h y r.δ*r.E =
      ((frame h y).high-(frame h y).low)*(r.δ*r.E) := by
    unfold distance
    ring
  have within : x.p < z.k ∧ x.q < z.k := by unfold Zone at hx; omega
  have lower : (0 : ℚ) ≤ r.lo := le_trans zero_le_one one
  have suitable : SunProfile.Good p r.a r.b r.lo r.hi := ⟨_,_,net⟩
  refine ⟨⟨lower,lower,a,b,mul_nonneg d (sub_nonneg.mpr ord),dx,dy,err,bound.le⟩,
    guard.endpoints le_rfl ord,guard.endpoints ord le_rfl,?_,?_,pos,
    le_trans (Nat.cast_nonneg _) first,under,over⟩
  · exact SunProfile.supply cert within.1 rfl suitable b
  · exact SunProfile.supply cert within.2 rfl suitable b

#print axioms row
end SunGeo
