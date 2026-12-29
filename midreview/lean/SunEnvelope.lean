import SunCorners

/-!
# Symbolic endpoints for ordinary affine moves

For both ends the incoming unit share is at least t and the absolute
withholding share is bounded above by c. In exterior steps the outgoing
interval lies inside the pair, improving the upper bound. In nested
steps positivity at the opposite site suffices for the upper bound.
-/

namespace SunAffine
set_option maxHeartbeats 2000000

def spanWidth (m : Step) : ℚ := (m.y.i : ℚ)-m.x.i

structure Guard (f : Region) (m : Step) (t c : ℚ) : Prop where
  mass : 0 ≤ f.minMass
  cap : f.minMass ≤ f.cap
  ordered : f.low ≤ f.high
  width : 0 < spanWidth m
  share : 0 ≤ t
  slack : t ≤ 1
  reserve : 0 ≤ m.ρ
  lower : t*spanWidth m ≤ f.low-m.x.i
  upper : t*spanWidth m ≤ (m.y.i : ℚ)-f.high
  order : m.L ≤ m.U
  left : (m.y.i : ℚ)-m.L ≤ c*spanWidth m
  right : m.U-m.x.i ≤ c*spanWidth m
  minX : 1 ≤ m.x.lo
  minY : 1 ≤ m.y.lo
  lowX : m.x.lo ≤ 1+t*f.minMass-c*m.ρ
  lowY : m.y.lo ≤ 1+t*f.minMass-c*m.ρ
  maxes :
    (1+(f.cap : ℚ) ≤ m.x.hi ∧ 1+(f.cap : ℚ) ≤ m.y.hi) ∨
    ((m.x.i : ℚ) ≤ m.L ∧ m.U ≤ m.y.i ∧
      1+(1-t)*f.cap ≤ m.x.hi ∧ 1+(1-t)*f.cap ≤ m.y.hi)

private theorem lowBound {t c A R ρ D M H L : ℚ} (hD : 0 < D)
    (ha : 0 ≤ A) (hr : A ≤ R) (ht : 0 ≤ t) (hp : 0 ≤ ρ)
    (hM : t*D ≤ M) (hH : H ≤ c*D) (hL : L ≤ 1+t*A-c*ρ) :
    L ≤ 1 + (M*R-H*ρ)/D := by
  apply sub_le_iff_le_add'.mp
  apply (le_div_iff₀ hD).mpr
  have u := mul_le_mul hM hr ha ((mul_nonneg ht hD.le).trans hM)
  have v := mul_le_mul_of_nonneg_right hH hp
  have w := mul_le_mul_of_nonneg_right hL hD.le
  linarith only [u,v,w]

private theorem highBound {t A R ρ D M H : ℚ} (hD : 0 < D)
    (hR : 0 ≤ R) (hr : R ≤ A) (ht : t ≤ 1) (hp : 0 ≤ ρ)
    (hM : M ≤ (1-t)*D) (hH : 0 ≤ H) :
    1 + (M*R-H*ρ)/D ≤ 1+(1-t)*A := by
  apply add_le_add_right
  apply (div_le_iff₀ hD).mpr
  have u := mul_le_mul hM hr hR (mul_nonneg (sub_nonneg.mpr ht) hD.le)
  linarith only [u,mul_nonneg hH hp]

theorem Guard.corner {f : Region} {m : Step} {t c R μ θ : ℚ} (g : Guard f m t c)
    (ra : f.minMass ≤ R) (rb : R ≤ f.cap) (ml : f.low ≤ μ) (mu : μ ≤ f.high)
    (tl : m.L ≤ θ) (tu : θ ≤ m.U) :
    ∃ z w, Ideal m R (μ*R) (θ*m.ρ) z w := by
  let p : ℚ := m.x.i
  let q : ℚ := m.y.i
  let z : ℚ := 1+((q-μ)*R-(q-θ)*m.ρ)/spanWidth m
  let w : ℚ := 1+((μ-p)*R-(θ-p)*m.ρ)/spanWidth m
  have dz := g.width.ne'
  have tm : t*spanWidth m ≤ q-μ := g.upper.trans (sub_le_sub_left mu _)
  have tn : t*spanWidth m ≤ μ-p := g.lower.trans (sub_le_sub_right ml _)
  have lo : m.x.lo ≤ z := lowBound g.width g.mass ra g.share g.reserve tm
    ((sub_le_sub_left tl _).trans g.left) g.lowX
  have lw : m.y.lo ≤ w := lowBound g.width g.mass ra g.share g.reserve tn
    ((sub_le_sub_right tu _).trans g.right) g.lowY
  have sum : z+w = R+2-m.ρ := by
    dsimp [z,w,p,q]
    field_simp
    unfold spanWidth
    ring
  have hn : z ≤ m.x.hi ∧ w ≤ m.y.hi := by
    rcases g.maxes with ⟨a,b⟩|⟨a,b,h,k⟩
    · constructor
      · exact le_trans (by linarith only [sum,g.minY,lw,rb,g.reserve]) a
      · exact le_trans (by linarith only [sum,g.minX,lo,rb,g.reserve]) b
    · have D : spanWidth m = q-p := rfl
      constructor
      · apply le_trans _ h
        exact highBound g.width (g.mass.trans ra) rb g.slack g.reserve
          (by linarith only [D,tn]) (sub_nonneg.mpr (tu.trans b))
      · apply le_trans _ k
        exact highBound g.width (g.mass.trans ra) rb g.slack g.reserve
          (by linarith only [D,tm]) (sub_nonneg.mpr (a.trans tl))
  refine ⟨z,w,⟨lo,hn.1⟩,⟨lw,hn.2⟩,sum,?_⟩
  dsimp [z,w,p,q]
  field_simp
  unfold spanWidth
  ring

theorem Guard.endpoints {f : Region} {m : Step} {t c θ : ℚ} (g : Guard f m t c)
    (tl : m.L ≤ θ) (tu : θ ≤ m.U) : Corners f m (θ*m.ρ) :=
  ⟨g.corner le_rfl g.cap le_rfl g.ordered tl tu,
   g.corner g.cap le_rfl le_rfl g.ordered tl tu,
   g.corner le_rfl g.cap g.ordered le_rfl tl tu,
   g.corner g.cap le_rfl g.ordered le_rfl tl tu⟩

#print axioms Guard.endpoints
end SunAffine
