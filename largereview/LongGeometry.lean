import LongEdges

/-!
# Legality of a uniform pair

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The same center and radius work at every step. Exact rational
comparisons prove all the inequalities of the schedule interface.
-/

namespace SunLong
open SunSchedule SunNets

set_option maxHeartbeats 900000
set_option maxRecDepth 5000

def region (k A : ℕ) : Region := ⟨A,(k:ℚ)/2,(k:ℚ)/200⟩
def nextCap (X A : ℕ) := 128*A/X
def residual (X A : ℕ) : ℚ := 127*(A:ℚ)/X
def pairAt (k A p q X V W₁ W₂ D₁ D₂ : ℕ) : Pair :=
  ⟨p,q,X,V,W₁,W₂,D₁,D₂,128,residual X A,(k:ℚ)/2,region k (nextCap X A)⟩

theorem shares {k gap d V A ρ : ℚ} (k0 : 0 ≤ k) (a0 : 0 ≤ A)
    (v0 : 0 ≤ V) (r0 : 0 ≤ ρ) (low : k/100 ≤ gap) (high : gap ≤ k/2)
    (wide : d ≤ k) (rv : 1000*ρ ≤ A) (av : 1000*V ≤ A) :
    d*V ≤ (gap - k/200)*(A/2)-gap*ρ := by
  have a := mul_le_mul_of_nonneg_right low a0
  have b := mul_le_mul_of_nonneg_right high r0
  have c := mul_le_mul_of_nonneg_right wide v0
  have e := mul_le_mul_of_nonneg_left rv k0
  have f := mul_le_mul_of_nonneg_left av k0
  linarith only [a,b,c,e,f,mul_nonneg k0 a0]

theorem residual_ok {X A V : ℕ} (hx : 127000 ≤ X) (lo : X ≤ V) (am : 1000*V ≤ A) :
    2 ≤ residual X A ∧ (X:ℚ) * residual X A = (128-1)*(A:ℚ) ∧
    1000*residual X A ≤ (A:ℚ) := by
  have xp : 0 < (X:ℚ) := by exact_mod_cast (show 0 < X by omega)
  have res : 2 ≤ residual X A := by
    apply (le_div_iff₀ xp).mpr
    exact_mod_cast (show 2*X ≤ 127*A by omega)
  have eq : (X:ℚ) * residual X A = (128-1)*(A:ℚ) := by
    unfold residual
    field_simp
    ring
  refine ⟨res,eq,?_⟩
  have size : (127000:ℚ) ≤ X := by exact_mod_cast hx
  have d := mul_le_mul_of_nonneg_right size (show 0 ≤ residual X A by linarith only [res])
  linarith only [eq,d]

theorem legal {k A p q X V W₁ W₂ D₁ D₂ : ℕ}
    (hk : 0 < k) (xp : 127000 ≤ X) (xv : X ≤ V) (av : 1000*V ≤ A)
    (pl : 100*p ≤ 49*k) (qr : 51*k ≤ 100*q) (qk : q < k)
    (net₁ : Cover X V W₁ D₁) (net₂ : Cover X V W₂ D₂)
    (w₁ : X*A ≤ W₁) (w₂ : X*A ≤ W₂) :
    Legal (region k A) (pairAt k A p q X V W₁ W₂ D₁ D₂) := by
  obtain ⟨res,goal,rv⟩ := residual_ok xp xv av
  have a0 : (0:ℚ) ≤ A := Nat.cast_nonneg _
  have k0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  have v0 : (0:ℚ) ≤ V := Nat.cast_nonneg _
  have p0 : (0:ℚ) ≤ p := Nat.cast_nonneg _
  have p1 : 100*(p:ℚ) ≤ 49*(k:ℚ) := by exact_mod_cast pl
  have q1 : 51*(k:ℚ) ≤ 100*(q:ℚ) := by exact_mod_cast qr
  have q2 : (q:ℚ) ≤ k := by exact_mod_cast qk.le
  have r0 : 0 ≤ residual X A := by linarith only [res]
  have av' : 1000*(V:ℚ) ≤ A := by exact_mod_cast av
  have wide : (q:ℚ)-p ≤ k := by linarith only [q2,p0]
  have xpos : 0 < X := by omega
  have low : nextCap X A * X ≤ 128*A := Nat.div_mul_le_self .. 
  have high : 128*A < (nextCap X A+1)*X := (Nat.div_lt_iff_lt_mul xpos).mp (Nat.lt_succ_self _)
  refine ⟨xpos,by norm_num [pairAt],res,goal,?_,?_,(show p < q by omega),?_,?_,?_,?_,?_,?_,?_,
    net₁,net₂,?_,?_⟩
  · simp only [pairAt,region]
    exact_mod_cast low
  · simp only [pairAt,region]
    exact_mod_cast high
  · simp only [pairAt,region]
    exact abs_le.mpr ⟨by linarith only [p0],by linarith only [p1,k0]⟩
  · simp only [pairAt,region]
    exact abs_le.mpr ⟨by linarith only [q1,k0],by linarith only [q2]⟩
  · simp only [pairAt,region]
    linarith only [k0]
  · simp only [pairAt,region]
    linarith only [k0,p1]
  · simp only [pairAt,region]
    linarith only [k0,q1]
  · simp only [pairAt,region]
    rw [sub_right_comm ((k:ℚ)/2)]
    exact shares k0 a0 v0 r0 (by linarith only [p1]) (by linarith only [p0]) wide rv av'
  · simp only [pairAt,region]
    exact shares k0 a0 v0 r0 (by linarith only [q1]) (by linarith only [q2]) wide rv av'
  · simp only [pairAt,region]
    exact_mod_cast w₁
  · simp only [pairAt,region]
    exact_mod_cast w₂

theorem terminal {k T A : ℕ} (a : 2*k*A+2 ≤ T) : Valid k T (region k A) [] := by
  have k0 : (0:ℚ) ≤ k := Nat.cast_nonneg _
  exact ⟨a,by simp only [region]; linarith only [k0],by simp only [region]; linarith only [k0]⟩

#print axioms SunLong.legal
end SunLong
