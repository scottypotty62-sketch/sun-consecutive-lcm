import SunFour

/-! # Explicit baseline and its bounds for the four-site endgame -/

namespace SunFour

theorem ceilBounds (x d : ℕ) (hd : 0 < d) :
    x ≤ d*((x+d-1)/d) ∧ d*((x+d-1)/d) < x+d := by
  have h := Nat.mod_add_div (x+d-1) d
  have r := Nat.mod_lt (x+d-1) hd
  omega

def baseline (F K p D L U N : ℕ) : Endgame :=
  ⟨F,p,D,L,U,N,L+1+((2*K-(2*(p+D)+1))*N+2*D-1)/(2*D),
     L+1+((2*p+1)*N+2*D-1)/(2*D)⟩

/-- This is the closed-form choice from the construction.  The last
hypothesis follows from the cutoff using any lower bound on D. -/
theorem ready {F K p D L U N : ℕ} (hd : 2 ≤ D) (hk : p+D+1 ≤ K)
    (cut : (L+2)*D + K*N ≤ U*D) :
    Ready (baseline F K p D L U N) K := by
  let j := 2*K-(2*(p+D)+1)
  have h : j+(2*(p+D)+1) = 2*K := by unfold j; omega
  have h' : j*N+(2*(p+D)+1)*N = 2*K*N := by rw [← Nat.add_mul,h]
  obtain ⟨a₁,a₂⟩ := ceilBounds (j*N) (2*D) (by omega)
  obtain ⟨b₁,b₂⟩ := ceilBounds ((2*p+1)*N) (2*D) (by omega)
  refine ⟨hd,hk,?_,?_,?_,?_⟩
  · dsimp [baseline]
    linarith only [b₁]
  · dsimp [baseline]
    linarith only [b₂,cut]
  · dsimp [baseline]
    linarith only [a₁,h']
  · dsimp [baseline]
    linarith only [a₂,h',cut]

/-- Both virtual quantities fit the budgets used before the descent. -/
theorem baselineBounds {K : ℕ} {f : Endgame} (h : Ready f K) :
    f.T ≤ 2*f.U ∧ f.Z ≤ K*f.T := by
  obtain ⟨hd,hk,_,hb,_,ha⟩ := h
  have h₁ := Nat.mul_le_mul_right f.N (show 2*f.p+1 ≤ 2*K by omega)
  have b : f.b₀ ≤ f.U := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*f.D by omega)
    omega
  have a : f.a₀ ≤ f.U := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*f.D by omega)
    omega
  have step := Nat.mul_le_mul_left f.D (show f.b₀ ≤ f.T by unfold Endgame.T; omega)
  have top := Nat.mul_le_mul_right f.T hk
  constructor
  · unfold Endgame.T
    omega
  · unfold Endgame.Z
    have half : f.T / 2 ≤ f.T := by omega
    linarith only [step,top,half]

/-- A smaller upper envelope than the full rectangle of totals. -/
theorem envelope {F K p D L U N : ℕ} (hd : 2 ≤ D) (hk : p+D+1 ≤ K) :
    ((baseline F K p D L U N).T+N)*D < (2*L+4)*D+K*N := by
  let j := 2*K-(2*(p+D)+1)
  have h : j+(2*(p+D)+1) = 2*K := by unfold j; omega
  have h' : j*N+(2*(p+D)+1)*N = 2*K*N := by rw [← Nat.add_mul,h]
  have a := (ceilBounds (j*N) (2*D) (by omega)).2
  have b := (ceilBounds ((2*p+1)*N) (2*D) (by omega)).2
  dsimp [Endgame.T,baseline]
  linarith only [a,b,h']

#print axioms SunFour.envelope
#print axioms SunFour.ready
#print axioms SunFour.baselineBounds
end SunFour
