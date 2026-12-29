import TailPlace
import TailShares

/-!
# The outer region, transition and nested regions

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
For each nested pair the radius is one quarter of its width. The
structure Frame ensures the next pair contains the previous one.
-/

namespace SunTail.Frame
open SunSchedule

set_option maxHeartbeats 900000
set_option maxRecDepth 5000

variable {k s g J i A X V f : ℕ}

def center (b : Frame k s g J) (i : ℕ) : ℚ :=
  if i < s then (k:ℚ)/2 else ((b.p i:ℚ)+b.q i)/2

def radius (b : Frame k s g J) (i : ℕ) : ℚ :=
  if i < s then (k:ℚ)/20 else ((b.q i:ℚ)-b.p i)/4

def reach (b : Frame k s g J) (i : ℕ) : ℚ :=
  if i < s then (if i+1 < s then (k:ℚ)/2 else k)
  else ((b.q (i+1):ℚ)-b.p (i+1))/2

def stage (b : Frame k s g J) (i A : ℕ) : Region :=
  ⟨A,b.center i,b.radius i⟩

theorem stage_first (b : Frame k s g J) (sp : 0 < s) (A : ℕ) :
    b.stage 0 A = ⟨A,(k:ℚ)/2,(k:ℚ)/20⟩ := by
  simp only [stage,center,radius,if_pos sp]

theorem coordinates (b : Frame k s g J) (hi : i ≤ s+J) :
    0 ≤ (b.p i:ℚ) ∧ (b.p i:ℚ) ≤ b.q i ∧ (b.q i:ℚ) ≤ k := by
  obtain ⟨p,q⟩ := b.order i hi
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast p.le,by exact_mod_cast q.le⟩

theorem within (b : Frame k s g J) (hi : i ≤ s+J) :
    0 ≤ b.center i - b.radius i ∧ b.center i + b.radius i ≤ k ∧ 0 ≤ b.radius i := by
  by_cases a : i < s
  · have z : (0:ℚ) ≤ k := Nat.cast_nonneg _
    simp only [center,radius,if_pos a]
    exact ⟨by linarith,by linarith,by linarith⟩
  · obtain ⟨p,q,w⟩ := b.coordinates hi
    simp only [center,radius,if_neg a]
    exact ⟨by linarith,by linarith,by linarith⟩

theorem in_block (b : Frame k s g J) (hi : i ≤ s+J) :
    0 ≤ b.center i ∧ b.center i ≤ k := by
  obtain ⟨a,c,d⟩ := b.within hi
  exact ⟨by linarith only [a,d],by linarith only [c,d]⟩

theorem outer_cast (b : Frame k s g J) (a : i < s) :
    100*(b.p i:ℚ) ≤ 39*(k:ℚ) ∧ 61*(k:ℚ) ≤ 100*(b.q i:ℚ) := by
  obtain ⟨p,q⟩ := b.outer i a
  exact ⟨by exact_mod_cast p, by exact_mod_cast q⟩

theorem gaps (b : Frame k s g J) (hi : i < s+J) :
    0 ≤ b.center i - b.radius i - b.p i ∧ 0 ≤ (b.q i:ℚ)-b.center i - b.radius i := by
  by_cases a : i < s
  · have z : (0:ℚ) ≤ k := Nat.cast_nonneg _
    obtain ⟨p,q⟩ := b.outer_cast a
    simp only [center,radius,if_pos a]
    exact ⟨by linarith,by linarith⟩
  · have e := (b.coordinates hi.le).2.1
    simp only [center,radius,if_neg a]
    exact ⟨by linarith,by linarith⟩

theorem distances (b : Frame k s g J) (hi : i < s+J) :
    |(b.p i:ℚ)-b.center (i+1)| ≤ b.reach i ∧
    |(b.q i:ℚ)-b.center (i+1)| ≤ b.reach i := by
  obtain ⟨p,q,w⟩ := b.coordinates hi.le
  rw [abs_le,abs_le]
  by_cases a : i < s
  · by_cases next : i+1 < s
    · simp only [center,reach,if_pos a,if_pos next]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
    · obtain ⟨z,t⟩ := b.in_block (show i+1 ≤ s+J from hi)
      simp only [reach,if_pos a,if_neg next]
      exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  · obtain ⟨l,r⟩ := b.nested i (by omega) hi
    have c : (b.p (i+1):ℚ) ≤ b.p i := by exact_mod_cast l
    have d : (b.q i:ℚ) ≤ b.q (i+1) := by exact_mod_cast r
    simp only [center,reach,if_neg a,if_neg (show ¬ i+1 < s by omega)]
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem reaches (b : Frame k s g J) (hi : i < s+J) (jp : 0 < J)
    (h : Step k s g i A X V f) :
    b.reach i ≤ f * b.radius (i+1) := by
  obtain ⟨_,_,_,e⟩ := h
  by_cases a : i < s
  · rw [if_pos a] at e
    obtain ⟨_,_,shrink⟩ := e
    by_cases next : i+1 < s
    · rw [if_pos next] at shrink
      have lower : (10:ℚ) ≤ f := by exact_mod_cast shrink
      have m := mul_le_mul_of_nonneg_right lower (Nat.cast_nonneg (α:=ℚ) k)
      simp only [reach,radius,if_pos a,if_pos next]
      linarith only [m]
    · rw [if_neg next] at shrink
      have w := b.wide (i+1) (by omega) (by omega)
      have gw : b.p (i+1)+g ≤ b.q (i+1) := by omega
      have gap : (b.p (i+1):ℚ)+g ≤ b.q (i+1) := by exact_mod_cast gw
      have low : 4*(k:ℚ) ≤ (g:ℚ)*f := by exact_mod_cast shrink
      have m := mul_le_mul_of_nonneg_right gap (Nat.cast_nonneg (α:=ℚ) f)
      simp only [reach,radius,if_pos a,if_neg next]
      linarith only [m,low]
  · rw [if_neg a] at e
    obtain ⟨rfl,_⟩ := e
    simp only [reach,radius,if_neg a,if_neg (show ¬ i+1 < s by omega)]
    norm_num
    linarith

theorem shares (b : Frame k s g J) (hi : i < s+J) (h : Step k s g i A X V f) :
    ((b.q i:ℚ)-b.p i)*V ≤ (b.center i-b.radius i-b.p i)*((A:ℚ)/2) -
      (b.center (i+1)-b.p i)*rho X f A ∧
    ((b.q i:ℚ)-b.p i)*V ≤ ((b.q i:ℚ)-b.center i-b.radius i)*((A:ℚ)/2) -
      ((b.q i:ℚ)-b.center (i+1))*rho X f A := by
  obtain ⟨xp,fp,res,e⟩ := h
  obtain ⟨pr,eq⟩ := rho_bounds xp fp res
  have r0 : 0 ≤ rho X f A := by linarith only [pr]
  obtain ⟨p,q,w⟩ := b.coordinates hi.le
  obtain ⟨z,t⟩ := b.in_block (show i+1 ≤ s+J from hi)
  by_cases a : i < s
  · rw [if_pos a] at e
    obtain ⟨v,x,_⟩ := e
    obtain ⟨pk,qk⟩ := b.outer_cast a
    simp only [center,radius,if_pos a]
    exact outer_shares (Nat.cast_nonneg _) (Nat.cast_nonneg _) r0 p pk qk w z t
      (by exact_mod_cast v) (outer_reserve xp fp res x)
  · rw [if_neg a] at e
    obtain ⟨rfl,v,x⟩ := e
    have c := b.wide i (by omega) hi
    have d := Nat.mul_le_mul_left X c
    rw [Nat.mul_add] at d
    have l : 16*k + X*b.p i ≤ X*b.q i := by omega
    have m : 16*(k:ℚ)+(X:ℚ)*b.p i ≤ (X:ℚ)*b.q i := by exact_mod_cast l
    have safe : 16*(k:ℚ) ≤ (X:ℚ)*((b.q i:ℚ)-b.p i) := by rw [mul_sub]; linarith only [m]
    have eq' : (X:ℚ)*rho X 2 A = (2-1)*(A:ℚ) := by simpa only [Nat.cast_ofNat] using eq
    simp only [center,radius,if_neg a]
    exact inner_shares eq' (by exact_mod_cast v) safe r0 p q w z t

#print axioms SunTail.Frame.shares
#print axioms SunTail.Frame.reaches
end SunTail.Frame
