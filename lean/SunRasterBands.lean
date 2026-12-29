import SunPanels
import SunRasterStep
import SunBands14

/-!
# Kernel bridge for certified moment intervals

Both grids may have a nontrivial scale. The panel certificate adds the
two words after the contribution of the fixed coefficients. The endpoints
of the actual intervals are checked against these unshifted quotients.
-/
namespace SunRaster
open SunRows SunSupports SunBands Finset

def circle (lo hi : ℕ) := ((1 <<< (hi-lo))-1 : ℕ) <<< lo

theorem bit_circle {lo hi i : ℕ} (hl : lo ≤ i) (hu : i < hi) :
    (circle lo hi).testBit i = true := by
  rw [circle, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

def window (w : ℕ) (p : Panels) (b : ℕ × ℕ) : Bool :=
  let lo := (b.1-w)/p.q
  let hi := (b.2-w)/p.q
  let c := circle lo hi
  w + p.q*lo == b.1 && w + p.q*hi == b.2 && c &&& p.goal == c

theorem represent {w L H Z : ℕ} {p : Panels} {b : ℕ × ℕ}
    (ok : p.ok L H = true)
    (test : window w p b = true)
    (low : b.1 ≤ Z) (high : Z < b.2) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧
      Z = w + p.off + p.d*x + p.q*y := by
  have hq := ok
  simp only [Panels.ok,Bool.and_eq_true,decide_eq_true_eq] at hq
  have pos := hq.1.1
  simp only [window,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨a,c⟩,mask⟩ := test
  have lw : w ≤ Z := (Nat.le_add_right _ _).trans (a.le.trans low)
  rw [← a] at low
  rw [← c] at high
  have bot : (b.1-w)/p.q ≤ (Z-w)/p.q := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    rw [Nat.mul_comm]
    omega
  have top : (Z-w)/p.q < (b.2-w)/p.q := by
    apply (Nat.div_lt_iff_lt_mul pos).mpr
    rw [Nat.mul_comm]
    omega
  have goal := inside mask (bit_circle bot top)
  obtain ⟨x,y,u,v,e⟩ := Panels.apply ok (Nat.mod_lt (Z-w) pos) goal
  have eq := Nat.mod_add_div (Z-w) p.q
  exact ⟨x,y,u,v,by omega⟩

def guardTest {k : ℕ} (P R : ℕ) (need : Fin k → ℕ) : Prop :=
  ∀ p : Fin k, p.val.Prime → ∀ i : Fin k,
    Nat.gcd P (p.val ^ Nat.log p.val k) ∣ R + i.val →
    p.val ^ (Cap i).factorization p.val ∣ need i

instance {k : ℕ} (P R : ℕ) (need : Fin k → ℕ) :
    Decidable (guardTest P R need) := by unfold guardTest; infer_instance

def Inputs {k : ℕ} (T P R S w l r : ℕ) (need a : Fin k → ℕ)
    (L H : Grid) (p : Panels) : Prop :=
  (0 < P ∧ R < P ∧ guardTest P R need ∧ S ≤ (k-1).factorial ∧ S*P ∣ T) ∧
  (∀ i : Fin k, Legal need i (a i)) ∧
  L.sites.all (menu need a l p.d) = true ∧
  H.sites.all (menu need a r p.q) = true ∧
  (ids l L.sites ++ ids r H.sites).Nodup ∧
  (∑ i, a i) + p.d*L.t + p.q*H.t = S ∧
  (∑ i, a i * i.val) + p.d*(l*L.t) + p.q*(r*H.t) = w + p.off

instance {k : ℕ} (T P R S w l r : ℕ) (need a : Fin k → ℕ)
    (L H : Grid) (p : Panels) : Decidable (Inputs T P R S w l r need a L H p) := by
  unfold Inputs; infer_instance

theorem bands {k T P R S w l r : ℕ} {need a : Fin k → ℕ}
    {L H : Grid} {p : Panels} {xs : List (ℕ × ℕ)}
    (gl : L.ok = true) (gh : H.ok = true)
    (valid : Inputs T P R S w l r need a L H p)
    (ok : p.ok L.out H.out = true) (all : xs.all (window w p) = true) :
    Band k T P R S xs := by
  obtain ⟨⟨hp,hr,guard,sm,dv⟩,base,ls,hs,nd,sum,mom⟩ := valid
  have cond : Conditions T P R S need :=
    ⟨hp,hr,fun p pr hi => guard ⟨p,hi⟩ pr,sm,dv⟩
  intro b hb
  apply run_of_span cond
  intro Z lo hi
  obtain ⟨x,y,u,v,e⟩ := represent ok (List.all_eq_true.mp all b hb) lo hi
  have good := two gl gh base ls hs nd u v
  rw [sum] at good
  rw [e,← mom]
  convert good using 1
  ring

end SunRaster
#print axioms SunRaster.bands
