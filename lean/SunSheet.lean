import SunGuards
import SunPaths
import TailBridge

/-!
# A finite verifier for a complete length, including all target sums

A record is untrusted advice. One boolean covers the rank thresholds,
the cost of fixing the prime maxima, the availability of all final digits
and the five paths of divisor approximations. The soundness proof uses
the geometric construction and then the unconditional lower bound.
-/
namespace SunTail
set_option maxHeartbeats 1200000

structure Sheet where
  l : ℕ
  g : ℕ
  J : ℕ
  z : ℕ
  S : ℕ
  w : ℕ
  u : ℕ
  bs : List ℕ
  cs : List ℕ
  routes : List (ℕ × ℕ)

def reach (k : ℕ) := 39*k/100

def nested (k : ℕ) := (k/2).factorial * (k-1-k/2).factorial

def guard (k : ℕ) (p : Sheet) : Prop :=
  let L := reach k
  let s := p.cs.length
  let i := SunLong.index k p.l
  let M := (k-1).factorial
  let T := p.bs.prod*p.z
  let count := census k
  50 ≤ k ∧ 2^p.l ≤ k ∧ k < 2^(p.l+1) ∧
  100*L ≤ 39*k ∧ 0 < s ∧ 0 < p.g ∧ 0 < p.J ∧
  s+count ≤ L ∧
  p.bs.length+1+count+2*s ≤ k/2 ∧
  2*p.J+p.g-1+count+2*s+2*(p.bs.length+1) ≤ k ∧
  0 < p.S ∧ multiple 31 ∣ p.S ∧ p.S ≤ M ∧
  2^p.w ∣ M ∧ M < (p.u+1)*(p.u+1) ∧
  992*(k+3*T+max (i.factorial*(k-1-i).factorial) (M / 2^p.w) + count*p.u) ≤ p.S

instance (k : ℕ) (p : Sheet) : Decidable (guard k p) := by
  unfold guard
  dsimp only
  infer_instance

def check (k : ℕ) (p : Sheet) : Bool :=
  decide (guard k p) &&
  radixCheck k (modulus k) p.z 1 p.bs &&
  rankCheck k (reach k) (census k) 0 p.cs &&
  routes k (modulus k) (p.bs.prod*p.z) p.cs.length p.g p.J (p.l+1) p.S
    (caps p.cs (nested k)) [1,2,4,8,16] p.routes

theorem check_ok {k : ℕ} {p : Sheet} (h : check k p = true) : SunExact.ExactAt k := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,modulus_eq] at h
  obtain ⟨⟨⟨a,rad⟩,rank⟩,paths⟩ := h
  obtain ⟨hk,lo,hi,ext,ps,g,J,wide,slots,pairs,positive,div,lim,w,sq,cost⟩ := a
  have count := census_ok k
  have start := charge_le (l := p.l) w sq
  rw [multiple_eq] at div
  refine finish hk lo hi ext ps g J ?_ ?_ (radix_ok rad) positive div lim ?_ ?_ ?_
    (routes_ok hi.le paths)
  · exact (Nat.add_le_add_right (Nat.add_le_add_left count _) _).trans slots
  · exact (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_left count _) _) _).trans pairs
  · rw [Nat.add_assoc (k+3*(p.bs.prod*p.z))] at cost ⊢
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left start _)).trans cost
  · intro r hr H mx
    exact SunRank.enough hr mx (by omega) ((Nat.add_le_add_left count _).trans wide)
      (cap_tests _ (by omega) rank)
  · intro i si _
    exact (cap_after (nested k) si).le

def batch : ℕ → List Sheet → Bool
  | _, [] => true
  | k, p::ps => check k p && batch (k+1) ps

theorem batch_ok {k : ℕ} {ps : List Sheet} (h : batch k ps = true) :
    ∀ n : ℕ, k ≤ n → n < k+ps.length → SunExact.ExactAt n := by
  induction ps generalizing k with
  | nil => simp; intro n a b; omega
  | cons p ps ih =>
    simp only [batch,Bool.and_eq_true] at h
    intro n l u
    rw [List.length_cons] at u
    rcases l.eq_or_lt with rfl|low
    · exact check_ok h.1
    · exact ih h.2 n low (by omega)

end SunTail
#print axioms SunTail.check_ok
#print axioms SunTail.batch_ok
