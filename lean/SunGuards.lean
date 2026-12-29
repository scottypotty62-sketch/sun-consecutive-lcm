import SunFold
import TailStatement

/-!
# Effective rank, capacity and radix tests

The supplied capacities appear as a short exterior list. All other
indices request the same central cap. A successful test suffices for
the quantified rank hypotheses and the admissibility of all digits.
-/
namespace SunTail

def radixCheck (k G z : ℕ) : ℕ → List ℕ → Bool
  | P, [] => decide (2 ≤ z ∧ z < k ∧ multiple z * P ∣ G)
  | P, b::bs => decide (2 ≤ b ∧ multiple (2*b-1)*P ∣ G) && radixCheck k G z (b*P) bs

theorem radix_ok {k G z P : ℕ} {bs : List ℕ}
    (h : radixCheck k G z P bs = true) : Radices k G z P bs := by
  induction bs generalizing P with
  | nil =>
    simp only [radixCheck,decide_eq_true_eq] at h
    exact ⟨h.1,h.2.1,fun _ a b => (mul_dvd_mul (multiple_div a b) (dvd_refl P)).trans h.2.2⟩
  | cons b bs ih =>
    simp only [radixCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [Radices]
    exact ⟨h.1.1,fun i a c => (mul_dvd_mul
      (multiple_div a (by omega : i ≤ 2*b-1)) (dvd_refl P)).trans h.1.2,ih h.2⟩

def caps (cs : List ℕ) (B i : ℕ) : ℕ := cs.getD i B

def rankCheck (k L pi : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | j, D::ds =>
    let M := (k-1).factorial
    let t := M / D
    decide (D ≤ (L-1).factorial * (k-L).factorial ∨
      k ≤ t ∧ tax k (L-1) ≤ t^(L-pi-j) ∧ D*t ≤ M) &&
      rankCheck k L pi (j+1) ds

theorem rank_ok {k L pi j : ℕ} {cs : List ℕ} (hk : 0 < k) (B : ℕ) (hn : k.primeCounting' ≤ pi)
    (h : rankCheck k L pi j cs = true) :
    ∀ i, i < cs.length → caps cs B i ≤ (L-1).factorial*(k-L).factorial ∨
      ∃ t : ℕ, k ≤ t ∧ SunRank.E k L ≤ t^(L-k.primeCounting'-(j+i)) ∧
        caps cs B i * t ≤ (k-1).factorial := by
  induction cs generalizing j with
  | nil => simp
  | cons C cs ih =>
    simp only [rankCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    intro i hi
    cases i with
    | zero =>
      rcases h.1 with low | ⟨big,cut,dv⟩
      · exact Or.inl low
      · exact Or.inr ⟨_,big,(tax_bound hk L).trans (cut.trans
          (Nat.pow_le_pow_right (hk.trans_le big) (by omega))),dv⟩
    | succ i =>
      rw [show j+(i+1) = j+1+i by omega]
      have le : i < cs.length := Nat.lt_of_succ_lt_succ hi
      simpa only [caps,List.getD_cons_succ] using ih h.2 i le

theorem cap_tests {k L : ℕ} {cs : List ℕ} (B : ℕ) (hk : 0 < k)
    (h : rankCheck k L (census k) 0 cs = true) :
    SunRank.Tests k L cs.length (caps cs B) := by
  simpa only [SunRank.Tests,Nat.zero_add] using rank_ok hk B (census_ok k) h

theorem cap_after {cs : List ℕ} {i : ℕ} (B : ℕ) (h : cs.length ≤ i) :
    caps cs B i = B := by
  simp only [caps,List.getD,List.getElem?_eq_none h,Option.getD_none]

end SunTail
#print axioms SunTail.cap_tests
#print axioms SunTail.radix_ok
