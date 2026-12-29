import SunGapProof

/-!
# The two supported widths after lifting

The certificate lists four unaffected ranks. They need not turn out
to be the four actual extremes. The two middle ones certainly survive
when the outermost surviving positions are subsequently removed.
-/

namespace SunGaps
open Finset SunSpacing
set_option maxHeartbeats 1800000

def Lifted (A : Finset ℕ) (n d : ℕ) : Prop :=
  ∃ t D, d ≤ D ∧ Fresh A (four t D) ∧
    let C := A \ (four t D).toFinset
    ∃ p q r s, p ∈ C ∧ q ∈ C ∧ r ∈ C ∧ s ∈ C ∧
      p < q ∧ q < r ∧ r < s ∧ p+n ≤ s ∧ q+n ≤ r+2

private theorem unaffected {x : ℕ → ℕ} {A : Finset ℕ} {n a b i : ℕ}
    (mem : ∀ j ≤ n, x j ∈ A) (inc : ∀ l r, l < r → r ≤ n → x l < x r)
    (ha : x (a+1) = x a + 1) (hb : x (b+1) = x b + 1)
    (ab : a+2 ≤ b) (bn : b < n) (small : i ≤ n) (kept : away a b i = true) :
    x i ∈ A \ (four (x a) (x b-x a)).toFinset := by
  have ax := inc a b (by omega) (by omega)
  have eq : x a+(x b-x a)=x b := by omega
  simp only [away,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at kept
  have left : x i < x a ∨ x a + 1 < x i := by
    rcases kept.1 with l|r
    · exact Or.inl (inc i a l (by omega))
    · exact Or.inr (ha ▸ inc (a+1) i r small)
  have right : x i < x b ∨ x b + 1 < x i := by
    rcases kept.2 with l|r
    · exact Or.inl (inc i b l (by omega))
    · exact Or.inr (hb ▸ inc (b+1) i r small)
  refine mem_sdiff.mpr ⟨mem i small,?_⟩
  simp [four,eq]
  omega

private theorem interpret {n d m a b p q r s : ℕ} {x : ℕ → ℕ} {A : Finset ℕ}
    (mem : ∀ j ≤ n, x j ∈ A) (inc : ∀ l t, l < t → t ≤ n → x l < x t)
    (ok : Fit x m n) (done : test n d m a b p q r s = true) : Lifted A n d := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at done
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ab,bn⟩,sn⟩,pq⟩,qr⟩,rs⟩,hp⟩,hq⟩,hr⟩,hs⟩,ea⟩,eb⟩,sep⟩,wide⟩,wide'⟩ := done
  have ha := (ok a (by omega)).2 ea
  have hb := (ok b bn).2 eb
  have ra : x a ∈ starts A :=
    mem_filter.mpr ⟨mem a (by omega),ha ▸ mem (a+1) (by omega)⟩
  have rb : x b ∈ starts A :=
    mem_filter.mpr ⟨mem b (by omega),hb ▸ mem (b+1) (by omega)⟩
  have step := inc (a+1) b (by omega) (by omega)
  have h1 := ok.span (i:=a) (j:=b) (by omega) (by omega)
  have h2 := ok.span (i:=p) (j:=s) (by omega) sn
  have h3 := ok.span (i:=q) (j:=r) qr.le (by omega)
  have safe := fun i => unaffected (i:=i) mem inc ha hb ab bn
  refine ⟨x a,x b-x a,by omega,ends20 ra rb (by omega),x p,x q,x r,x s,
    safe p (by omega) hp,safe q (by omega) hq,safe r (by omega) hr,safe s sn hs,
    inc _ _ pq (by omega),inc _ _ qr (by omega),inc _ _ rs sn,by omega,by omega⟩

theorem lift {k n d : ℕ} {A : Finset ℕ} (cert : Covered k n d 0 (2^n))
    (many : n+1 ≤ A.card) (small : ∀ i ∈ A, i < k) : Lifted A n d := by
  obtain ⟨x,mem,inc⟩ := gather many
  obtain ⟨m,lo,ok⟩ := capture (n:=n) (x:=x) (fun i hi => inc i (i+1) (by omega) hi)
  obtain ⟨w,h⟩ := cert m (Nat.zero_le _) (by omega)
  have s := ok.span (i:=0) (j:=n) (Nat.zero_le n) le_rfl
  have sp := small _ (mem n le_rfl)
  rw [pos] at s
  simp only [verify,Bool.or_eq_true,decide_eq_true_eq] at h
  exact interpret mem inc ok (h.resolve_left (by omega))

#print axioms SunGaps.lift
end SunGaps
