import SunSmaller

/-! # Retaining the owners to rank free end sites -/
namespace SunStart
open Finset

def occupied {k : ℕ} (J : ℕ → Fin k) := k.primesBelow.image (fun p => (J p).val)

theorem occupied_rows {k : ℕ} (J : ℕ → Fin k) :
    ((rows J).map Prod.fst).toFinset = occupied J := by
  ext i
  simp [rows, Function.comp_def, owners, occupied]

theorem free_modulus {k r : ℕ} (pr : 0 < r) {J : ℕ → Fin k} (mx : Maxima r J)
    (i : Fin k) (free : i.val ∉ occupied J) :
    SunExact.G k ∣ SunBlock.available r i := by
  refine Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ?_
  apply OMA.R_mo_507228_c2_R2.free_divisor pr
  intro p hp pk
  refine ⟨J p,?_,mx p i⟩
  rintro h
  apply free
  rw [← h]
  exact mem_image_of_mem (fun p => (J p).val) (Nat.mem_primesBelow.mpr ⟨pk,hp⟩)

def RankedSelection (k n : ℕ) : Prop :=
  ∀ ell : ℕ, 2^ell ≤ k → k < 2^(ell+1) → ∀ s : ℕ, 0 < s →
    (Finset.Icc 1 31).lcm id ∣ s → s ≤ (k-1).factorial →
    ∃ r q : ℕ, ∃ J : ℕ → Fin k, Maxima r J ∧
      let fixed := rows J
      0 < r ∧ 1 ≤ q ∧ q ≤ 31 ∧
      (let S := s/q
       (2*r+k-1)*S ≤ 2*n ∧ 2*n ≤ (2*r+k+1)*S) ∧
      (fixed.map Prod.fst).Nodup ∧ (∀ x ∈ fixed, x.1 < k) ∧ fixed.length ≤ k.primeCounting' ∧
      (∀ i : Fin k, ∀ x, (i.val,x) ∈ fixed → 0 < x ∧ x ∣ SunBlock.cap i) ∧
      SunBlock.Protected k r fixed ∧
      (let h := k/2-1-2^(ell+1)/32
       let M := (k-1).factorial
       SunTotals.mass fixed ≤ max (h.factorial*(k-1-h).factorial)
         (M / 2^(M.factorization 2)) + k.primeCounting'*Nat.sqrt M)

theorem ranked_selection {k n : ℕ} (hk : 50 ≤ k) (hn : k.factorial ≤ n) : RankedSelection k n := by
  intro ell low high s ps div lim
  obtain ⟨r,q,pr,ql,qu,center,j,central⟩ :=
    position_lcm hk hn low high ps div lim
  obtain ⟨J,mx⟩ := choose_max (k := k) r (by omega)
  have align : J 2 = j := top_two pr high central (J 2) (mx 2 j)
  have count : (rows J).length ≤ k.primeCounting' := by
    rw [rows,List.length_map,Finset.length_toList]
    exact owner_exact J
  refine ⟨r,q,J,mx,pr,ql,qu,center,distinct J,all_lt J,count,fixed_goods J,
    protected_rows mx,?_⟩
  dsimp only
  apply cost_exact
  · rw [align]
    exact central.1
  · rw [align]
    exact central.2.1

end SunStart
#print axioms SunStart.ranked_selection
#print axioms SunStart.free_modulus
