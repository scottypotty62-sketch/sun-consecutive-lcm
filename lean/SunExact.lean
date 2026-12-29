import SunShort
import SunGrids
import SunIndependent

/-!
# One import graph, with the two outstanding obligations visible

This file joins the two submitted short proofs using distinct theorem names.
Short lengths are unconditional. The results called conditional below explicitly
require H3 and H4. Their standard axiom lists do not discharge those inputs.
-/

open OMA.S_mo_507228_c2 OMA.R_mo_507228_c2_R2
namespace SunExact

theorem short {k : ℕ} (h : 3 ≤ k) (hi : k ≤ 11) : ExactAt k := by
  by_cases h9 : k ≤ 9
  · obtain ⟨N,_,_,hN⟩ := OMA.shortH1 k h h9
    rw [threshold_eq h hN] at hN
    exact hN
  · exact exact_of_tail h (fun n => OMA.shortH2 k n (by omega) hi)

theorem conditional (rows : H3) (large : H4) : Question :=
  OMA.R_mo_507228_c2_R2.main OMA.shortH1 OMA.shortH2 rows large

theorem conditional_exact (rows : H3) (large : H4) (k : ℕ) (hk : 3 ≤ k) :
    ExactAt k := by
  obtain ⟨N,_,hN⟩ := (conditional rows large k hk).2
  rw [threshold_eq hk hN] at hN
  exact hN

theorem from_lengths (small : ∀ k : ℕ, 12 ≤ k → k ≤ 22 → SunRows.Cover k)
    (large : ∀ k : ℕ, 23 ≤ k → BlockAt k) (k : ℕ) (hk : 3 ≤ k) : ExactAt k :=
  conditional_exact small (by_blocks large) k hk

end SunExact

#print axioms SunExact.short
#print axioms SunExact.conditional
#print axioms SunExact.conditional_exact
#print axioms SunExact.from_lengths
