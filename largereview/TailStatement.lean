import TailAPI
import TailScalar
import SunRankStart

/-!
# Interface for the two-region construction

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The only geometric obligation outside the bridge is the capacity count
at each end. The remaining checks concern lengths and integer data.
-/

namespace SunTail

def Finish : Prop :=
  ∀ {k ell L s g J z S : ℕ} {bs : List ℕ} {D : ℕ → ℕ},
    50 ≤ k → 2^ell ≤ k → k < 2^(ell+1) →
    100*L ≤ 39*k → 0 < s → 0 < g → 0 < J →
    bs.length+1+k.primeCounting'+2*s ≤ k/2 →
    2*J+g-1+k.primeCounting'+2*s+2*(bs.length+1) ≤ k →
    Radices k (SunExact.G k) z 1 bs →
    0 < S → (Finset.Icc 1 31).lcm id ∣ S → S ≤ (k-1).factorial →
    992*(k+3*(bs.prod*z)+SunLong.charge k ell+k.primeCounting'*Nat.sqrt ((k-1).factorial)) ≤ S →
    (∀ {r : ℕ}, 0 < r → ∀ H : ℕ → Fin k, SunStart.Maxima r H →
      Enough k L s r (SunStart.occupied H) D) →
    (∀ i : ℕ, s ≤ i → i < s+J → D i ≤ (k/2).factorial*(k-1-k/2).factorial) →
    (∀ d : ℕ, d ∈ [1,2,4,8,16] →
      Scalar k (SunExact.G k) (bs.prod*z) s g J D 0 (S/d)) →
    SunExact.ExactAt k

#print axioms SunTail.Finish
end SunTail
