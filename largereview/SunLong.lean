import LongLayout
import SunInitial
import SunSelection
import SunFill

/-!
# The full sum characterization for every length at least 4096

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The arithmetic, slot choices, slope and reserve choices are all internal.
There is no prior assumption on the target except the lower endpoint
or, for the block theorem, the factorial threshold.
-/

namespace SunLong
open SunSchedule SunTotals
set_option maxHeartbeats 850000
set_option maxRecDepth 5000

variable {k l n q : ℕ}

theorem allowance (k l : ℕ) (q1 : 1 ≤ q) (q2 : q ≤ 31) :
    256*(charge k l+rest k l) ≤ star k l / q := by
  apply (Nat.le_div_iff_mul_le q1).mpr
  calc
    _ ≤ 256*(charge k l+rest k l)*31 := Nat.mul_le_mul_left _ q2
    _ = total k l := by unfold total; ring
    _ ≤ _ := (round_star k l).1.le

theorem block (hk : 4096 ≤ k) (hn : k.factorial ≤ n) :
    ∀ G₀, SunBlock.Block k n G₀ := by
  obtain ⟨l,h⟩ := find_scale hk
  obtain ⟨r,q,fixed,hr,q1,q2,round,unique,bound,size,already,guarded,cost⟩ :=
    SunStart.selection hk hn l h.lo h.hi (star k l) h.star_pos (round_star k l).2.2 h.star_le
  let s := star k l / q
  have sa : s ≤ star k l := Nat.div_le_self _ _
  obtain ⟨p⟩ := h.plan hr fixed unique bound size sa
  let slots := layout (common k) (radix l) p.z p.ds p.ms
  obtain ⟨ext,perm,allow,guard,extSize,extMoment⟩ :=
    SunFill.extend (k:=k) (r:=r) (fixed:=fixed) (ss:=slots) p.fresh p.bound already guarded
  let b := mass ext + mass (base slots)
  let c := moment ext + moment (base slots)
  have extra : mass (base slots) ≤ slots.length + 3*period k l :=
    layout_cost p.ready p.size p.ms
  change mass fixed ≤ charge k l + k*Nat.sqrt ((k-1).factorial) at cost
  have cap : 256*(charge k l+rest k l) ≤ s := allowance _ _ q1 q2
  unfold rest at cap
  have sb : 256*b ≤ s := by unfold b; omega
  have st : period k l ≤ s := by omega
  have start := SunInitial.inside hk sb st (show c ≤ k*b from extMoment) round.1 round.2
  have bsum : b + (s-b) = s := Nat.add_sub_of_le (by omega)
  refine SunBlock.build ext (by omega) hr p.ready p.size p.valid start perm allow p.flex guard ?_ ?_
  · exact bsum.le.trans (sa.trans h.star_le)
  · change (n:ℤ) = ↑((b+(s-b))*r) + ↑(moment ext) + ↑(moment (base slots)) +
      ↑(period k l/2 : ℕ) + ((n:ℤ) - ↑(s*r) - ↑c - ↑(period k l/2 : ℕ))
    rw [bsum]
    unfold c
    rw [Nat.cast_add]
    ring

theorem blocks (hk : 4096 ≤ k) : SunExact.BlockAt k := fun _ hn => block hk hn _

theorem exact_large (hk : 4096 ≤ k) : SunExact.ExactAt k :=
  SunExact.from_blocks (by omega) (blocks hk)

#print axioms SunLong.block
#print axioms SunLong.exact_large
end SunLong
