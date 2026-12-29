import TailLayout
import SunShortInit
import SunFill

/-!
# The scalar-to-sum theorem for any length at least 50

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
All geometric choices are internal. The caller supplies the rank
bounds and the scalar certificates for five initial caps.
-/

namespace SunTail
open SunLong SunSchedule SunTotals SunStart

set_option maxHeartbeats 900000
set_option maxRecDepth 5500

theorem split_cost {q S A : ℕ} (lo : 1 ≤ q) (hi : q ≤ 31) (cost : 992*A ≤ S) :
    32*A ≤ S/q := by
  refine (Nat.le_div_iff_mul_le lo).mpr ?_
  calc
    _ ≤ 32*A*31 := Nat.mul_le_mul_left _ hi
    _ = 992*A := by ring
    _ ≤ S := cost

theorem finish : Finish := by
  intro k ell L s g J z S bs D hk lo hi ls sp gp jp slots pairs rad pos div lim start rank nest plan
  apply SunExact.from_blocks (by omega)
  intro n hn
  obtain ⟨r,q,H,mx,hr,q1,q2,round,unique,bound,size,already,guarded,cost⟩ :=
    ranked_selection hk hn ell lo hi S pos div lim
  let F := occupied H
  have count : F.card ≤ k.primeCounting' := by
    unfold F
    rw [← occupied_rows]
    exact (List.toFinset_card_le _).trans (by rw [List.length_map]; exact size)
  obtain ⟨p⟩ := place ls gp jp (by omega : bs.length+1+F.card+2*s ≤ k/2)
    (by omega) rad (rank hr H mx) nest
  obtain ⟨d,hd,sd,ds⟩ := SunInitial.cap q1 q2 div
  have cm : Common k r (SunExact.G k) F := free_modulus hr mx
  obtain ⟨w⟩ := p.certify (rows H) unique bound (occupied_rows H) sp jp cm (plan d hd)
  let ss := layout (SunExact.G k) z w.j w.ds w.ms
  obtain ⟨ext,perm,allow,guard,extSize,extMoment⟩ :=
    SunFill.extend (k:=k) (r:=r) (fixed:=rows H) (ss:=ss) w.fresh w.bound already guarded
  let b := mass ext + mass (base ss)
  let c := moment ext + moment (base ss)
  have extra : mass (base ss) ≤ ss.length + 3*(bs.prod*z) := layout_cost w.ready w.period w.ms
  change mass (rows H) ≤ charge k ell + k.primeCounting'*Nat.sqrt ((k-1).factorial) at cost
  have budget := split_cost q1 q2 start
  have sb : 32*b ≤ S/q := by unfold b; omega
  have st : 96*(bs.prod*z) ≤ S/q := by omega
  have initial := SunInitial.short hk sb st (show c ≤ k*b from extMoment) round.1 round.2 sd ds
  have sum : b + (S/q-b) = S/q := Nat.add_sub_of_le (by omega)
  refine SunBlock.build ext hk hr w.ready w.period w.valid initial perm allow w.flex guard ?_ ?_ _
  · exact sum.le.trans ((Nat.div_le_self _ _).trans lim)
  · change (n:ℤ) = ↑((b+(S/q-b))*r) + ↑(moment ext) + ↑(moment (base ss)) +
      ↑(bs.prod*z/2 : ℕ) + ((n:ℤ) - ↑(S/q*r) - ↑c - ↑(bs.prod*z/2 : ℕ))
    rw [sum]
    unfold c
    rw [Nat.cast_add]
    ring

#print axioms SunTail.finish
end SunTail
