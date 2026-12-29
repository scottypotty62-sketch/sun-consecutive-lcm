module
public import Sieve15BandData

/-!
# Whole quotient intervals from two sparse sets

A bit of the low word has form q j + r. The panel covering r allows
only translations j with that bit set. Each requested quotient is a
translation of a position certified by the high word.
-/

@[expose] public section

namespace SunFifteen

theorem included {m w i : Nat} (h : m &&& w = m) (bit : m.testBit i = true) :
    w.testBit i = true := by
  have a := congrArg (fun x => x.testBit i) h
  simpa only [Nat.testBit_and,bit,Bool.true_and] using a

theorem translated {w i : Nat} {xs : List Nat} (h : (moved w xs).testBit i = true) :
    ∃ j ∈ xs, ∃ y, w.testBit y = true ∧ i = j+y := by
  induction xs with
  | nil => simp [moved] at h
  | cons x xs ih =>
    simp only [moved,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
      Bool.and_eq_true,decide_eq_true_eq] at h
    rcases h with ⟨lo,bit⟩|h
    · exact ⟨x,List.mem_cons_self,_,bit,by omega⟩
    · obtain ⟨j,hj,y,hy,e⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem x hj,y,hy,e⟩

theorem assigned {r : Nat} {ps : List Panel} (bit : (masks ps).testBit r = true) :
    ∃ p ∈ ps, p.1.testBit r = true := by
  induction ps with
  | nil => simp [masks] at bit
  | cons p ps ih =>
    rw [masks,Nat.testBit_or,Bool.or_eq_true] at bit
    rcases bit with h|h
    · exact ⟨p,List.mem_cons_self,h⟩
    · obtain ⟨a,ha,v⟩ := ih h
      exact ⟨a,List.mem_cons_of_mem p ha,v⟩

theorem panels_hit {q L H target r a : Nat} {ps : List Panel}
    (ok : panelsOK q L H target ps = true)
    (hr : r < q) (hit : target.testBit a = true) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧ r+q*a = x + q*y := by
  have bit : ((1 <<< q)-1 : Nat).testBit r = true := by
    rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hr
  simp only [panelsOK,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at ok
  obtain ⟨p,hp,low⟩ := assigned (included ok.1 bit)
  obtain ⟨goal,cols⟩ := ok.2 p hp
  obtain ⟨j,hj,y,hy,e⟩ := translated (included goal hit)
  have x := included (cols j hj) low
  rw [Nat.testBit_shiftRight] at x
  exact ⟨_,y,x,hy,by rw [e,Nat.mul_add];omega⟩

theorem window_hit {w q L H target z : Nat} {ps : List Panel} {b : Nat × Nat}
    (qpos : 0 < q) (ok : panelsOK q L H target ps = true)
    (test : window w q target b = true)
    (hl : b.1 ≤ z) (hh : z < b.2) :
    ∃ x y, L.testBit x = true ∧ H.testBit y = true ∧ z = w+x+q*y := by
  simp only [window,Bool.and_eq_true,beq_iff_eq] at test
  obtain ⟨⟨a,c⟩,mask⟩ := test
  rw [←a] at hl
  rw [←c] at hh
  have lb : (b.1-w)/q ≤ (z-w)/q := by
    apply (Nat.le_div_iff_mul_le qpos).mpr
    rw [Nat.mul_comm]
    omega
  have ub : (z-w)/q < (b.2-w)/q := by
    apply (Nat.div_lt_iff_lt_mul qpos).mpr
    rw [Nat.mul_comm]
    omega
  have goal : target.testBit ((z-w)/q) = true := by
    apply included mask
    rw [Nat.testBit_shiftLeft,Nat.shiftLeft_eq,Nat.one_mul,
      Nat.testBit_two_pow_sub_one,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
    omega
  obtain ⟨x,y,hx,hy,eq⟩ := panels_hit ok (Nat.mod_lt (z-w) qpos) goal
  have := Nat.mod_add_div (z-w) q
  exact ⟨x,y,hx,hy,by omega⟩

theorem legal_base {r i j : Nat} {l : List Nat} (ok : baseline r i l = true)
    (hj : j < l.length) : legal r (i+j) (l.getD j 0) = true := by
  induction l generalizing i j with
  | nil => simp at hj
  | cons a l ih =>
    rw [baseline,Bool.and_eq_true] at ok
    cases j with
    | zero => simpa using ok.1
    | succ j =>
      rw [List.length_cons] at hj
      simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
        ih ok.2 (Nat.lt_of_succ_lt_succ hj)

theorem distinct_ok {xs : List Nat} (h : distinct xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i xs ih =>
    simp [distinct] at h
    exact List.nodup_cons.mpr ⟨h.1,ih h.2⟩

#print axioms SunFifteen.window_hit
end SunFifteen
