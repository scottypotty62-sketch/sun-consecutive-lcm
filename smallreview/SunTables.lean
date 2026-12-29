import SunLocal

/-!
# Finite witnesses for local support

The forward support need only contain the bits used by the next step.
Every nonzero state is supplied as a sum and a bitset. A block test can use
one quotient list simultaneously across any set of residues.
-/
open Finset SunSupports SunRows

namespace SunLocal

variable {k : ℕ} {d : Fin k → ℕ} {J K : Finset (Fin k)}
variable {S T U V b q X Y W : ℕ}

abbrev Cells := List (ℕ × ℕ)

def atSum (s : ℕ) : Cells → ℕ
  | [] => 0
  | (t,Z) :: xs => if s = t then Z else atSum s xs

theorem cellSub (c : Cells) (F : ℕ → ℕ)
    (check : ∀ x ∈ c, x.2 &&& F x.1 = x.2) (s : ℕ) :
    atSum s c &&& F s = atSum s c := by
  induction c with
  | nil => simp [atSum]
  | cons p c ih =>
    obtain ⟨t,z⟩ := p
    by_cases h : s = t
    · subst s
      simpa [atSum] using check (t,z) List.mem_cons_self
    · simpa [atSum,h] using ih (fun x hx => check x (List.mem_cons_of_mem _ hx))

theorem Plane.cells {i : Fin k} {m : ℕ} {L : List ℕ} {F : ℕ → ℕ}
    (p : Plane d J S U b F) (c : Cells) (fresh : i ∉ J)
    (a : ∀ x ∈ L, Legal d i (m+b*x))
    (h : ∀ x ∈ c, x.2 &&& SunLocal.step i L F x.1 = x.2) :
    Plane d (J ∪ {i}) (S+m) (U+m*i.val) b (fun s => atSum s c) :=
  p.step fresh a (cellSub _ _ h)

/-- Residue bits, and common quotients usable at all of these residues. -/
abbrev Rects := List (ℕ × List ℕ)

def residues : Rects → ℕ
  | [] => 0
  | (r,_) :: rs => r ||| residues rs

theorem hasRect (rs : Rects) {r : ℕ} (hr : (residues rs).testBit r = true) :
    ∃ p ∈ rs, p.1.testBit r = true := by
  induction rs with
  | nil => simp [residues] at hr
  | cons p ps ih =>
    obtain ⟨v,hs⟩ := p
    simp only [residues,Nat.testBit_or,Bool.or_eq_true] at hr
    rcases hr with h | h
    · exact ⟨(v,hs),List.mem_cons_self,h⟩
    · obtain ⟨z,hz,hit⟩ := ih h
      exact ⟨z,List.mem_cons_of_mem _ hz,hit⟩

theorem blocksOfRects (rs : Rects)
    (a : stripe 0 q &&& residues rs = stripe 0 q)
    (c : ∀ p ∈ rs, (∀ h ∈ p.2, p.1 &&& (X >>> (q*h)) = p.1) ∧
                  W &&& gather (fun h => Y <<< h) p.2 = W) :
    Blocks q X Y W := by
  intro j hj r hr
  obtain ⟨p,hp,l⟩ := hasRect _ (bitSub a (bitStripe.mpr ⟨Nat.zero_le r,hr⟩))
  obtain ⟨h,hh,hb⟩ := pick (bitSub (c p hp).2 hj)
  have low := bitSub ((c p hp).1 h hh) l
  rw [Nat.testBit_shiftRight] at low
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at hb
  refine ⟨q*h+r, j-h, low, hb.2, ?_⟩
  calc
    _ = q*(h+(j-h))+r := by ring
    _ = _ := by rw [Nat.add_sub_of_le hb.1]

/-- A partial sum, a bitset, and the only increments needed to justify it. -/
abbrev Sparse := List (ℕ × ℕ × List ℕ)

def state (c : Sparse) (s : ℕ) : ℕ := atSum s (c.map (fun x => (x.1,x.2.1)))

theorem Plane.point {i : Fin k} {m t : ℕ} {L : List ℕ} {F : ℕ → ℕ}
    (p : Plane d J S U b F) (fresh : i ∉ J)
    (a : ∀ x ∈ L, Legal d i (m+b*x))
    (h : X &&& SunLocal.step i L F t = X) :
    Cloud d (J ∪ {i}) (S+m+b*t) (U+m*i.val) b X := by
  have z := p.cells [(t,X)] fresh a (by simpa using h)
  simpa [atSum] using z t

theorem Plane.sparse {i : Fin k} {m : ℕ} {F : ℕ → ℕ}
    (p : Plane d J S U b F) (c : Sparse) (fresh : i ∉ J)
    (check : ∀ v ∈ c, (∀ x ∈ v.2.2, Legal d i (m+b*x)) ∧
      v.2.1 &&& SunLocal.step i v.2.2 F v.1 = v.2.1) :
    Plane d (J ∪ {i}) (S+m) (U+m*i.val) b (state c) := by
  intro t
  induction c with
  | nil => simp [Cloud,state,atSum]
  | cons v c ih =>
    obtain ⟨s,w,l⟩ := v
    by_cases h : t = s
    · subst t
      have ok := check (s,w,l) List.mem_cons_self
      simpa [state,atSum] using p.point (t:=s) (m:=m) (X:=w) (L:=l) fresh ok.1 ok.2
    · simpa [state,atSum,h] using ih (fun x hx => check _ (List.mem_cons_of_mem _ hx))

end SunLocal

#print axioms SunLocal.Plane.cells
#print axioms SunLocal.blocksOfRects
#print axioms SunLocal.Plane.sparse
