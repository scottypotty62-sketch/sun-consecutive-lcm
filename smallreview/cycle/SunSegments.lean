import SunCycle

/-!
# Sequential composition of small kernel checks

Break long cyclic certificates into small independently checked batches.
The checked statements link by exact endpoint arithmetic.
-/

namespace SunCycle
open SunNets
variable {X U V B p q r w : ℕ}

def Segment (X B p q : ℕ) : Prop :=
  ∀ V, Cover X V ((X+1)*p) B → Cover X V ((X+1)*q) B

theorem Segment.trans (f : Segment X B p q) (g : Segment X B q r) :
    Segment X B p r := fun v h => g _ (f v h)

def verifyPart (X B w q : ℕ) : List Pack → ℕ → Bool
  | [], prev => prev == q
  | (n,data,z)::xs, prev =>
    chunk X B w z n data prev && verifyPart X B w q xs z

theorem checked {xs : List Pack} (hx : 0 < X)
    (h : verifyPart X B w q xs p = true) : Segment X B p q := by
  induction xs generalizing p with
  | nil =>
    simp only [verifyPart,beq_iff_eq] at h
    subst p
    exact fun _ a => a
  | cons a xs ih =>
    obtain ⟨n,data,z⟩ := a
    simp only [verifyPart,Bool.and_eq_true] at h
    exact fun _ c => ih h.2 _ (chunk_sound hx h.1 c)

theorem close (s : Segment X B p q)
    (h : 0 < X ∧ 0 < U ∧ 0 < V ∧ B ≤ 2*V*U ∧ 0 < p ∧ B%p=0 ∧
      p ≤ V ∧ X*(V*2) ≤ (X+1)*q) : Base X U V B := by
  obtain ⟨hx,hu,hv,room,hpos,dvd,low,cap⟩ := h
  refine ⟨hx,hu,hv,room,?_⟩
  have cover := s _ (start X hpos (Nat.dvd_of_mod_eq_zero dvd) low)
  exact fun _ _ hq lo hi => cover _ _ hq lo (hi.trans (Nat.mul_le_mul_right _ cap))

#print axioms checked
#print axioms close
end SunCycle
