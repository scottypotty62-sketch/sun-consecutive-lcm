/-!
# Certificate kernel for compressed free-position gaps

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.

One bit per gap suffices. Digit zero means adjacent, digit one means
at least two apart. An integer witness contains the two starting ranks
and four ranks supporting the required exterior widths, four bits each.
-/
namespace SunGaps
set_option maxHeartbeats 1200000

def pos (m : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => 1 + m%2 + pos (m/2) i

def away (a b i : Nat) : Bool :=
  (decide (i < a) || decide (a+1 < i)) && (decide (i < b) || decide (b+1 < i))

def test (n d m a b p q r s : Nat) : Bool :=
  decide (a+2 ≤ b) && decide (b < n) && decide (s ≤ n) &&
  decide (p < q) && decide (q < r) && decide (r < s) &&
  away a b p && away a b q && away a b r && away a b s &&
  decide (pos m (a+1) = pos m a + 1) && decide (pos m (b+1) = pos m b + 1) &&
  decide (pos m a + d ≤ pos m b) && decide (pos m p + n ≤ pos m s) &&
  decide (pos m q + n ≤ pos m r + 2)

def verify (k n d m w : Nat) : Bool :=
  decide (k ≤ pos m n) ||
    test n d m (w%16) (w/16%16) (w/256%16) (w/4096%16) (w/65536%16) (w/1048576%16)

def scan (k n d : Nat) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | len+1, start, w =>
    verify k n d start w && scan k n d len (start+1) (w/16777216)

def Covered (k n d start len : Nat) : Prop :=
  ∀ m, start ≤ m → m < start+len → ∃ w, verify k n d m w = true

theorem chunk {k n d len start w : Nat} (h : scan k n d len start w = true) :
    Covered k n d start len := by
  induction len generalizing start w with
  | zero => intro m a b; omega
  | succ len ih =>
    rw [scan,Bool.and_eq_true] at h
    intro m a b
    by_cases e : start = m
    · exact ⟨w,e ▸ h.1⟩
    · exact ih h.2 m (by omega) (by omega)

theorem join {k n d a b c : Nat}
    (x : Covered k n d a b) (y : Covered k n d (a+b) c) : Covered k n d a (b+c) := by
  intro m lo hi
  by_cases e : m < a+b
  · exact x m lo e
  · exact y m (by omega) (by omega)

#print axioms SunGaps.chunk
end SunGaps
