import TailScalar
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Bitwise

/-!
# From packed lists of divisors to exact cyclic nets

Private mathematical work for Scott Patterson with OpenAI Codex. Cyclic
divisor test for Sun's consecutive-product LCM problem. All packed integers
are untrusted input. Membership and every adjacency are checked directly.
-/
namespace SunCycle
open SunNets SunTail

variable {X U V B D W k t G : ℕ}

/-- A single octave of actual divisors and a bound on the base modulus. -/
structure Base (X U V B : ℕ) : Prop where
  hx : 0 < X
  hu : 0 < U
  hv : 0 < V
  room : B ≤ (2*V)*U
  net : Cover X V (X*(V*2)) B

theorem Base.lift (c : Base X U V B) (kt : k ≤ 2^t)
    (g : B*2^t ∣ G) (gd : G ∣ D) (dm : D ∣ (k-1).factorial) :
    ∃ W, Cover X V W D ∧ X*D ≤ W*U := by
  obtain ⟨m,rfl⟩ := g.trans gd
  have hm : 0 < m := Nat.pos_of_ne_zero (by
    intro z
    rw [z,Nat.mul_zero] at dm
    exact Nat.lt_irrefl _ (Nat.pos_of_dvd_of_pos dm (Nat.factorial_pos _)))
  have smooth : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ 2^t := by
    intro p hp h
    have fd : p ∣ (k-1).factorial := (h.trans (Nat.dvd_mul_left _ _)).trans dm
    exact ((hp.dvd_factorial.mp fd).trans (Nat.sub_le _ _)).trans kt
  refine ⟨_,cyclic (t:=t) c.hx c.net le_rfl hm smooth,?_⟩
  exact (Nat.mul_le_mul_left X (Nat.mul_le_mul_right m
    (Nat.mul_le_mul_right (2^t) c.room))).trans (by exact (show
    X*((2*V*U)*2^t*m) = X*(V*2)*2^t*m*U by ac_rfl).le)

theorem Base.direct (c : Base X U V B) (kt : k ≤ 2^t) (g : B*2^t ∣ G) :
    Net k G X U V := by
  intro D gd dm
  obtain ⟨w,cover,room⟩ := c.lift kt g gd dm
  refine ⟨w,cover,?_⟩
  intro A h
  apply Nat.le_of_mul_le_mul_right _ c.hu
  rw [Nat.mul_assoc]
  exact (Nat.mul_le_mul_left X h).trans room

theorem Base.reflected (c : Base X U V B) (kt : k ≤ 2^t) (g : B*2^t ∣ G) :
    Net k G X V (2*U) := by
  intro D gd dm
  obtain ⟨w,cover,room⟩ := c.lift kt g gd dm
  refine ⟨X*(D/V),?_,fun _ h => Nat.mul_le_mul_left _ ((Nat.le_div_iff_mul_le c.hv).mpr h)⟩
  intro n q hq lo hi
  have hd : 0 < D := Nat.pos_of_dvd_of_pos dm (Nat.factorial_pos _)
  have hn : 0 < n := lt_of_lt_of_le (Nat.mul_pos (Nat.mul_pos (by decide) c.hu) hq) lo
  apply reciprocal cover c.hx hd hn
  · have bound : X+1 ≤ 2*X := by have := c.hx; omega
    calc
      _ ≤ (2*X)*D*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ bound)
      _ = 2*(X*D)*q := by ac_rfl
      _ ≤ 2*(w*U)*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ room)
      _ = w*(2*U*q) := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_left _ lo
  · calc
      _ ≤ V*(X*(D/V)*q) := Nat.mul_le_mul_left _ hi
      _ = X*(D/V*V)*q := by ac_rfl
      _ ≤ X*D*q := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ X))

abbrev Pack := ℕ × ℕ × ℕ

/-- The lowest w bits name the next actual divisor. The number of points
and last point are supplied by the certificate and checked during decoding. -/
def chunk (X B w last : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, prev => prev == last
  | n+1, word, prev =>
    let d := word &&& (2^w-1)
    decide (0 < d ∧ B % d = 0 ∧ X*d ≤ (X+1)*prev) &&
      chunk X B w last n (word >>> w) d

def stream (X B V w : ℕ) : List Pack → ℕ → Bool
  | [], prev => decide (X*(V*2) ≤ (X+1)*prev)
  | (n,p,last)::xs, prev => chunk X B w last n p prev && stream X B V w xs last

def test (X U V B w first : ℕ) (xs : List Pack) : Bool :=
  decide (0 < X ∧ 0 < U ∧ 0 < V ∧ B ≤ 2*V*U ∧ 0 < first ∧ B%first=0 ∧ first ≤ V) &&
    stream X B V w xs first

theorem chunk_sound {w n p last prev : ℕ} (hx : 0 < X)
    (h : chunk X B w last n p prev = true)
    (net : Cover X V ((X+1)*prev) B) : Cover X V ((X+1)*last) B := by
  induction n generalizing p prev with
  | zero =>
    simp only [chunk,beq_iff_eq] at h
    rwa [← h]
  | succ n ih =>
    simp only [chunk,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ih h.2 (addPoint net hx h.1.1 (Nat.dvd_of_mod_eq_zero h.1.2.1) h.1.2.2)

theorem stream_sound {w prev : ℕ} {xs : List Pack} (hx : 0 < X)
    (h : stream X B V w xs prev = true)
    (net : Cover X V ((X+1)*prev) B) : Cover X V (X*(V*2)) B := by
  induction xs generalizing prev with
  | nil =>
    simp only [stream,decide_eq_true_eq] at h
    exact fun _ _ hq lo hi => net _ _ hq lo (hi.trans (Nat.mul_le_mul_right _ h))
  | cons a xs ih =>
    obtain ⟨n,p,last⟩ := a
    simp only [stream,Bool.and_eq_true] at h
    exact ih h.2 (chunk_sound hx h.1 net)

theorem verify {w first : ℕ} {xs : List Pack}
    (h : test X U V B w first xs = true) : Base X U V B := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hx,hu,hv,room,hpos,dvd,low⟩,s⟩ := h
  exact ⟨hx,hu,hv,room,stream_sound hx s (start _ hpos (Nat.dvd_of_mod_eq_zero dvd) low)⟩

#print axioms verify
#print axioms Base.direct
#print axioms Base.reflected
end SunCycle
