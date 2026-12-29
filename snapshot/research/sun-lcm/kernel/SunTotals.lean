import SunSchedule

/-!
# Exact coefficient rows for a legal schedule

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Supplement to Sections 8 and 9 on Sun's question
https://mathoverflow.net/questions/507228.

Turn the divisors chosen by the descent and the mixed-radix argument
into a single list in the prescribed order. The base of each slot is
the value before correction. Each new entry is a positive divisor
of the relevant modulus. The moment here uses zero-based site numbers.
-/

namespace SunTotals

open SunDigits SunSchedule

structure Slot where
  site : ℕ
  modulus : ℕ
  base : ℕ

abbrev Row := ℕ × ℕ

def mass : List Row → ℕ
  | [] => 0
  | (_,x)::xs => x + mass xs

def moment : List Row → ℕ
  | [] => 0
  | (i,x)::xs => i*x + moment xs

def base : List Slot → List Row
  | [] => []
  | s::ss => (s.site,s.base)::base ss

def Accepts : List Slot → List Row → Prop
  | [], [] => True
  | s::ss, (i,x)::xs =>
    i = s.site ∧ 0 < x ∧ x ∣ s.modulus ∧ Accepts ss xs
  | _,_ => False

def digitsAt (G z j : ℕ) : ℕ → List Digit → List Slot
  | P, [] => [⟨j,G,z*P⟩, ⟨j+1,G,P⟩]
  | P, (b,i)::ds => ⟨i,G,b*P⟩ :: ⟨i+1,G,P⟩ :: digitsAt G z j (b*P) ds

def layout (G z j : ℕ) (ds : List Digit) : List Pair → List Slot
  | [] => digitsAt G z j 1 ds
  | m::ms => ⟨m.p,m.D₁,1⟩ :: ⟨m.q,m.D₂,1⟩ :: layout G z j ds ms

theorem reserved {G z j P R V : ℕ} {ds : List Digit}
    (h : Reach G z j P ds R V) :
    let slots := digitsAt G z j P ds
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      moment xs = moment (base slots) + V := by
  induction ds generalizing P R V with
  | nil =>
    obtain ⟨x,y,px,py,dx,dy,a,b⟩ := h
    refine ⟨[(j,x), (j+1,y)], ⟨rfl,px,dx,rfl,py,dy,trivial⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass,Nat.add_zero]
      rw [a]
      ring
    · simp only [digitsAt,base,moment,Nat.add_zero]
      rw [b]
      ring
  | cons d ds ih =>
    obtain ⟨b,i⟩ := d
    obtain ⟨a,v,r,w,⟨x,y,px,py,dx,dy,e,f⟩,tail,rfl,rfl⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih tail
    refine ⟨(i,x)::(i+1,y)::xs, ⟨rfl,px,dx,rfl,py,dy,fit⟩, ?_, ?_⟩
    · simp only [digitsAt,base,mass]
      rw [← Nat.add_assoc,e,me]
      ring
    · simp only [digitsAt,base,moment]
      rw [← Nat.add_assoc,f,mo]
      ring

theorem assemble {G T z j R : ℕ} {B : ℤ} {ds : List Digit} {ms : List Pair}
    (h : Realizes G T z j ds ms R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  induction ms generalizing R B with
  | nil =>
    obtain ⟨b,rfl,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := reserved g
    refine ⟨xs,fit,me,?_⟩
    rw [mo,layout]
    simp only [Nat.cast_add]
    ring
  | cons m ms ih =>
    obtain ⟨x,y,r,px,dx,py,dy,eqn,g⟩ := h
    obtain ⟨xs,fit,me,mo⟩ := ih g
    refine ⟨(m.p,x)::(m.q,y)::xs,⟨rfl,px,dx,rfl,py,dy,fit⟩,?_,?_⟩
    · simp only [layout,base,mass]
      omega
    · simp only [layout,base,moment]
      simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one]
      rw [mo]
      unfold remainder
      ring

def atStart (s : ℕ) : List Row → ℕ
  | [] => 0
  | (i,x)::xs => (s+i)*x + atStart s xs

theorem split (s : ℕ) (xs : List Row) :
    atStart s xs = mass xs * s + moment xs := by
  induction xs with
  | nil => simp [atStart,mass,moment]
  | cons d xs ih =>
    obtain ⟨i,x⟩ := d
    simp only [atStart,mass,moment,ih]
    ring

/-- The only inputs are the initial inequalities and the slot and schedule
data. The output is one ordered list of actual rows at the chosen sites. -/
theorem totals {k G z j T R : ℕ} {ds : List Digit} {a : Region} {B : ℤ}
    {ms : List Pair} (digits : Ready k G z j 1 ds) (period : T = width ds * z)
    (plan : Valid k T a ms) (initial : Inside a R B) :
    let slots := layout G z j ds ms
    ∃ xs, Accepts slots xs ∧ mass xs = mass (base slots) + R ∧
      (moment xs : ℤ) = (moment (base slots) : ℤ) + ((T/2 : ℕ) : ℤ) + B ∧
      ∀ s : ℕ, (atStart s xs : ℤ) =
        (atStart s (base slots) : ℤ) + R * (s : ℤ) + ((T/2 : ℕ) : ℤ) + B := by
  obtain ⟨xs,fit,me,mo⟩ := assemble (realize digits period plan initial)
  refine ⟨xs,fit,me,mo,?_⟩
  intro s
  rw [split,split,me]
  simp only [Nat.cast_add,Nat.cast_mul]
  rw [mo]
  ring

#print axioms SunTotals.reserved
#print axioms SunTotals.assemble
#print axioms SunTotals.totals
end SunTotals
