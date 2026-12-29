import TailScalar
import LongLayout

/-!
# Adjacent pairs for arbitrary correction radices

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
Use starts 2i so each forbidden site spoils at most one candidate.
-/

namespace SunTail
open Finset SunDigits SunTotals SunLong

set_option maxHeartbeats 550000

variable {k G z P : ℕ} {bs : List ℕ}

theorem span_even (xs : List ℕ) (i : ℕ) (hi : i ∈ span (xs.map (2*·))) :
    i/2 ∈ xs := by
  induction xs with
  | nil => simp [span] at hi
  | cons x xs ih =>
    rw [List.map_cons,span,List.mem_cons,List.mem_cons] at hi
    rw [List.mem_cons]
    rcases hi with h|h|h
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
    · exact Or.inr (ih h)

theorem span_even_unique (xs : List ℕ) (hx : xs.Nodup) :
    (span (xs.map (2*·))).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨out,rest⟩ := List.nodup_cons.mp hx
    have a : 2*x ∉ span (xs.map (2*·)) := fun h => out (by
      have e := span_even xs _ h
      rwa [show 2*x/2=x by omega] at e)
    have b : 2*x+1 ∉ span (xs.map (2*·)) := fun h => out (by
      have e := span_even xs _ h
      rwa [show (2*x+1)/2=x by omega] at e)
    rw [List.map_cons,span,List.nodup_cons,List.nodup_cons]
    exact ⟨fun h => (List.mem_cons.mp h).elim (by omega) a,b,ih rest⟩

theorem choose_digits (B : Finset ℕ) (m : ℕ) (h : m+B.card ≤ k/2) :
    ∃ is : List ℕ, is.length=m ∧ (span is).Nodup ∧
      ∀ i ∈ span is, i < k ∧ i ∉ B := by
  let U := B.image (fun i => i/2)
  let Z := range (k/2) \ U
  have ub : U.card ≤ B.card := card_image_le
  have zb : m ≤ Z.card := by
    refine le_trans ?_ (le_card_sdiff ..)
    rw [card_range]
    omega
  let xs := Z.toList.take m
  have nodup : xs.Nodup := Z.nodup_toList.sublist (List.take_sublist _ _)
  refine ⟨xs.map (2*·),?_,span_even_unique xs nodup,?_⟩
  · simp only [List.length_map,xs,List.length_take,length_toList,min_eq_left zb]
  · intro i hi
    have a := mem_toList.mp (List.mem_of_mem_take (span_even xs i hi))
    obtain ⟨b,c⟩ := mem_sdiff.mp a
    have d := mem_range.mp b
    exact ⟨by omega,fun h => c (mem_image_of_mem _ h)⟩

theorem Radices.place (rad : Radices k G z P bs) (xs : List ℕ)
    (len : xs.length=bs.length+1) (ok : ∀ i ∈ span xs, i < k) :
    ∃ ds : List Digit, ∃ j : ℕ, Ready k G z j P ds ∧
      width ds = bs.prod ∧ ds.length = bs.length ∧
      (digitsAt G z j P ds).map Slot.site = span xs := by
  induction bs generalizing P xs with
  | nil =>
    rcases xs with _|⟨j,_|⟨i,xs⟩⟩
    · simp at len
    · obtain ⟨lo,hi,all⟩ := rad
      exact ⟨[],j,⟨lo,hi,(ok (j+1) (by simp [span])).le,all⟩,rfl,rfl,rfl⟩
    · simp at len
  | cons b bs ih =>
    cases xs with
    | nil => simp at len
    | cons i xs =>
      obtain ⟨lo,all,rest⟩ := rad
      rw [List.length_cons,List.length_cons] at len
      obtain ⟨ds,j,a,c,d,e⟩ := ih rest xs (by omega)
        (fun x hx => ok x (by rw [span,List.mem_cons,List.mem_cons]; exact Or.inr (Or.inr hx)))
      refine ⟨(b,i)::ds,j,⟨lo,(ok (i+1) (by simp [span])).le,all,a⟩,?_,?_,?_⟩
      · rw [width,List.prod_cons,c]
      · rw [List.length_cons,List.length_cons,d]
      · simp only [digitsAt,List.map_cons,e,span]

structure Digits (k G z : ℕ) (bs : List ℕ) (B : Finset ℕ) where
  ds : List Digit
  j : ℕ
  ready : Ready k G z j 1 ds
  size : width ds = bs.prod
  len : ((digitsAt G z j 1 ds).map Slot.site).length = 2*(bs.length+1)
  unique : ((digitsAt G z j 1 ds).map Slot.site).Nodup
  free : ∀ i ∈ (digitsAt G z j 1 ds).map Slot.site, i < k ∧ i ∉ B

theorem Radices.reserve (rad : Radices k G z 1 bs) (B : Finset ℕ)
    (slots : bs.length+1+B.card ≤ k/2) : Nonempty (Digits k G z bs B) := by
  obtain ⟨xs,len,unique,free⟩ := choose_digits B (bs.length+1) slots
  obtain ⟨ds,j,a,b,_,e⟩ := rad.place xs len (fun i h => (free i h).1)
  refine ⟨⟨ds,j,a,b,?_,?_,?_⟩⟩
  · rw [e,span_length,len]
  · rwa [e]
  · rwa [e]

#print axioms SunTail.Radices.reserve
end SunTail
