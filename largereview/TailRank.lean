import TailAPI

/-!
# Exterior pairs from rank counts

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The counts may be supplied by any valid defect or capacity bound.
No sorting of the prime assignments is needed here.
-/

namespace SunTail
open Finset SunLong

set_option maxHeartbeats 500000

variable {k L s r : ℕ} {F : Finset ℕ} {D : ℕ → ℕ}

theorem distinct_choice (n : ℕ) (E : ℕ → Finset ℕ)
    (h : ∀ i, i < n → i < (E i).card) :
    ∃ f : ℕ → ℕ, (∀ i, i < n → f i ∈ E i) ∧
      (∀ i j, i < j → j < n → f i ≠ f j) := by
  induction n with
  | zero => exact ⟨id,by intros; omega,by intros; omega⟩
  | succ n ih =>
    obtain ⟨f,mem,uniq⟩ := ih (fun i hi => h i (by omega))
    have c : ((range n).image f).card ≤ n := by
      exact card_image_le.trans (card_range n).le
    obtain ⟨x,hx,out⟩ := exists_mem_notMem_of_card_lt_card (c.trans_lt (h n (by omega)))
    refine ⟨fun i => if i=n then x else f i,?_,?_⟩
    · intro i hi
      change (if i=n then x else f i) ∈ E i
      by_cases a : i=n
      · subst i
        simpa using hx
      · rw [if_neg a]
        exact mem i (by omega)
    · intro i j ij jn
      change (if i=n then x else f i) ≠ (if j=n then x else f j)
      rw [if_neg (show i ≠ n by omega)]
      by_cases a : j=n
      · subst j
        rw [if_pos rfl]
        exact fun e => out (mem_image.mpr ⟨i,mem_range.mpr ij,e⟩)
      · rw [if_neg a]
        exact uniq i j ij (by omega)

structure Exterior (k L s r : ℕ) (F : Finset ℕ) (D : ℕ → ℕ) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  low : ∀ i, i < s → p i < L ∧ p i ∉ F ∧ D i ≤ available k r (p i)
  high : ∀ i, i < s → k-L ≤ q i ∧ q i < k ∧ q i ∉ F ∧ D i ≤ available k r (q i)
  left : ∀ i j, i < j → j < s → p i ≠ p j
  right : ∀ i j, i < j → j < s → q i ≠ q j

theorem Enough.pick (h : Enough k L s r F D) : Nonempty (Exterior k L s r F D) := by
  obtain ⟨p,a,b⟩ := distinct_choice s
    (fun j => (range L \ F).filter (fun i => D j ≤ available k r i))
    (fun i hi => (h i hi).1)
  obtain ⟨q,c,d⟩ := distinct_choice s
    (fun j => (Ico (k-L) k \ F).filter (fun i => D j ≤ available k r i))
    (fun i hi => (h i hi).2)
  refine ⟨⟨p,q,?_,?_,b,d⟩⟩
  · intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp (a i hi)
    obtain ⟨w,z⟩ := mem_sdiff.mp u
    exact ⟨mem_range.mp w,z,v⟩
  · intro i hi
    obtain ⟨u,v⟩ := mem_filter.mp (c i hi)
    obtain ⟨w,z⟩ := mem_sdiff.mp u
    obtain ⟨m,n⟩ := mem_Ico.mp w
    exact ⟨m,n,z,v⟩

def Exterior.used (e : Exterior k L s r F D) :=
  F ∪ (range s).image e.p ∪ (range s).image e.q

theorem Exterior.count (e : Exterior k L s r F D) : e.used.card ≤ F.card + 2*s := by
  have a := card_union_le F ((range s).image e.p)
  have b := card_union_le (F ∪ (range s).image e.p) ((range s).image e.q)
  have c : ((range s).image e.p).card ≤ s := card_image_le.trans (card_range s).le
  have d : ((range s).image e.q).card ≤ s := card_image_le.trans (card_range s).le
  unfold used
  omega

theorem Exterior.includes (e : Exterior k L s r F D) : F ⊆ e.used :=
  fun _ hi => mem_union_left _ (mem_union_left _ hi)

theorem Exterior.mem_left (e : Exterior k L s r F D) {i : ℕ} (hi : i < s) :
    e.p i ∈ e.used :=
  mem_union_left _ (mem_union_right _ (mem_image_of_mem e.p (mem_range.mpr hi)))

theorem Exterior.mem_right (e : Exterior k L s r F D) {i : ℕ} (hi : i < s) :
    e.q i ∈ e.used :=
  mem_union_right _ (mem_image_of_mem e.q (mem_range.mpr hi))

#print axioms SunTail.Enough.pick
end SunTail
