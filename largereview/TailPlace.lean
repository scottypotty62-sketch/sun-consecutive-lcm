import TailDigits
import TailNested

/-!
# Simultaneous placement of all pairs

For Scott Patterson (@scottypotty62-sketch), with OpenAI Codex.
The frame records the geometry needed at all stages, including the
terminal region. Placement adds the distinctness, modular and capacity
conditions needed to realize any admissible scalar schedule.
-/

namespace SunTail
open Finset SunLong SunDigits SunTotals

set_option maxHeartbeats 750000
set_option maxRecDepth 5000

variable {k L r s g J z G : ℕ} {D : ℕ → ℕ} {F : Finset ℕ} {bs : List ℕ}

structure Frame (k s g J : ℕ) where
  p : ℕ → ℕ
  q : ℕ → ℕ
  order : ∀ i, i ≤ s+J → p i < q i ∧ q i < k
  outer : ∀ i, i < s → 100*p i ≤ 39*k ∧ 61*k ≤ 100*q i
  wide : ∀ i, s ≤ i → i < s+J → p i + (g+2*(i-s)) ≤ q i
  nested : ∀ i, s ≤ i → i < s+J → p (i+1) ≤ p i ∧ q i ≤ q (i+1)
  apart : ∀ i j, i < j → j < s+J →
    p i ≠ p j ∧ p i ≠ q j ∧ q i ≠ p j ∧ q i ≠ q j

structure Placement (k s g J r G z : ℕ) (F : Finset ℕ) (D : ℕ → ℕ) (bs : List ℕ) where
  board : Frame k s g J
  ds : List Digit
  j : ℕ
  ready : Ready k G z j 1 ds
  size : width ds = bs.prod
  distinct : ((digitsAt G z j 1 ds).map Slot.site).Nodup
  fixed : ∀ i ∈ (digitsAt G z j 1 ds).map Slot.site, i < k ∧ i ∉ F
  low : ∀ i, i < s+J → board.p i ∉ F ∧ board.p i ∉ (digitsAt G z j 1 ds).map Slot.site ∧
    D i ≤ available k r (board.p i)
  high : ∀ i, i < s+J → board.q i ∉ F ∧ board.q i ∉ (digitsAt G z j 1 ds).map Slot.site ∧
    D i ≤ available k r (board.q i)

theorem combine (ls : 100*L ≤ 39*k) (e : Exterior k L s r F D)
    (d : Digits k G z bs e.used)
    (nestBound : ∀ i, s ≤ i → i < s+J → D i ≤ (k/2).factorial*(k-1-k/2).factorial)
    (u : Nested k g J (range k \ (e.used ∪ ((digitsAt G z d.j 1 d.ds).map Slot.site).toFinset))) :
    Nonempty (Placement k s g J r G z F D bs) := by
  let p (i : ℕ) := if i < s then e.p i else u.p (i-s)
  let q (i : ℕ) := if i < s then e.q i else u.q (i-s)
  have out (i) (hi : i ≤ J) : u.p i ∉ e.used ∧ u.q i ∉ e.used := by
    obtain ⟨a,b⟩ := u.loc i hi
    exact ⟨fun v => (mem_sdiff.mp a).2 (mem_union_left _ v),
      fun v => (mem_sdiff.mp b).2 (mem_union_left _ v)⟩
  have board : ∃ b : Frame k s g J, b.p=p ∧ b.q=q := by
    refine ⟨⟨p,q,?_,?_,?_,?_,?_⟩,rfl,rfl⟩
    · intro i hi
      by_cases a : i < s
      · obtain ⟨b,_,_⟩ := e.low i a
        obtain ⟨c,t,_,_⟩ := e.high i a
        simp only [p,q,if_pos a]
        exact ⟨by omega,t⟩
      · simp only [p,q,if_neg a]
        exact u.bound _ (by omega)
    · intro i hi
      have a := (e.low i hi).1
      have b := (e.high i hi).1
      simp only [p,q,if_pos hi]
      omega
    · intro i si hi
      simp only [p,q,if_neg si.not_gt]
      exact u.width _ (by omega)
    · intro i si hi
      simp only [p,q,if_neg si.not_gt,if_neg (show ¬ i+1 < s by omega)]
      rw [show i+1-s=i-s+1 by omega]
      exact u.next _ (by omega)
    · intro i j ij hj
      by_cases a : j < s
      · have b : i < s := by omega
        simp only [p,q,if_pos a,if_pos b]
        have c := (e.low i b).1
        have f := (e.low j a).1
        have v := (e.high i b).1
        have w := (e.high j a).1
        exact ⟨e.left _ _ ij a,by omega,by omega,e.right _ _ ij a⟩
      by_cases b : i < s
      · simp only [p,q,if_pos b,if_neg a]
        obtain ⟨c,f⟩ := out (j-s) (by omega)
        have v := e.mem_left b
        have w := e.mem_right b
        exact ⟨fun h => c (h ▸ v),fun h => f (h ▸ v),fun h => c (h ▸ w),fun h => f (h ▸ w)⟩
      · simp only [p,q,if_neg a,if_neg b]
        obtain ⟨c,f⟩ := u.out (i-s) (j-s) (by omega) (by omega)
        have v := (u.bound (i-s) (by omega)).1
        omega
  obtain ⟨b,bp,bq⟩ := board
  refine ⟨⟨b,d.ds,d.j,d.ready,d.size,d.unique,?_,?_,?_⟩⟩
  · intro i hi
    obtain ⟨a,c⟩ := d.free i hi
    exact ⟨a,fun z => c (e.includes z)⟩
  · intro i hi
    rw [bp]
    by_cases a : i < s
    · simp only [p,if_pos a]
      obtain ⟨_,f,v⟩ := e.low i a
      exact ⟨f,fun t => (d.free _ t).2 (e.mem_left a),v⟩
    · simp only [p,if_neg a]
      have c := (u.loc (i-s) (by omega)).1
      obtain ⟨t,v⟩ := mem_sdiff.mp c
      exact ⟨fun z => v (mem_union_left _ (e.includes z)),
        fun z => v (mem_union_right _ (List.mem_toFinset.mpr z)),
        (nestBound i (by omega) hi).trans (middle (mem_range.mp t))⟩
  · intro i hi
    rw [bq]
    by_cases a : i < s
    · simp only [q,if_pos a]
      obtain ⟨_,_,f,v⟩ := e.high i a
      exact ⟨f,fun t => (d.free _ t).2 (e.mem_right a),v⟩
    · simp only [q,if_neg a]
      have c := (u.loc (i-s) (by omega)).2
      obtain ⟨t,v⟩ := mem_sdiff.mp c
      exact ⟨fun z => v (mem_union_left _ (e.includes z)),
        fun z => v (mem_union_right _ (List.mem_toFinset.mpr z)),
        (nestBound i (by omega) hi).trans (middle (mem_range.mp t))⟩

theorem place (ls : 100*L ≤ 39*k) (gp : 0 < g) (jp : 0 < J)
    (slots : bs.length+1+F.card+2*s ≤ k/2)
    (pairs : 2*J+g-1+F.card+2*s+2*(bs.length+1) ≤ k)
    (rad : Radices k G z 1 bs) (rank : Enough k L s r F D)
    (nestBound : ∀ i, s ≤ i → i < s+J → D i ≤ (k/2).factorial*(k-1-k/2).factorial) :
    Nonempty (Placement k s g J r G z F D bs) := by
  obtain ⟨e⟩ := rank.pick
  have c := e.count
  obtain ⟨d⟩ := rad.reserve e.used (by omega)
  let A := (digitsAt G z d.j 1 d.ds).map Slot.site
  have b : A.toFinset.card ≤ 2*(bs.length+1) := A.toFinset_card_le.trans d.len.le
  have w := card_union_le e.used A.toFinset
  let Z := range k \ (e.used ∪ A.toFinset)
  have n : 2*J+g-1 ≤ Z.card := by
    refine le_trans ?_ (le_card_sdiff ..)
    rw [card_range]
    omega
  obtain ⟨u⟩ := nest gp jp n (fun _ h => mem_range.mp (mem_sdiff.mp h).1)
  exact combine ls e d nestBound u

#print axioms SunTail.place
end SunTail
