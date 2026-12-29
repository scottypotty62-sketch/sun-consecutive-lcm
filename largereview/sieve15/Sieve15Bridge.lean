import Sieve15Head
import SieveChoices
import Sieve15Intervals
import SunBands15
import SunRasterStep

/-!
# From a checked local packet to the length-fifteen progression

The geometric cover is separate. Here the only input about intervals
is their endpoint list. We verify the guard independently of each menu
test and check the table of factorial caps once.
-/

set_option maxHeartbeats 6000000
set_option maxRecDepth 3000

namespace SunFifteen
open SunSixteen (Group Site Choice)
open Finset SunBands SunRows SunSupports

private def marker (p : ℕ) : ℕ :=
  if p = 2 then 2048 else if p = 3 then 243 else if p = 5 then 25 else if p = 7 then 49 else p

private theorem caps : ∀ i : Fin 15, cap i.val = Cap i := by decide +kernel

private theorem parts : ∀ i p : Fin 15, p.val.Prime →
    p.val ^ (Cap i).factorization p.val ∣ (cap i.val).gcd (marker p.val) := by
  decide +kernel

private theorem primes : ∀ p : Fin 15, p.val.Prime →
    p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 ∨ p.val = 11 ∨ p.val = 13 := by
  decide +kernel

def requirements (r : ℕ) (i : Fin 15) := need r i.val

theorem guard (r : ℕ) : Guard 840 r (requirements r) := by
  intro p hp lt i d
  apply (parts i ⟨p,lt⟩ hp).trans
  change (cap i.val).gcd (marker p) ∣ need r i.val
  have a : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 := primes ⟨p,lt⟩ hp
  rcases a with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [show Nat.gcd 840 (2 ^ Nat.log 2 15) = 8 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 2048 ∣ need r i.val
    simp only [need,h,if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _) _) _
  · rw [show Nat.gcd 840 (3 ^ Nat.log 3 15) = 3 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 243 ∣ need r i.val
    simp only [need,h,if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _) _
  · rw [show Nat.gcd 840 (5 ^ Nat.log 5 15) = 5 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 25 ∣ need r i.val
    simp only [need,h,if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _) _
  · rw [show Nat.gcd 840 (7 ^ Nat.log 7 15) = 7 by decide +kernel] at d
    have h := Nat.mod_eq_zero_of_dvd d
    change (cap i.val).gcd 49 ∣ need r i.val
    simp only [need,h,if_true]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) _
  · change (cap i.val).gcd 11 ∣ need r i.val
    exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  · change (cap i.val).gcd 13 ∣ need r i.val
    exact dvd_mul_left _ _

theorem as_legal {r c : ℕ} (i : Fin 15) (ok : legal r i.val c = true) :
    SunRaster.Legal (requirements r) i c := by
  simp only [legal,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  unfold SunRaster.Legal
  rw [←caps]
  exact ⟨ok.1.1,Nat.dvd_of_mod_eq_zero ok.1.2,Nat.dvd_of_mod_eq_zero ok.2⟩

def value (l : List ℕ) (i : Fin 15) := l.getD i.val 0

theorem sums_eq {l : List ℕ} {n : ℕ} (e : l.length = n) (a : ℕ) :
    (∑ i : Fin n, l.getD i.val 0) = (sums a l).1 ∧
    (∑ i : Fin n, l.getD i.val 0 * (a+i.val)) = (sums a l).2 := by
  induction l generalizing a n with
  | nil =>
    subst n
    simp [sums]
  | cons x xs ih =>
    subst n
    rw [List.length_cons]
    obtain ⟨s,t⟩ := ih rfl (a+1)
    rw [Fin.sum_univ_succ,Fin.sum_univ_succ]
    simpa [sums,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      And.intro (congrArg (x + ·) s) (congrArg (x*a + ·) t)

def project (s : Site) : SunRaster.Site := (s.i,0::s.xs)

theorem project_choice {ss : List Site} {t y : ℕ} (c : Choice ss t y) :
    SunRaster.Choice (ss.map project) t y := by
  induction c with
  | nil => exact .nil
  | @cons s x t y ss hx _ ih =>
    exact .cons (u := project s) (List.mem_cons.mpr hx) ih

theorem project_menus {r d : ℕ} {l : List ℕ} {ss : List Site}
    (ok : ss.all (menus r d l) = true)
    (base : ∀ i, SunRaster.Legal (requirements r) i (value l i)) :
    (ss.map project).all (SunRaster.menu (requirements r) (value l) 0 d) = true := by
  rw [List.all_eq_true]
  intro p hp
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hp
  have h := List.all_eq_true.mp ok s hs
  simp only [menus,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  simp only [SunRaster.menu,project,Nat.zero_add,dif_pos h.1,List.all_eq_true,
    decide_eq_true_eq]
  intro x hx
  rcases List.mem_cons.mp hx with e|e
  · subst x
    simpa using base ⟨s.i,h.1⟩
  · exact as_legal ⟨s.i,h.1⟩ (h.2 _ e)

theorem ids (ss : List Site) : SunRaster.ids 0 (ss.map project) = ss.map Site.i := by
  simp [SunRaster.ids,project,Function.comp_def]

theorem Packet.sound {p : Packet} (ok : p.ok = true) :
    Band 15 25401600000 840 p.r p.s p.spans := by
  simp only [Packet.ok,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hr,hq⟩,bound⟩,period⟩,⟨length,basic⟩⟩,⟨⟨low,high⟩,unique⟩⟩,mass⟩,
    ⟨gl,gh⟩⟩,panels⟩,windows⟩ := ok
  have cond : Conditions 25401600000 840 p.r p.s (requirements p.r) :=
    ⟨by decide,hr,guard _,bound,Nat.dvd_of_mod_eq_zero period⟩
  have base (i : Fin 15) : SunRaster.Legal (requirements p.r) i (value p.base i) := by
    apply as_legal
    simpa [value] using legal_base basic (show i.val < p.base.length by omega)
  have nd : (SunRaster.ids 0 (p.low.sites.map project) ++
      SunRaster.ids 0 (p.high.sites.map project)).Nodup := by
    rw [ids,ids]
    exact distinct_ok unique
  rw [List.nodup_append] at nd
  have bs := sums_eq length 0
  have valS : (∑ i, value p.base i) = (sums 0 p.base).1 := bs.1
  have valW : (∑ i, value p.base i * i.val) = (sums 0 p.base).2 := by
    simpa only [value,Nat.zero_add] using bs.2
  intro b hb
  apply run_of_span cond
  intro z lo hi
  obtain ⟨x,y,hx,hy,e⟩ := window_hit hq panels (List.all_eq_true.mp windows b hb) lo hi
  obtain ⟨f,hf,off,t,u⟩ := SunRaster.use_choice (project_choice (Group.sound gl hx))
    (project_menus low base) nd.1 base
  have ready := SunRaster.agree (b := f) (project_menus high base)
    (fun i hi => off i (fun e => nd.2.2 i.val e i.val hi rfl))
  obtain ⟨g,hg,_,t',u'⟩ := SunRaster.use_choice (project_choice (Group.sound gh hy))
    ready nd.2.1 hf
  refine ⟨g,hg,?_,?_⟩
  · simpa only [t',t,valS,Nat.one_mul] using mass
  · rw [u',u,valW]
    simpa only [Nat.one_mul,Nat.zero_mul,Nat.zero_add] using e.symm

theorem band {r s : ℕ} {spans : List (ℕ × ℕ)} (h : Verified r s spans) :
    Band 15 25401600000 840 r s spans := by
  obtain ⟨p,rfl,rfl,rfl,ok⟩ := h
  exact Packet.sound ok

#print axioms SunFifteen.band
end SunFifteen
