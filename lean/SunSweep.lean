import SunIntervals
/-!
# Executable interval operations with a proof of soundness

For a prescribed stage m, subtract any certified runs, then lift by a
positive integral factor. The residual gaps may overestimate what remains.
Empty output certifies coverage. No appeal to host-language arithmetic.
-/
namespace SunRows

def copies (m f : ℕ) (g : Ranges) : Ranges :=
  (List.range f).flatMap fun i => g.map (fun j => (j.1 + m*i,j.2 + m*i))

theorem Screen.replicate {k T m f : ℕ} {g : Ranges} (s : Screen k T m g)
    (hm : 0 < m) (hf : 0 < f) : Screen k T (m*f) (copies m f g) := by
  refine s.lift (dvd_mul_right m f) (Nat.mul_pos hm hf) ?_
  intro x h inside
  rcases inside with ⟨j,hj,l,u⟩
  have lim : x / m < f := (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm])
  refine ⟨(j.1+m*(x/m),j.2+m*(x/m)),List.mem_flatMap.mpr
    ⟨x/m,List.mem_range.mpr lim,List.mem_map.mpr ⟨j,hj,rfl⟩⟩,?_,?_⟩ <;>
    dsimp only <;> have := Nat.mod_add_div x m <;> omega

def sweep (g : Ranges) : Ranges → Ranges
  | [] => g
  | j::js => sweep (cut j.1 j.2 g) js

theorem Screen.sweep {k T m : ℕ} {g rays : Ranges} (s : Screen k T m g)
    (h : ∀ j ∈ rays, Run k T m j.1 j.2) :
    Screen k T m (SunRows.sweep g rays) := by
  induction rays generalizing g with
  | nil => exact s
  | cons j js ih =>
    exact ih (s.subtract (h j (List.mem_cons_self ..)))
      (fun l hl => h l (List.mem_cons_of_mem j hl))

structure Stage where
  factor : ℕ
  rays : Ranges

def ValidStage (k T m : ℕ) (s : Stage) : Prop :=
  0 < s.factor ∧ ∀ j ∈ s.rays, Run k T (m*s.factor) j.1 j.2

def Sound (k T m : ℕ) : List Stage → Prop
  | [] => True
  | s::ss => ValidStage k T m s ∧ Sound k T (m*s.factor) ss

def gaps (m : ℕ) (g : Ranges) : List Stage → Ranges
  | [] => g
  | s::ss => gaps (m*s.factor) (sweep (copies m s.factor g) s.rays) ss

theorem Screen.complete {k T m : ℕ} {g : Ranges} {stages : List Stage}
    (s : Screen k T m g) (hp : 0 < m) (ht : 0 < T)
    (h : Sound k T m stages) (done : gaps m g stages = []) : Cover k := by
  induction stages generalizing m g with
  | nil =>
    simp only [gaps] at done
    subst g
    exact s.finish ht
  | cons a as ih =>
    simp only [Sound] at h
    exact ih ((s.replicate hp h.1.1).sweep h.1.2) (Nat.mul_pos hp h.1.1) h.2 done

theorem certified {k T : ℕ} {stages : List Stage}
    (ht : 0 < T) (h : Sound k T 1 stages)
    (done : gaps 1 [(0,1)] stages = []) : Cover k :=
  (Screen.start k T 1 (by decide)).complete (by decide) ht h done

theorem certified_from {k T m : ℕ} {stages : List Stage}
    (ht : 0 < T) (hm : 0 < m) (h : Sound k T m stages)
    (done : gaps m [(0,m)] stages = []) : Cover k :=
  (Screen.start k T m hm).complete hm ht h done

end SunRows
#print axioms SunRows.Screen.replicate
#print axioms SunRows.certified
#print axioms SunRows.certified_from
