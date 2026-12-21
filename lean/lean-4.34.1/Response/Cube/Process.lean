module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace Response.Cube

abbrev Vertex (d : ℕ) := Fin d → Bool
/-- Each unoriented edge occurs once, at its endpoint with bit zero. -/
abbrev Edge (d : ℕ) := {p : Fin d × Vertex d // p.2 p.1 = false}
variable {d : ℕ}

def side (x : Vertex d) (i : Fin d) : Edge d :=
  ⟨(i, Function.update x i false), by simp⟩

def flip (x : Vertex d) (i : Fin d) : Vertex d := Function.update x i (!x i)

def Free (s : Finset (Edge d)) : Prop :=
  ∀ (x : Vertex d) (i j : Fin d), i ≠ j →
    side x i ∈ s → side x j ∈ s →
    side (flip x i) j ∈ s → side (flip x j) i ∉ s

def step (s : Finset (Edge d)) (e : Edge d) : Finset (Edge d) :=
  if Free (insert e s) then insert e s else s

def run (l : List (Edge d)) := l.foldl step ∅

theorem free_fold (s : Finset (Edge d)) (h : Free s) (l : List (Edge d)) :
    Free (l.foldl step s) := by
  induction l generalizing s with
  | nil => exact h
  | cons e l ih =>
    apply ih
    unfold step
    split <;> assumption

theorem free_run (l : List (Edge d)) : Free (run l) :=
  free_fold _ (by simp [Free]) _

abbrev Order (d : ℕ) := Equiv.Perm (Edge d)

def schedule (π : Order d) : List (Edge d) :=
  List.ofFn fun i => π ((Fintype.equivFin (Edge d)).symm i)

def terminal (π : Order d) := run (schedule π)

theorem mem_schedule (π : Order d) (e : Edge d) : e ∈ schedule π := by
  simp only [schedule, List.mem_ofFn]
  exact ⟨Fintype.equivFin _ (π.symm e), by simp⟩

def scale (d : ℕ) : ℝ := (2:ℝ)^d * Real.exp ((2 * Real.log d + Real.log (Real.log d)) / 3)

def prob (d : ℕ) (P : Order d → Prop) : ℝ :=
  ((univ.filter P).card : ℝ) / Fintype.card (Order d)

/-- Johnson and Pinto, Conjecture 4, in the uniform permutation model. -/
def JohnsonPinto : Prop :=
  ∃ c C : ℝ, 0 < c ∧ c < C ∧
    Tendsto (fun d => prob d fun π =>
      c * scale d ≤ (terminal π).card ∧ ((terminal π).card : ℝ) ≤ C * scale d)
      atTop (nhds 1)

theorem nodup_schedule (π : Order d) : (schedule π).Nodup := by
  apply List.nodup_ofFn.mpr
  exact π.injective.comp (Fintype.equivFin _).symm.injective

theorem subset_fold (s : Finset (Edge d)) (l : List (Edge d)) :
    s ⊆ l.foldl step s := by
  induction l generalizing s with
  | nil => exact Subset.rfl
  | cons e l ih =>
    apply Subset.trans _ (ih (step s e))
    unfold step
    split
    · exact subset_insert _ _
    · exact Subset.rfl

theorem free_subset {s t : Finset (Edge d)} (h : Free t) (hst : s ⊆ t) : Free s :=
  fun x i j hij a b c e => h x i j hij (hst a) (hst b) (hst c) (hst e)

theorem considered (s : Finset (Edge d)) (l : List (Edge d)) (e : Edge d)
    (he : e ∈ l) (hf : Free (insert e (l.foldl step s))) : e ∈ l.foldl step s := by
  induction l generalizing s with
  | nil => simp at he
  | cons a l ih =>
    rcases List.mem_cons.mp he with h | h
    · subst a
      have ok : Free (insert e s) :=
        free_subset hf (insert_subset_insert e (subset_fold s (e :: l)))
      exact subset_fold (step s e) l (by simp [step, ok])
    · exact ih (step s a) h hf

theorem maximal (π : Order d) (e : Edge d) (h : Free (insert e (terminal π))) :
    e ∈ terminal π :=
  considered _ _ _ (mem_schedule π e) h

def directions (s : Finset (Edge d)) (x : Vertex d) : Finset (Fin d) :=
  univ.filter fun i => side x i ∈ s

/-- Failure of an early two-edge certificate at a surviving star. -/
theorem no_pair (π : Order d) (early : Finset (Edge d)) (he : early ⊆ terminal π)
    (x : Vertex d) (I : Finset (Fin d)) (hs : I ⊆ directions (terminal π) x)
    {i j : Fin d} (hi : i ∈ I) (hj : j ∈ I) (hne : i ≠ j)
    (ha : side (flip x i) j ∈ early) : side (flip x j) i ∉ early :=
  fun hb => free_run (schedule π) x i j hne (mem_filter.mp (hs hi)).2
    (mem_filter.mp (hs hj)).2 (he ha) (he hb)

theorem bound_edges (s : Finset (Edge d)) :
    s.card ≤ ∑ x : Vertex d, (directions s x).card := by
  let part := fun x => (directions s x).image (side x)
  have sub : s ⊆ univ.biUnion part := by
    intro e he
    rcases e with ⟨⟨i,x⟩,h⟩
    have hx : x i = false := h
    have eq : side x i = ⟨(i,x),h⟩ := by
      apply Subtype.ext
      change (i, Function.update x i false) = (i,x)
      rw [← hx, Function.update_eq_self]
    apply mem_biUnion.mpr
    refine ⟨x, mem_univ _, mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, ?_⟩, eq⟩⟩
    rwa [eq]
  exact (card_le_card sub).trans (card_biUnion_le.trans
    (sum_le_sum fun _ _ => card_image_le))

end Response.Cube
