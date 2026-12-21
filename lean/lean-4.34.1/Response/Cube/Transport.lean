module

public import Response.Cube.Shuffle
@[expose] public section

noncomputable section
open Set MeasureTheory
namespace Response.Cube.Ideal
open Spine

theorem subtree_uniform (d n : ℕ) :
    ∃ u, Draw (subtree d n).X coin u := by
  cases n
  · exact ⟨Prod.fst,measurePreserving_fst⟩
  · exact ⟨Prod.fst,measurePreserving_fst⟩

structure Traced (d n m k : ℕ) where
  P : Spine
  valid : Built d k P
  proj : (row (subtree d n) m).Ω → P.X.Ω
  law : Draw (row (subtree d n) m) P.X proj

namespace Traced

theorem base_exists (d n m : ℕ) (hm : 0 < m) :
    Nonempty (Traced d n m 0) := by
  obtain ⟨u,h⟩ := subtree_uniform d n
  let X := (subtree d n).X
  have p := measurePreserving_eval (fun _ : Fin m => (iid 3 X).μ) (⟨0,hm⟩ : Fin m)
  have q := measurePreserving_eval (fun _ : Fin 3 => X.μ) (0 : Fin 3)
  exact ⟨⟨Spine.empty,.nil,_,h.comp (q.comp p)⟩⟩

variable {d n m k : ℕ}

def step (p : Traced d n (d-2) k) (hm : d-2 ≤ m+1)
    (j : Fin (m+1)) (i : Fin 3) (flip sib : Bool) : Traced d (n+1) (m+1) (k+1) where
  P := p.P.extend d n m sib
  valid := .cons n m sib hm p.valid
  proj := extract (Y:=row (subtree d n) (d-2)) (Z:=p.P.X) p.proj j i flip sib
  law := extract_law p.law j i flip sib

def visits (p : Traced d n m k) (t : ℝ) := p.proj ⁻¹' p.P.below t

theorem visits_meas (p : Traced d n m k) (t : ℝ) :
    MeasurableSet (p.visits t) := (p.P.below_meas t).preimage p.law.measurable

theorem visits_eq (p : Traced d n m k) (t : ℝ) :
    (row (subtree d n) m).μ.real (p.visits t) = p.P.X.μ.real (p.P.below t) :=
  p.law.measureReal_preimage (p.P.below_meas t).nullMeasurableSet

def time (p : Traced d n m k) (x : (row (subtree d n) m).Ω) :=
  p.P.first (p.proj x)

/-- The tested factor was reached in the parent row. The merge
reached the next event before any sibling had a successful blocker. -/
theorem reaches (p : Traced d n (d-2) k) (hm : d-2 ≤ m+1)
    (j : Fin (m+1)) (i : Fin 3) (flip sib : Bool)
    (x : (row (subtree d (n+1)) (m+1)).Ω) (t u : ℝ)
    (maximal : (if sib then (x j (last i flip)).1 else (x j i).1) = u)
    (bound : u ≤ t)
    (sides : ∀ a, (x j a).1 ≤ u)
    (inside : (x j i).2 ∈ p.visits u)
    (before : p.time (x j i).2 < (x j i).1)
    (parent : (fun h => x (j.succAbove h)) ∈ pass (subtree d (n+1)).X m
      ((subtree d (n+1)).atTime u))
    (siblings : ∀ a, a ≠ i → (x j a).2 ∈ pass (subtree d n).X (d-2)
      ((subtree d n).atTime (min (p.time (x j i).2) (x j a).1))) :
    x ∈ (p.step hm j i flip sib).visits t := by
  have a := siblings (side i flip) (Fin.succAbove_ne _ _)
  have b := siblings (last i flip) (Fin.succAbove_ne _ _)
  have s : p.time (x j i).2 ≤ u := before.le.trans (sides _)
  subst u
  cases sib
  · exact ⟨⟨inside.1,s,parent,⟨sides _,a⟩,⟨sides _,b⟩⟩,bound⟩
  · change p.time (x j i).2 ≤ (x j (last i flip)).1 at s
    rw [min_eq_left s] at b
    exact ⟨⟨inside.1,s,parent,⟨sides _,a⟩,⟨⟨before,sides _⟩,b⟩⟩,bound⟩

end Traced
end Response.Cube.Ideal
