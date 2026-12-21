module

public import Response.Cube.QueryClock
@[expose] public section

noncomputable section
open Set MeasureTheory
open scoped Classical
namespace Response.Cube.Ideal
open Forest Clock

variable {d n : ℕ} {W : Finset (Edge d)}

def labelOne (_f : W ≃ Fin 1) (u : ℝ) : W → ℝ := fun _ => u

theorem labelOne_law (f : W ≃ Fin 1) : Draw coin (clocks W) (labelOne f) :=
  (Clock.reindex f).comp (measurePreserving_piUnique (fun _ : Fin 1 => uniform)).symm

def labelTwo (f : W ≃ Fin 2) (u : ℝ × ℝ) : W → ℝ :=
  fun i => ![u.1,u.2] (f i)

theorem labelTwo_law (f : W ≃ Fin 2) :
    Draw (pair coin coin) (clocks W) (labelTwo f) :=
  (Clock.reindex f).comp (measurePreserving_piFinTwo (fun _ => uniform)).symm

theorem labelTwo_active (f : W ≃ Fin 2) (u : ℝ × ℝ) (t : ℝ) :
    labelTwo f u ∈ activeAll W t ↔ u.1 ≤ t ∧ u.2 ≤ t := by
  rw [active_iff]
  constructor
  · intro h
    have a := h (f.symm 0)
    have b := h (f.symm 1)
    rw [labelTwo,f.apply_symm_apply] at a b
    exact ⟨a,b⟩
  · intro h i
    unfold labelTwo
    generalize f i = z
    fin_cases z
    · exact h.1
    · exact h.2

abbrev oneTail (d n : ℕ) := pair (Route.rows d n) (root d n).X

def single (d n : ℕ) {W : Finset (Edge d)} (f : W ≃ Fin 1) (t : ℝ) :
    Layout (sample d n) (oneTail d n) W where
  times x := labelOne f x.1.1
  other x := (x.1.2,x.2)
  law := ((labelOne_law f).prod (MeasurePreserving.id (oneTail d n).μ)).comp
    (measurePreserving_prodAssoc uniform (Route.rows d n).μ (root d n).X.μ)
  event := Set.univ ×ˢ active d n t
  meas := MeasurableSet.univ.prod (Projection.active_meas d n t)

def double (d n : ℕ) {W : Finset (Edge d)} (f : W ≃ Fin 2) :
    Layout (sample d n) (desc d n) W where
  times x := labelTwo f (x.1.1,x.2.1)
  other := rowsOf
  law := ((labelTwo_law f).prod (MeasurePreserving.id (desc d n).μ)).comp
    (regroup coin (Route.rows d n))
  event := Set.univ
  meas := MeasurableSet.univ

theorem single_live (f : W ≃ Fin 1) (t : ℝ) :
    live d n t = (single d n f t).condition (activeAll W t) := by
  ext x
  change (x.1.1 ≤ t ∧ x.2.1 ≤ t) ↔ labelOne f x.1.1 ∈ activeAll W t ∧
    ((x.1.2,x.2) ∈ (Set.univ : Set (Route.rows d n).Ω) ×ˢ active d n t)
  rw [active_iff]
  exact ⟨fun h => ⟨fun _ => h.1,mem_univ _,h.2⟩,fun h => ⟨h.1 (f.symm 0),h.2.2⟩⟩

theorem double_live (f : W ≃ Fin 2) (t : ℝ) :
    live d n t = (double d n f).condition (activeAll W t) := by
  ext x
  change (x.1.1 ≤ t ∧ x.2.1 ≤ t) ↔ labelTwo f (x.1.1,x.2.1) ∈ activeAll W t ∧
    rowsOf x ∈ (Set.univ : Set (desc d n).Ω)
  rw [labelTwo_active]
  exact ⟨fun h => ⟨h,mem_univ _⟩,fun h => h.1⟩

def previous {K : Finset (Edge d)} (u : Disjoint K W) (f : W ≃ Fin 2) (n : ℕ) :
    Layout (pair (clocks K) (sample d n)) (desc d n) (K ∪ W) where
  times x := Clock.join u x.1 ((double d n f).times x.2)
  other x := rowsOf x.2
  law := ((measurePreserving_piFinsetUnion u (fun _ => uniform)).prod
    (MeasurePreserving.id (desc d n).μ)).comp
      ((measurePreserving_prodAssoc (clocks K).μ (clocks W).μ (desc d n).μ).symm.comp
        (((MeasurePreserving.id (clocks K).μ)).prod (double d n f).law))
  event := Set.univ
  meas := MeasurableSet.univ

theorem previous_live {K : Finset (Edge d)} (u : Disjoint K W) (f : W ≃ Fin 2)
    (ρ : Ranking K) (t : ℝ) :
    bin t ρ ×ˢ live d n t = (previous u f n).condition
      (refinement Finset.subset_union_left ρ t) := by
  ext x
  rw [double_live f]
  let y := (double d n f).times x.2
  change (x.1 ∈ activeAll K t ∧ x.1 ∈ orderedBy ρ) ∧
    (y ∈ activeAll W t ∧ rowsOf x.2 ∈ (Set.univ : Set (desc d n).Ω)) ↔
    (Clock.join u x.1 y ∈ activeAll (K ∪ W) t ∧
      Clock.restrict Finset.subset_union_left (Clock.join u x.1 y) ∈ orderedBy ρ) ∧
      rowsOf x.2 ∈ (Set.univ : Set (desc d n).Ω)
  rw [active_join,Clock.left]
  tauto

end Response.Cube.Ideal
