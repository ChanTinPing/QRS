module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.Data.Fintype.BigOperators
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped BigOperators ENNReal
noncomputable section

theorem effective_coordinate_tie_null {I : Type*} [Fintype I]
    (μ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] [∀ i,NullSingletonClass (μ i)] (i : I) (v : ℝ) :
    Measure.pi μ {x : I→ℝ | x i=v}=0 := by
  classical
  let box (j : I) : Set ℝ := if j=i then {v} else Set.univ
  have hE : {x : I→ℝ | x i=v}=Set.univ.pi box := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_univ_pi]
    constructor
    · intro h j
      by_cases hj : j=i
      · subst j; simp [box,h]
      · simp [box,hj]
    · intro h
      simpa [box] using h i
  rw [hE,Measure.pi_pi]
  exact prod_eq_zero (mem_univ i) (by simp [box])

/-- Independent private death times may have atoms (for example, the
"never dies" sentinel). A named clock is nevertheless almost surely
different from every port death, because only the named clock must be
atomless. -/
theorem effective_named_clock_not_tied_to_any_death {I J : Type*} [Fintype I] [Fintype J]
    (μ : I→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)] [∀ i,NullSingletonClass (μ i)]
    (ν : J→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)] :
    ∀ᵐ z ∂(Measure.pi μ).prod (Measure.pi ν), ∀ i j,z.1 i ≠ z.2 j := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  rw [ae_iff]
  have hm₁ : Measurable (fun z : (I→ℝ)×(J→ℝ)=>z.1 i) := (measurable_pi_apply i).comp measurable_fst
  have hm₂ : Measurable (fun z : (I→ℝ)×(J→ℝ)=>z.2 j) := (measurable_pi_apply j).comp measurable_snd
  simp only [ne_eq,not_not]
  rw [Measure.prod_apply_symm (measurableSet_eq_fun hm₁ hm₂)]
  have hZ (y : J→ℝ) : (Measure.pi μ) ((fun x : I→ℝ=>(x,y)) ⁻¹'
      {z : (I→ℝ)×(J→ℝ) | z.1 i=z.2 j})=0 := effective_coordinate_tie_null μ i (y j)
  simp_rw [hZ]
  exact lintegral_zero

#print axioms effective_named_clock_not_tied_to_any_death
end
end JSP960.TrueFourCycle
