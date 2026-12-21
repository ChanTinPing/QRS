module

public import SATReverseActualVariableTilt
@[expose] public section

/-! A visible comparison transition is normalized on every
reachable bit. Zero weights may be completed by a fixed probability
law, determined by the visible data alone. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory InformationTheory
namespace Response.SATModel.ReverseReport

variable {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]

theorem visibleTransition_probability (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    {τ : Measure U} [IsFiniteMeasure τ]
    {y : U→ℝ} (hy : Measurable y) (hY : ∀ w,y w∈Icc 0 1)
    {b : Bool} (hb : 0<reverseBitMean τ y b) :
    IsProbabilityMeasure (visibleTransition ξ x τ y b) := by
  let g := fun u=>bitMass (y u) b
  have hg : Measurable g := reverseBit_measurable hy b
  have h0 (w : U) : 0≤g w := (bitMass_mem (hY w) b).1
  have hi : Integrable g τ := (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
    (.of_forall fun w=>by rw [Real.norm_of_nonneg (h0 w)]; exact (bitMass_mem (hY w) b).2)
  let M := positiveTilt (μ:=τ) (fun u=>g u/reverseBitMean τ y b)
  let _ : IsProbabilityMeasure M := paidPositiveTilt_probability τ hi (.of_forall h0) hb rfl
  let F := reverseBitLikelihood τ y b ∘ x
  obtain ⟨_,hF,hB⟩ := reciprocalLikelihood_real_bounds ξ M hx hy (.of_forall hY) hH
  have h1 : 0<(∫ a,F a ∂ξ) := by
    have h := integral_mono (integrable_const (1:ℝ)) hF (fun a=>(hB a).1)
    rw [integral_const,probReal_univ,one_smul] at h
    exact zero_lt_one.trans_le h
  exact paidPositiveTilt_probability ξ hF (.of_forall fun a=>zero_le_one.trans (hB a).1) h1 rfl

def completedTransition (ξ : Measure A) (x : A→InteriorField)
    (τ : Measure U) (y : U→ℝ) (b : Bool) : Measure A :=
  if 0<reverseBitMean τ y b then visibleTransition ξ x τ y b else ξ

theorem completedTransition_probability (ξ : Measure A) [IsProbabilityMeasure ξ]
    {x : A→InteriorField} (hx : Measurable x)
    (hH : Integrable (fieldInverse ∘ x) ξ)
    (τ : Measure U) [IsFiniteMeasure τ]
    {y : U→ℝ} (hy : Measurable y) (hY : ∀ w,y w∈Icc 0 1) (b : Bool) :
    IsProbabilityMeasure (completedTransition ξ x τ y b) := by
  unfold completedTransition
  split
  · exact visibleTransition_probability ξ hx hH hy hY ‹_›
  · infer_instance

theorem completedTransition_eq_live (ξ : Measure A) (x : A→InteriorField)
    {ν τ : Measure U} [IsFiniteMeasure τ] (hAC : ν ≪ τ)
    {y : U→ℝ} (hy : Measurable y) (hY : ∀ w,y w∈Icc 0 1)
    {b : Bool} (hb : 0<reverseBitMean ν y b) :
    completedTransition ξ x τ y b=visibleTransition ξ x τ y b := by
  exact ite_eq_left (reverseBitMean_pos_mono hAC hy hY b hb)

#print axioms completedTransition_probability
#print axioms completedTransition_eq_live
end Response.SATModel.ReverseReport
