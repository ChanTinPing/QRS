module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TrueFourCycleActualClipEnvelope
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set
noncomputable section

/-- Raw scan survivals on the same ideal padded tape are compared by
their actual symmetric difference, never by factorizing the two worlds. -/
theorem actual_coupled_survival_marginal_change
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B) :
    |(μ A).toReal-(μ B).toReal|≤(μ ((A\B)∪(B\A))).toReal := by
  classical
  let f := A.indicator (fun _=>(1:ℝ))
  let g := B.indicator (fun _=>(1:ℝ))
  let E := (A\B)∪(B\A)
  have hE : MeasurableSet E := (hA.diff hB).union (hB.diff hA)
  have hf : Integrable f μ := (integrable_const (1:ℝ)).indicator hA
  have hg : Integrable g μ := (integrable_const (1:ℝ)).indicator hB
  have hAbs : (fun x=>|f x-g x|)=E.indicator (fun _=>(1:ℝ)) := by
    funext x
    by_cases ha : x∈A <;> by_cases hb : x∈B <;>
      simp [f,g,E,Set.indicator,ha,hb]
  have h1 (S : Set Ω) (hs : MeasurableSet S) :
      (∫ x,S.indicator (fun _=>(1:ℝ)) x ∂μ)=(μ S).toReal := by
    rw [integral_indicator hs]
    simp [Measure.real]
  calc
    _ = |∫ x,f x-g x ∂μ| := by
      rw [integral_sub hf hg,h1 A hA,h1 B hB]
    _ ≤ ∫ x,|f x-g x| ∂μ := abs_integral_le_integral_abs
    _ = _ := by rw [hAbs,h1 E hE]

/-- The clipping scalar is fed by exactly the raw coupled-change mass
and the clean/dirty split of the all-off one-root query. -/
theorem clipping_cost_from_coupled_sweeps
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (A B : Set Ω) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (m clean dirty U : ℝ)
    (hIncident : m≤(μ A).toReal) (hAllOff : (μ B).toReal≤clean+dirty)
    (hClean : clean≤U) (hDirty : 0≤dirty) :
    |m-min m U|≤dirty+(μ ((A\B)∪(B\A))).toReal := by
  have hSide := (le_abs_self ((μ A).toReal-(μ B).toReal)).trans
    (actual_coupled_survival_marginal_change μ A B hA hB)
  apply incident_last_actual_clip_cost m (μ A).toReal (μ B).toReal clean dirty
    (μ ((A\B)∪(B\A))).toReal U hIncident _ hAllOff hClean hDirty ENNReal.toReal_nonneg
  linarith

#print axioms clipping_cost_from_coupled_sweeps
end
end JSP960.TrueFourCycle
