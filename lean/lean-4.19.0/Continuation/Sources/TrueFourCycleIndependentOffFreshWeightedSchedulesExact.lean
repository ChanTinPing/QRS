module

public import TrueFourCycleIndependentOffFreshPositiveSpineConverse
public import BookPrivateCavitySameMStaticTrueDegreeGateWeightedSchedules
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.PriorityClockLaw MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

/-- Exact scheduled weight after checking both directions on the
same coordinate tape. The reverse direction may discard only a
base-null set (for instance clocks outside (0,1]). -/
theorem off_fresh_weighted_schedules_exact {I : Type*} [Fintype I] {n : ℕ}
    (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] (hn : Fintype.card I=n)
    (w : ℝ→ℝ≥0∞) (hw : Measurable w) (hPos : (∫⁻ t,w t ∂μ)≠0)
    (hFin : (∫⁻ t,w t ∂μ)≠⊤)
    (A : Set (I→ℝ)) (hA : MeasurableSet A) (S : Finset (Fin n ≃ I))
    (hCover : ∀ x∈A,Function.Injective x→x∈rankingEvent S)
    (hReverse : ∀ᵐ x ∂(Measure.pi fun _ : I=>μ),x∈rankingEvent S→x∈A) :
    (∫⁻ x in A,∏ i,w (x i) ∂(Measure.pi fun _ : I=>μ)) =
      (∫⁻ t,w t ∂μ)^n*((S.card:ℝ≥0∞)*(n.factorial:ℝ≥0∞)⁻¹) := by
  apply le_antisymm (degree_gate_weighted_schedules_upper μ hn w hw hPos hFin A hA S hCover)
  let ν := μ.withDensity w
  have hν : ν Set.univ=∫⁻ t,w t ∂μ := by simp [ν,withDensity_apply _ MeasurableSet.univ]
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity hFin
  let : NullSingletonClass ν := ⟨fun x=>withDensity_absolutelyContinuous μ w (measure_singleton x)⟩
  rw [←withDensity_apply _ hA,degree_gate_pi_weight w hw hFin]
  have hPosν : ν Set.univ≠0 := hν ▸ hPos
  have hAbs : (Measure.pi fun _ : I=>ν) ≪ (Measure.pi fun _ : I=>μ) := by
    rw [←degree_gate_pi_weight w hw hFin]
    exact withDensity_absolutelyContinuous _ _
  have hR := hReverse.filter_mono hAbs.ae_le
  calc
    _ = (Measure.pi fun _ : I=>ν) (rankingEvent S) := by
      rw [degree_gate_weighted_ranking (I:=I) ν hn hPosν S,hν]
    _ ≤ _ := measure_mono_ae hR

#print axioms off_fresh_weighted_schedules_exact
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
