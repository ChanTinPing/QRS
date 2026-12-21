module

public import BookPrivateCavitySameMStaticTrueDegreeGateCoordinateMixture
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open scoped Classical BigOperators ENNReal
noncomputable section

theorem degree_gate_integral_finite_bern {I : Type*} [Fintype I] [DecidableEq I]
    (A : Finset I) (a : ℝ≥0∞) (ha : a≤1)
    (f : (I→ℝ)→ℝ) (hf : Measurable f) (K : ℝ) (hK : ∀ x,|f x|≤K) :
    let μ := Measure.pi (fun _ : I=>clockMeasure)
    let c (i : I) := if i∈A then a else 0
    let q (S : Finset I) := ∫ x,f (fun i=>if i∈S then 0 else x i) ∂μ
    (∫ x,f x ∂(Measure.pi fun i=>degreeGateZeroClock (c i))) =
      degreeGateMean q A.toList ∅ a.toReal := by
  intro μ c q
  have hc (i : I) : c i≤1 := by by_cases hi : i∈A <;> simp [c,hi,ha]
  letI (i : I) : Fact (c i≤1) := ⟨hc i⟩
  letI (i : I) : IsProbabilityMeasure (degreeGateBitLaw (c i)) := inferInstance
  let ν := Measure.pi (fun i=>degreeGateBitLaw (c i))
  let p (x : (I→Bool)×(I→ℝ)) := f (degreeGateCoordinateCollapse x)
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  letI : IsProbabilityMeasure μ := by unfold μ; infer_instance
  have hpM : Measurable p := hf.comp degree_gate_coordinate_collapse_measurable
  have hp : Integrable p (ν.prod μ) :=
    (integrable_const K).mono' hpM.aestronglyMeasurable (Filter.Eventually.of_forall fun x=>hK _)
  have hM := degree_gate_coordinate_collapse_law c hc
  rw [←hM.map_eq,integral_map hM.measurable.aemeasurable hf.aestronglyMeasurable]
  change (∫ x,p x ∂ν.prod μ)=_
  rw [integral_prod p hp,integral_fintype _ hp.integral_prod_left]
  have hEq (b : I→Bool) : (∫ x,p (b,x) ∂μ)=q (degreeGateCoinPick b) := by
    unfold q
    apply integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x
    apply congrArg f
    funext i
    cases h : b i <;> simp [p,degreeGateCoordinateCollapse,degreeGateCollapseBit,degreeGateCoinPick,h]
  simp_rw [hEq]
  exact degree_gate_coin_law_average A a ha q

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
