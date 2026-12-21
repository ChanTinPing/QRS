module

public import Response.ERLower.QRSColourER
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
@[expose] public section

/-! A finite selector is a real retained first-stage record. Given its
whole word, the physical continuous observations are integrated under
their conditional laws, not replaced by marginals of unrelated words.
This is the bridge from continuous experiments to the verified finite
marked polynomial derivative. -/
open scoped Classical BigOperators
open Finset MeasureTheory Response.ER Response.ER.Probe
noncomputable section
namespace Response.ERLower.QRSColour

variable {I B T : Type} [Fintype I] [DecidableEq I] [Fintype B] [MeasurableSpace T]

def selectorLaw (w : Probe.Law B) (M : B → ProbabilityMeasure T) : ProbabilityMeasure T :=
  ⟨∑ b, ENNReal.ofReal (w.w b) • (M b).toMeasure, ⟨by
    simp only [Measure.finsetSum_apply,_root_.smul_apply,
      measure_univ,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun b _ => w.nonneg b),w.total,ENNReal.ofReal_one]⟩⟩

@[simp] theorem selector_measure (w : Probe.Law B) (M : B → ProbabilityMeasure T) :
    (selectorLaw w M).toMeasure=∑ b, ENNReal.ofReal (w.w b) • (M b).toMeasure := rfl

def selectedPhysical (M : I → B → ProbabilityMeasure T) (x : I → B) :
    ProbabilityMeasure (I → T) := ProbabilityMeasure.pi (fun i => M i (x i))

omit [DecidableEq I] [Fintype B] in
@[simp] theorem selected_physical_measure (M : I → B → ProbabilityMeasure T) (x : I → B) :
    (selectedPhysical M x).toMeasure=Measure.pi (fun i => (M i (x i)).toMeasure) := rfl

def selectorWeight (w : I → Probe.Law B) (x : I→B) : ℝ :=
  ∏ i,(w i).w (x i)

theorem product_selectors_exact (w : I → Probe.Law B) (M : I → B → ProbabilityMeasure T) :
    Measure.pi (fun i => (selectorLaw (w i) (M i)).toMeasure) =
      ∑ x : I → B, ENNReal.ofReal (selectorWeight w x) • (selectedPhysical M x).toMeasure := by
  apply Measure.pi_eq
  intro s _
  simp only [Measure.finsetSum_apply,_root_.smul_apply,selected_physical_measure,
    Measure.pi_pi,selector_measure,selectorWeight,smul_eq_mul]
  simp_rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => (w i).nonneg _),Finset.prod_mul_distrib]

variable [TopologicalSpace T] [CompactSpace T] [BorelSpace T] [SecondCountableTopology T]

theorem product_selectors_integral (w : I → Probe.Law B) (M : I → B → ProbabilityMeasure T)
    (F : C(I→T,ℝ)) :
    (∫ x,F x ∂Measure.pi (fun i => (selectorLaw (w i) (M i)).toMeasure)) =
      ∑ q : I → B, selectorWeight w q*(∫ x,F x ∂(selectedPhysical M q).toMeasure) := by
  rw [product_selectors_exact,integral_finsetSum_measure]
  · apply sum_congr rfl
    intro q _
    have h : 0≤selectorWeight w q := prod_nonneg (fun i _ => (w i).nonneg _)
    rw [integral_smul_measure,ENNReal.toReal_ofReal h,smul_eq_mul]
  · intro q _
    exact (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).smul_measure
      ENNReal.ofReal_ne_top

end Response.ERLower.QRSColour

#print axioms Response.ERLower.QRSColour.product_selectors_exact
#print axioms Response.ERLower.QRSColour.product_selectors_integral