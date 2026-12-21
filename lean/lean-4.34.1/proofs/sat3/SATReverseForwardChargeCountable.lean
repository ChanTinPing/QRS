module

public import SATReverseFixedCavityDisintegration
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
@[expose] public section

/-! Nonnegative sum of the actual forward (7) charge over all
positive literal report cells. This transports the same measured
weighted variance to the format used by the countable Palm sums. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open Set MeasureTheory Filter ProbabilityTheory
namespace Response.SATModel.ReverseReport

variable {A J : Type*} [mA : MeasurableSpace A] [MeasurableSpace J]
variable [Countable J] [MeasurableSingletonClass J]
variable (μ : Measure A) [IsProbabilityMeasure μ]

def cavityPairCharge (b f : A→ℝ) (p : A×A) : ℝ :=
  (max (b p.1) (b p.2))^8 * |f p.1-f p.2|^2

omit mA in
theorem cavityPairCharge_eq (b f : A→ℝ) (p : A×A) :
    cavityPairCharge b f p=(max (b p.1) (b p.2))^8 * |f p.1-f p.2|^2 := rfl

omit [Countable J] in
theorem forward_charge_countable (b f : A→ℝ) (hb : Integrable b μ) (hB : ∀ a,0≤b a)
    {r : A→J} (hr : Measurable r) :
    (∫⁻ p,ENNReal.ofReal (fixedInvMean μ b r p.1 * cavityPairCharge b f p)
      ∂fixedReportPair μ r) =
    ∑' j,μ (r ⁻¹' {j}) * ENNReal.ofReal (∫ a,b a ∂reportCavity μ r j) *
      (∫⁻ p,ENNReal.ofReal (cavityPairCharge b f p)
        ∂(reportCavity μ r j).prod (reportCavity μ r j)) := by
  unfold fixedReportPair
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro j
  let E := r ⁻¹' ({j}:Set J)
  let C := reportCavity μ r j
  rw [fixedReportPairAt_cavity,lintegral_smul_measure,smul_eq_mul]
  by_cases h : μ E=0
  · change μ E * _=μ E * _ * _
    simp [h]
  let _ : IsProbabilityMeasure C := cond_isProbabilityMeasure h
  have hE : MeasurableSet E := (measurableSet_singleton j).preimage hr
  have hC : ∀ᵐ a ∂C,r a=j := by
    change ∀ᵐ a ∂((μ E)⁻¹ • μ.restrict E),r a=j
    exact Measure.ae_smul_measure ((ae_restrict_mem hE).mono fun _ ha=>ha) _
  have hEq : ∀ᵐ p ∂C.prod C,
      fixedInvMean μ b r p.1=(∫ a,b a ∂C) :=
    (Measure.quasiMeasurePreserving_fst.ae hC).mono (fun _ hp=>fixedInvMean_eq_cavity μ hr hb h hp)
  have hPos : 0 ≤ ∫ a,b a ∂C := integral_nonneg hB
  have hRep : ∀ᵐ p ∂C.prod C,
      ENNReal.ofReal (fixedInvMean μ b r p.1*cavityPairCharge b f p)
        = ENNReal.ofReal (∫ a,b a ∂C)*ENNReal.ofReal (cavityPairCharge b f p) := by
    filter_upwards [hEq] with p hp
    rw [hp,ENNReal.ofReal_mul hPos]
  change μ E*(∫⁻ p,ENNReal.ofReal
    (fixedInvMean μ b r p.1*cavityPairCharge b f p) ∂C.prod C)=μ E * _ * _
  rw [lintegral_congr_ae hRep]
  rw [lintegral_const_mul']
  · rw [mul_assoc]
  · exact ENNReal.ofReal_ne_top

#print axioms forward_charge_countable
end Response.SATModel.ReverseReport

