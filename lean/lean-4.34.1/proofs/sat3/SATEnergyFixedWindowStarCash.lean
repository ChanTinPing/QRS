module

public import SATEnergyPhysicalCharges
public import SATEnergyTwoCharges
public import SATEnergyFixedWindowNormalize
@[expose] public section

/-! Translate the atomic cross-entropy series back to a signed physical
integral without assuming integrability of the log likelihood. -/
noncomputable section
open scoped Classical Topology ENNReal ProbabilityTheory
open Finset MeasureTheory ProbabilityTheory Response.SATGraph Filter Real
namespace Response.SATModel.ReverseReport.Cavity
open EnergyBridge Reveal ER WindowTrace.FixedBank.Palm
set_option maxHeartbeats 650000
set_option Elab.async false

variable {m n d : ℕ} {Γ : SignedReports d}


def paidWord (Γ : SignedReports d) (s : Bool) (t : PublicType) (w : words d t) :=
  starPrice Γ s t w - log (typeRate d s t).toReal

theorem paidWord_hs (h : CountableFixed d Γ) (s : Bool) (t : PublicType)
    (ht : (typeRate d s t).toReal ≠ 0) :
    HasSum (fun w => (wordRate d s t w).toReal * paidWord Γ s t w) (starCharge Γ s t) := by
  have hw : HasSum (fun w => (wordRate d s t w).toReal) (typeRate d s t).toReal := by
    rw [typeRate,ENNReal.tsum_toReal_eq (native_word_lt d s t)]
    exact (ENNReal.summable_toReal (native_type_lt d s t)).hasSum
  have hl := (star_credit h s t ht).sub (hw.mul_right (log (typeRate d s t).toReal))
  simp only [cash,add_sub_cancel_right] at hl
  simp only [paidWord,mul_sub]
  exact hl

theorem paidWord_measure {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (h : CountableFixed d Γ) (s : Bool) (t : PublicType)
    {c : ℝ≥0∞} (hc : c ≠ 0) (ht : c ≠ ∞)
    {a : X → words d t} (ha : Measurable a)
    (hw : ∀ w, wordRate d s t w = c * μ (a ⁻¹' {w})) :
    Integrable (fun x => paidWord Γ s t (a x)) μ ∧
    starCharge Γ s t = c.toReal * ∫ x, paidWord Γ s t (a x) ∂μ := by
  let ν := (c • μ).map a
  have hν : IsFiniteMeasure (c • μ) := by
    constructor
    rw [_root_.smul_apply,measure_univ,smul_eq_mul,mul_one]
    exact lt_top_iff_ne_top.mpr ht
  let _ : IsFiniteMeasure ν := Measure.isFiniteMeasure_map _ _
  have he (w) : ν {w} = wordRate d s t w := by
    unfold ν
    rw [hw,Measure.map_apply ha (measurableSet_singleton _)]
    rfl
  have hex : (typeRate d s t).toReal ≠ 0 := by
    apply (ENNReal.toReal_pos _ (native_type_lt d s t)).ne'
    intro hz
    have h0 : ∀ w, ν {w} = 0 := fun w => (he w).trans ((_root_.tsum_eq_zero_iff (α := ENNReal)).mp hz w)
    have hν0 : ν = 0 := by
      rw [←Measure.sum_smul_dirac ν]
      simp [h0]
    have Hu : ν Set.univ = 0 := by simp [hν0]
    unfold ν at Hu
    simp [Measure.map_apply ha MeasurableSet.univ,hc] at Hu
  have hs := paidWord_hs h s t hex
  simp_rw [←he] at hs
  obtain ⟨hi,hr⟩ := atomic_payment (μ:=ν) (f:=paidWord Γ s t) hs
  have hm := (measurable_of_countable (paidWord Γ s t)).aestronglyMeasurable (μ:=ν)
  have hp := (integrable_map_measure hm ha.aemeasurable).mp hi
  refine ⟨(integrable_smul_measure hc ht).mp hp,?_⟩
  exact hr.symm.trans ((integral_map ha.aemeasurable hm).trans (integral_smul_measure ..))

theorem star_summable (h : CountableFixed d Γ) (s : Bool) :
    Summable (starCharge Γ s) :=
  Summable.of_nonneg_of_le (fun t => (active_bounds Γ s t h.bary).1)
    (fun t => (active_bounds Γ s t h.bary).2) (nativeTax_sum d s).summable

#print axioms paidWord_measure
end Response.SATModel.ReverseReport.Cavity
end
