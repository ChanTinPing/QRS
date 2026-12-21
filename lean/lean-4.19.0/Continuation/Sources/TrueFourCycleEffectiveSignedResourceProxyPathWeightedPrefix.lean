module

public import TrueFourCycleEffectiveProbeOrderTail
public import TrueFourCyclePaidChainMeasure
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical ENNReal BigOperators
noncomputable section

/-- All marks keep their squared-survival density, but only d of
them must be ordered. This is a finite-mass clock law, not the
original uniform measure after imposing the order. -/
theorem effective_proxy_weighted_prefix_both_directions {L d : ℕ} (hd : d≤L)
    (D t : ℝ) (hD : 0<D) :
    let μ := Measure.pi (fun _ : Fin L=>clockMeasure)
    let w (m : Fin L→ℝ) := ∏ j,weightENN D (m j)
    let A := ENNReal.ofReal (paidWindowMass D 1)^L*(d.factorial:ℝ≥0∞)⁻¹
    (∫⁻ m in {m | EffectiveOrderedMarkPrefix m d t},w m ∂μ)≤A ∧
    (∫⁻ m in {m | EffectiveOrderedMarkPrefix (fun i=>m i.rev) d t},w m ∂μ)≤A := by
  classical
  intro μ w A
  let ν := clockMeasure.withDensity (weightENN D)
  let a := ENNReal.ofReal (paidWindowMass D 1)
  have hMass : ν univ=a := by
    unfold ν
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    exact unit_paid_pair_weight_marginal D hD
  have ha : 0<a := by
    apply ENNReal.ofReal_pos.mpr
    unfold paidWindowMass
    exact div_pos (Real.log_pos (by nlinarith)) (by positivity)
  have haTop : a≠⊤ := ENNReal.ofReal_ne_top
  letI : IsFiniteMeasure ν := ⟨by rw [hMass]; exact lt_top_iff_ne_top.mpr haTop⟩
  let μ₁ : Measure ℝ := a⁻¹ • ν
  letI : IsProbabilityMeasure μ₁ := ⟨by
    rw [show μ₁ univ=a⁻¹*ν univ from Measure.smul_apply _ _ _,hMass]
    exact ENNReal.inv_mul_cancel ha.ne' haTop⟩
  letI : NoAtoms clockMeasure := by unfold clockMeasure; infer_instance
  letI : NoAtoms ν := ⟨fun x=>withDensity_absolutelyContinuous clockMeasure _
    (measure_singleton x)⟩
  letI : NoAtoms μ₁ := ⟨fun x=>by
    rw [show μ₁ ({x}:Set ℝ)=a⁻¹*ν {x} from Measure.smul_apply _ _ _,measure_singleton,mul_zero]⟩
  have hScale : a • μ₁=ν := by
    unfold μ₁
    rw [smul_smul,ENNReal.mul_inv_cancel ha.ne' haTop,one_smul]
  have hPi : (Measure.pi (fun _ : Fin L=>ν))=a^L • PriorityClockLaw.clockMeasure μ₁ := by
    apply Measure.pi_eq
    intro s _
    rw [Measure.smul_apply,smul_eq_mul,PriorityClockLaw.clockMeasure,Measure.pi_pi]
    conv_rhs => arg 2; ext j; rw [←hScale,Measure.smul_apply,smul_eq_mul]
    rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]
  have hw : μ.withDensity w=Measure.pi (fun _ : Fin L=>ν) := by
    unfold μ w ν
    apply pi_fin_withDensity
    · intro i
      exact weightENN_measurable D
    · intro i
      rw [unit_paid_pair_weight_marginal D hD]
      exact ENNReal.ofReal_ne_top
  constructor
  · rw [←withDensity_apply _ (effective_ordered_prefix_measurable d t),hw,hPi,
      Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left' (effective_named_prefix_factorial_bound hd μ₁ t) _
  · rw [←withDensity_apply _ (effective_ordered_reflected_prefix_measurable d t),hw,hPi,
      Measure.smul_apply,smul_eq_mul]
    exact mul_le_mul_left' (effective_reflected_named_prefix_factorial_bound hd μ₁ t) _

#print axioms effective_proxy_weighted_prefix_both_directions
end
end JSP960.TrueFourCycle
