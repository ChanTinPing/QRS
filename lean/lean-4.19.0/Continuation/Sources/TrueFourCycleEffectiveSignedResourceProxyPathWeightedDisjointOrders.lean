module

public import TrueFourCycleEffectiveSignedResourceProxyPathDisjointOrdersMass
public import TrueFourCycleEffectiveSignedResourceProxyPathWeightedPrefix
@[expose] public section

namespace JSP960.TrueFourCycle
open Set MeasureTheory Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookSingleSurvival.PreparedCalibration
open scoped Classical ENNReal BigOperators
noncomputable section

/-- Preserve both disjoint orders under the true weighted product
clock measure. The full D^-L comes from the total one-clock mass;
normalizing the auxiliary density does not normalize the true
native source. -/
theorem effective_proxy_weighted_disjoint_orders {L k : ℕ} (hk : k≤L)
    (D t s : ℝ) (hD : 0<D) :
    let μ := Measure.pi (fun _ : Fin L=>clockMeasure)
    let w (m : Fin L→ℝ) := ∏ j,weightENN D (m j)
    let A := {m : Fin L→ℝ | EffectiveOrderedMarkPrefix m k t ∧
      EffectiveOrderedMarkPrefix (fun i=>m i.rev) (L-k) s}
    (∫⁻ m in A,w m ∂μ)≤
      ENNReal.ofReal (paidWindowMass D 1)^L*
        ((k.factorial:ℝ≥0∞)⁻¹*((L-k).factorial:ℝ≥0∞)⁻¹) := by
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
  let ν₀ : Measure ℝ := a⁻¹ • ν
  letI : IsProbabilityMeasure ν₀ := ⟨by
    rw [show ν₀ univ=a⁻¹*ν univ from Measure.smul_apply _ _ _,hMass]
    exact ENNReal.inv_mul_cancel ha.ne' haTop⟩
  letI : NoAtoms clockMeasure := by unfold clockMeasure;infer_instance
  letI : NoAtoms ν := ⟨fun x=>withDensity_absolutelyContinuous clockMeasure _
    (measure_singleton x)⟩
  letI : NoAtoms ν₀ := ⟨fun x=>by
    rw [show ν₀ ({x}:Set ℝ)=a⁻¹*ν {x} from Measure.smul_apply _ _ _,measure_singleton,mul_zero]⟩
  have hScale : a • ν₀=ν := by
    unfold ν₀
    rw [smul_smul,ENNReal.mul_inv_cancel ha.ne' haTop,one_smul]
  have hPi : (Measure.pi (fun _ : Fin L=>ν))=a^L • PriorityClockLaw.clockMeasure ν₀ := by
    apply Measure.pi_eq
    intro S _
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
  have hA : MeasurableSet A := (effective_ordered_prefix_measurable k t).inter
    (effective_ordered_reflected_prefix_measurable (L-k) s)
  rw [←withDensity_apply _ hA,hw,hPi,Measure.smul_apply,smul_eq_mul]
  exact mul_le_mul_left' (effective_proxy_disjoint_orders_probability hk ν₀ t s) _

#print axioms effective_proxy_weighted_disjoint_orders
end
end JSP960.TrueFourCycle
