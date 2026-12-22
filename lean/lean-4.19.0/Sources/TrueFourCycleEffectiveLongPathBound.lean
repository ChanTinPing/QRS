module

public import TrueFourCycleEffectiveProbeOrderTail
public import TrueFourCycleEffectiveFinitePathCovariance
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set Finset
open scoped ENNReal BigOperators
noncomputable section

theorem effective_prob_event_real_bounds {X : Type*} [MeasurableSpace X]
    (P : Measure X) [IsProbabilityMeasure P] (S : Set X) :
    0≤(P S).toReal ∧ (P S).toReal≤1 := by
  refine ⟨ENNReal.toReal_nonneg,?_⟩
  have h := measure_mono (subset_univ S) (μ:=P)
  rw [measure_univ] at h
  simpa using ENNReal.toReal_mono (by norm_num : (1:ℝ≥0∞)≠∞) h

/-- A surviving probe covariance at length L uses at least d ordered
named marks on one side whenever 2d <= L. The factorial charge
applies to that actual prefix; each term keeps at most one such cost. -/
theorem effective_probe_covariance_long_factorial {L d k l : ℕ} (h : 2*d≤L)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (t s : ℝ) :
    let P := (PriorityClockLaw.clockMeasure μ).prod (Measure.pi ν)
    |(P (EffectiveJointProbeEvent k l t s)).toReal -
      (P (EffectiveLeftProbeEvent k t)).toReal*(P (EffectiveRightProbeEvent l s)).toReal|
      ≤ ((d.factorial:ℝ≥0∞)⁻¹).toReal := by
  dsimp only
  let P := (PriorityClockLaw.clockMeasure (I:=Fin L) μ).prod (Measure.pi ν)
  let Lf := (P (EffectiveLeftProbeEvent k t)).toReal
  let Rf := (P (EffectiveRightProbeEvent l s)).toReal
  let Jf := (P (EffectiveJointProbeEvent k l t s)).toReal
  let ε := ((d.factorial:ℝ≥0∞)⁻¹).toReal
  change |Jf-Lf*Rf|≤ε
  have hP : IsProbabilityMeasure P := by unfold P PriorityClockLaw.clockMeasure; infer_instance
  let : IsProbabilityMeasure P := hP
  have hL := effective_prob_event_real_bounds P (EffectiveLeftProbeEvent k t)
  have hR := effective_prob_event_real_bounds P (EffectiveRightProbeEvent l s)
  have hJ := effective_prob_event_real_bounds P (EffectiveJointProbeEvent k l t s)
  have hJL : Jf≤Lf := by
    unfold Jf Lf
    rw [effective_joint_probe_event_inter]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_left)
  have hJR : Jf≤Rf := by
    unfold Jf Rf
    rw [effective_joint_probe_event_inter]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono inter_subset_right)
  by_cases hD : k+l<L
  · have H := effective_effective_probe_disjoint_probabilities_factor hD t s (fun _=>μ) ν
    change Jf=Lf*Rf at H
    rw [H,sub_self,abs_zero]
    exact ENNReal.toReal_nonneg
  · have hd : d≤L := by omega
    have htop : (d.factorial:ℝ≥0∞)⁻¹≠∞ := by
      simp [Nat.factorial_ne_zero]
    have hOne : d≤k ∨ d≤l := by omega
    change (0≤Lf ∧ Lf≤1) at hL
    change (0≤Rf ∧ Rf≤1) at hR
    change (0≤Jf ∧ Jf≤1) at hJ
    have hProd0 : 0≤Lf*Rf := mul_nonneg hL.1 hR.1
    have hProdL : Lf*Rf≤Lf := by simpa using mul_le_mul_of_nonneg_left hR.2 hL.1
    have hProdR : Lf*Rf≤Rf := by simpa using mul_le_mul_of_nonneg_right hL.2 hR.1
    apply abs_le.mpr
    rcases hOne with hl|hr
    · have hb : Lf≤ε := ENNReal.toReal_mono htop (effective_left_probe_factorial_bound hd hl μ ν t)
      constructor <;> linarith
    · have hb : Rf≤ε := ENNReal.toReal_mono htop (effective_right_probe_factorial_bound hd hr μ ν s)
      constructor <;> linarith

/-- A clean effective path retains only factorially small total
covariance at long length, even with arbitrary independent outside
lifetimes and arbitrary unequal horizons. -/
theorem effective_long_path_covariance_factorial {L d : ℕ} (h : 2*d≤L)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i,IsProbabilityMeasure (ν i)] (t s : ℝ) :
    let P := (PriorityClockLaw.clockMeasure μ).prod (Measure.pi ν)
    |(∫ x,effectivePathLeftRead t x*effectivePathRightRead s x ∂P) -
      (∫ x,effectivePathLeftRead t x ∂P)*(∫ x,effectivePathRightRead s x ∂P)|
      ≤ ((L+1:ℕ):ℝ)^2 * ((d.factorial:ℝ≥0∞)⁻¹).toReal := by
  dsimp only
  unfold PriorityClockLaw.clockMeasure
  rw [show _ = _ from effective_finite_path_covariance_expansion t s (fun _=>μ) ν]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _k : Fin (L+1),∑ _l : Fin (L+1),((d.factorial:ℝ≥0∞)⁻¹).toReal := by
      apply sum_le_sum
      intro k _
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro l _
      simp only [abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul]
      exact effective_probe_covariance_long_factorial (k:=k.val) (l:=l.val) h μ ν t s
    _ = _ := by simp [nsmul_eq_mul,pow_two,mul_assoc]

#print axioms effective_long_path_covariance_factorial
end
end JSP960.TrueFourCycle
