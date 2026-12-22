module

public import TrueFourCycleEffectiveFinitePathCovariance
public import TrueFourCycleEffectiveProbeSectorLaw
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators
noncomputable section

/-- Exact split before absolute values: equal total prefix length is the
shared spoke correction; total length L+1 contributes the one shared
physical factor; all independent overlapping products stay separate. -/
theorem effective_probe_covariance_sectors {L : ℕ}
    (k l : Fin (L+1)) (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    let J := (P (EffectiveJointProbeEvent k.val l.val t s)).toReal
    let R := (P (EffectiveLeftProbeEvent k.val t)).toReal *
      (P (EffectiveRightProbeEvent l.val s)).toReal
    ((-1:ℝ)^k.val*(-1:ℝ)^l.val)*(J-R) =
      (if k.val+l.val=L then (-1:ℝ)^L*(J-R) else 0) +
      (if k.val+l.val=L+1 then (-1:ℝ)^(L+1)*J else 0) -
      (if L+1≤k.val+l.val then (-1:ℝ)^(k.val+l.val)*R else 0) := by
  dsimp only
  rw [←pow_add]
  by_cases hEq : k.val+l.val=L
  · rw [ite_eq_left hEq,ite_eq_right (by omega : k.val+l.val≠L+1),
      ite_eq_right (by omega : ¬L+1≤k.val+l.val),hEq]
    ring
  by_cases hOne : k.val+l.val=L+1
  · rw [ite_eq_right hEq,ite_eq_left hOne,ite_eq_left (by omega : L+1≤k.val+l.val),hOne]
    ring
  by_cases hLt : k.val+l.val<L
  · rw [effective_effective_probe_disjoint_probabilities_factor hLt t s μ ν]
    simp [hEq,hOne,show ¬L+1≤k.val+l.val by omega]
  · have h := effective_probe_many_shared_marks_probability_zero
      (show k.val≤L by omega) (show l.val≤L by omega)
      (show L+2≤k.val+l.val by omega) t s μ ν
    simp only [h,ite_eq_right hEq,ite_eq_right hOne,ite_eq_left (show L+1≤k.val+l.val by omega)]
    ring

theorem effective_path_covariance_sector_sum {L : ℕ} (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ i, IsProbabilityMeasure (ν i)] :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    let J (k l : Fin (L+1)) := (P (EffectiveJointProbeEvent k.val l.val t s)).toReal
    let R (k l : Fin (L+1)) := (P (EffectiveLeftProbeEvent k.val t)).toReal *
      (P (EffectiveRightProbeEvent l.val s)).toReal
    (∫ x,effectivePathLeftRead t x*effectivePathRightRead s x ∂P) -
      (∫ x,effectivePathLeftRead t x ∂P)*(∫ x,effectivePathRightRead s x ∂P) =
      (∑ k : Fin (L+1),∑ l : Fin (L+1),
        if k.val+l.val=L then (-1:ℝ)^L*(J k l-R k l) else 0) +
      (∑ k : Fin (L+1),∑ l : Fin (L+1),
        if k.val+l.val=L+1 then (-1:ℝ)^(L+1)*J k l else 0) -
      (∑ k : Fin (L+1),∑ l : Fin (L+1),
        if L+1≤k.val+l.val then (-1:ℝ)^(k.val+l.val)*R k l else 0) := by
  dsimp only
  rw [effective_finite_path_covariance_expansion t s μ ν]
  simp_rw [effective_probe_covariance_sectors _ _ t s μ ν]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib]

#print axioms effective_path_covariance_sector_sum
end
end JSP960.TrueFourCycle
