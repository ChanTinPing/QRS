module

public import TrueFourCycleEffectiveSignedResourceProxyPathSectorIndices
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Finset
open scoped BigOperators Classical
noncomputable section

/-- Exact packed active covariance. Keep the common alternating signs
outside each cut sum, before absolute values or the physical roster
aggregate. Independent overlap is a separate signed subtraction.
The off-root passive factor is not included in this identity. -/
theorem effective_proxy_path_covariance_packed {L : ℕ} (t s : ℝ)
    (μ : Fin L→Measure ℝ) [∀ i,IsProbabilityMeasure (μ i)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ e,IsProbabilityMeasure (ν e)] :
    let P := (Measure.pi μ).prod (Measure.pi ν)
    let S (k : Fin (L+1)) := ∫ x,
      effectiveVertexMeetingMarkKernel (show k.val+(L-k.val)=L by omega) ν t s x ∂Measure.pi μ
    let J (j : Fin L) := (P (EffectiveJointProbeEvent (j.val+1) (j.rev.val+1) t s)).toReal
    let R (k l : Fin (L+1)) := (P (EffectiveLeftProbeEvent k.val t)).toReal*
      (P (EffectiveRightProbeEvent l.val s)).toReal
    (∫ x,effectivePathLeftRead t x*effectivePathRightRead s x ∂P) -
      (∫ x,effectivePathLeftRead t x ∂P)*(∫ x,effectivePathRightRead s x ∂P) =
      (-1:ℝ)^L*(∑ k,S k)+(-1:ℝ)^(L+1)*(∑ j,J j) -
      (∑ k : Fin (L+1),∑ l : Fin (L+1),
        if L+1≤k.val+l.val then (-1:ℝ)^(k.val+l.val)*R k l else 0) := by
  intro P S J R
  rw [effective_path_covariance_sector_sum t s μ ν,
    effective_proxy_spoke_cut_sum,effective_proxy_shared_mark_cut_sum]
  rw [mul_sum,mul_sum]
  congr 1
  congr 1
  · apply sum_congr rfl
    intro k _
    congr 1
    exact effective_probe_one_spoke_covariance
      (show k.val+(L-k.val)=L by omega) t s μ ν

#print axioms effective_proxy_path_covariance_packed
end
end JSP960.TrueFourCycle
