module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryLongSubset
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set Filter MeasureTheory
open scoped BigOperators Topology Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

set_option maxHeartbeats 6000000 in
theorem effective_proxy_boundary_long_subset_integral
    (W : ℝ→Matrix I I ℝ) (hW : Continuous W) (hW0 : ∀ t i j,0≤W t i j)
    {U c : ℝ} (C : ℝ→Matrix I I ℝ) (hC : Continuous C) (hC0 : ∀ t∈Icc 0 U,∀ i j,0≤C t i j)
    (M : Matrix I I ℝ) (hM : ∀ i j,0≤M i j)
    (s : Finset ℕ) (K : ℕ) (hLong : ∀ k∈s,K+1≤k) (hc : 0≤c) :
    let F := fun z=> -(effectiveMatrixCLM (I:=I) (W z))
    let μ := volume.restrict (Icc (0:ℝ) U)
    let Q := fun p z=>effectiveOperatorMatrix (orderedLinkDyson false z F (fun _=>1) p U)*C z
    let L := fun z=>(effectiveArmTotal F false z U-effectiveArmHead F false (K+1) z U)*C z
    (∀ t,‖F t‖≤c) →
    effectiveOccupiedAbs M (∑ p∈s,effectiveEntryIntegral μ (Q p)) ≤
      effectiveOccupiedAbs M (effectiveEntryIntegral μ L) := by
  intro F μ Q L hFcap
  have hF : Continuous F := (effective_matrix_clm_continuous.comp hW).neg
  let σ := fun z : ℝ=>(z,U)
  have hσ : Continuous σ := continuous_id.prodMk continuous_const
  have hQI (p : ℕ) (u v : I) : Integrable (fun z=>Q p z u v) μ := by
    have hA := effective_operator_matrix_continuous.comp
      ((effective_ordered_dyson_joint_continuous false F (fun _ => 1) hF continuous_const p).comp hσ)
    exact ((continuous_apply v).comp ((continuous_apply u).comp (hA.mul hC))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hLI (u v : I) : Integrable (fun z=>L z u v) μ := by
    have hA := (effective_arm_total_joint_continuous F hF false hc hFcap).comp hσ
    have hB := (effective_arm_head_joint_continuous F hF false (K+1)).comp hσ
    exact ((continuous_apply v).comp ((continuous_apply u).comp ((hA.sub hB).mul hC))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hA : ∀ᵐ z ∂μ,z∈Icc 0 U := ae_restrict_mem measurableSet_Icc
  have hInt (u v : I) :
      0≤(∑ p∈s,effectiveEntryIntegral μ (Q p)) u v ∧
      (∑ p∈s,effectiveEntryIntegral μ (Q p)) u v≤effectiveEntryIntegral μ L u v := by
    have hP : ∀ᵐ z ∂μ,0≤(∑ p∈s,Q p z u v) ∧
      (∑ p∈s,Q p z u v)≤L z u v := by
      filter_upwards [hA] with z hz
      exact effective_proxy_boundary_long_subset_pointwise W hW hW0
        (C z) (hC0 z hz) s K u v hLong hz.2 hc hFcap
    simp only [Matrix.sum_apply,effectiveEntryIntegral,←integral_finset_sum s (fun p _=>hQI p u v)]
    exact ⟨integral_nonneg_of_ae (hP.mono fun _ h=>h.1),
      integral_mono_ae (integrable_finset_sum _ (fun p _=>hQI p u v)) (hLI u v)
        (hP.mono fun _ h=>h.2)⟩
  unfold effectiveOccupiedAbs
  apply sum_le_sum
  intro u _
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (hM u v)
  rw [abs_of_nonneg (hInt u v).1,abs_of_nonneg ((hInt u v).1.trans (hInt u v).2)]
  exact (hInt u v).2

#print axioms effective_proxy_boundary_long_subset_integral
end
end JSP960.TrueFourCycle
