module

public import TrueFourCycleEffectiveSignedResourceProxyPathSpokeIntegralRebase
public import TrueFourCycleEffectiveProbeMarginals
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open scoped Classical BigOperators
noncomputable section

/-- Restoring a heterogeneous passive closing tail adds one relative
slot to an integrated signed sector. This never inserts an extra
tail in the neutral branch, where both phase factors are one. -/
theorem effective_proxy_weighted_sector_rebase
    {x y A B J δ K : ℝ} (hx : 0≤x) (hy : 0≤y) (hδ : 0≤δ)
    (hTail : |x-y|≤δ*y) (hCore : |A-B|≤K*J) (hRef : |B|≤J) :
    |x*A-y*B|≤((1+δ)*K+δ)*(y*J) := by
  have hxU : x≤(1+δ)*y := by linarith only [(abs_le.mp hTail).2]
  calc
    _ = |x*(A-B)+(x-y)*B| := by congr 1;ring
    _ ≤ x*|A-B|+|x-y| *|B| := by
      simpa only [abs_mul,abs_of_nonneg hx] using abs_add_le (x*(A-B)) ((x-y)*B)
    _ ≤ ((1+δ)*y)*(K*J)+(δ*y)*J := add_le_add
      (mul_le_mul hxU hCore (abs_nonneg _) (by positivity))
      (mul_le_mul hTail hRef (abs_nonneg _) (mul_nonneg hδ hy))
    _ = _ := by ring

theorem effective_proxy_spoke_core_abs_le_joint {L k l : ℕ} (h : k+l=L)
    (μ : Fin L→Measure ℝ) [∀ j,IsProbabilityMeasure (μ j)]
    (ν : EffectivePathLifeKey L→Measure ℝ) [∀ j,IsProbabilityMeasure (ν j)]
    (t s : ℝ) :
    |∫ x,effectiveVertexMeetingMarkKernel h ν t s x ∂Measure.pi μ|≤
      (((Measure.pi μ).prod (Measure.pi ν)) (EffectiveJointProbeEvent k l t s)).toReal := by
  have hN : ∀ x,0≤effectiveVertexMeetingMarkKernel h ν t s x := by
    intro x
    rw [effective_vertex_meeting_kernel_explicit h ν x t s]
    split
    · let i : EffectivePathLifeKey L := .inl ⟨k,by omega⟩
      exact mul_nonneg (mul_nonneg (effective_lifetime_tail_bounds (ν i) _).1
        (sub_nonneg.mpr (effective_lifetime_tail_bounds (ν i) _).2))
        (prod_nonneg fun j _=>(effective_deadline_tail_bounds (ν j) _).1)
    · exact le_rfl
  rw [abs_of_nonneg (integral_nonneg hN),←effective_probe_one_spoke_covariance h t s μ ν]
  exact sub_le_self _ (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

#print axioms effective_proxy_weighted_sector_rebase
#print axioms effective_proxy_spoke_core_abs_le_joint
end
end JSP960.TrueFourCycle
