module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryNormalizedCentre
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_proxy_boundary_center_nonneg
    (R : ℝ→Matrix I I ℝ) (m : I→Measure ℝ) [∀ i,IsProbabilityMeasure (m i)]
    (φ : ℝ→ℝ) (s x : ℝ)
    (hM : ∀ j,0<offLifetimeTail (m j) s)
    (hR : ∀ i j,0≤R x i j) :
    ∀ i j,0≤effectiveProxyBoundaryNormalizedCentre R m φ s x i j := by
  intro i j
  unfold effectiveProxyBoundaryNormalizedCentre
  rw [Matrix.mul_diagonal]
  exact mul_nonneg (hR i j) (mul_nonneg (Real.exp_nonneg _)
    (div_nonneg (effective_spoke_cov_nonnegative_le_either (m j) (φ x) s).1 (hM j).le))

theorem effective_proxy_boundary_center_continuous
    (R : ℝ→Matrix I I ℝ) (m : I→Measure ℝ) (φ : ℝ→ℝ) (s : ℝ)
    (hR : Continuous R) (hφ : Continuous φ)
    (hM : ∀ j,Continuous (offLifetimeTail (m j))) :
    Continuous (effectiveProxyBoundaryNormalizedCentre R m φ s) := by
  unfold effectiveProxyBoundaryNormalizedCentre
  refine hR.mul ?_
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  by_cases hij : i=j
  · subst j
    simp only [Matrix.diagonal_apply_eq]
    have hCov : Continuous (fun x=> effectivePathSpokeCov (m i) (φ x) s) := by
      unfold effectivePathSpokeCov
      exact ((hM i).comp (hφ.max continuous_const)).mul
        (continuous_const.sub ((hM i).comp (hφ.min continuous_const)))
    exact Real.continuous_exp.mul (hCov.div_const _)
  · simpa only [Matrix.diagonal_apply_ne _ hij] using (continuous_const : Continuous (fun _ : ℝ=>(0:ℝ)))

#print axioms effective_proxy_boundary_center_nonneg
#print axioms effective_proxy_boundary_center_continuous
end
end JSP960.TrueFourCycle
