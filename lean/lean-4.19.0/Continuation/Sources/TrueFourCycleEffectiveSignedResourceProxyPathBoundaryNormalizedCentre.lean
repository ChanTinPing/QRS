module

public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryLeftEndpoint
public import TrueFourCycleEffectiveSignedResourceProxyPathBoundaryOccupiedLong
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

def effectiveProxyBoundaryNormalizedCentre (R : ℝ→Matrix I I ℝ)
    (m : I→Measure ℝ) (φ : ℝ→ℝ) (s : ℝ) (x : ℝ) : Matrix I I ℝ :=
  R x*diagonal (fun j=>Real.exp x*(effectivePathSpokeCov (m j) (φ x) s/offLifetimeTail (m j) s))

theorem effective_proxy_boundary_center_column
    (R : ℝ→Matrix I I ℝ) (m : I→Measure ℝ) [∀ i,IsProbabilityMeasure (m i)]
    (φ : ℝ→ℝ) (s x C : ℝ)
    (hM : ∀ j,0<offLifetimeTail (m j) s)
    (hR : ∀ j,columnAbs (R x) j≤C) :
    ∀ j,columnAbs (effectiveProxyBoundaryNormalizedCentre R m φ s x) j≤C*Real.exp x := by
  intro j
  let c := effectivePathSpokeCov (m j) (φ x) s/offLifetimeTail (m j) s
  have H := effective_spoke_cov_nonnegative_le_either (m j) (φ x) s
  have h0 : 0≤c := div_nonneg H.1 (hM j).le
  have h1 : c≤1 := (div_le_one (hM j)).mpr H.2.2
  unfold columnAbs effectiveProxyBoundaryNormalizedCentre
  simp only [Matrix.mul_diagonal,abs_mul]
  rw [←Finset.sum_mul]
  change columnAbs (R x) j*(|Real.exp x| * |c|)≤_
  rw [abs_of_nonneg (Real.exp_nonneg x), abs_of_nonneg h0]
  have hC : 0≤C := (sum_nonneg fun _ _=>abs_nonneg _).trans (hR j)
  exact mul_le_mul (hR j) (mul_le_of_le_one_right (Real.exp_nonneg _) h1)
    (mul_nonneg (Real.exp_nonneg _) h0) hC

/-- Restoring the unmoved endpoint takes place after summing the
occupied moving arm. The exact factor is its physical tail at s. -/
theorem effective_proxy_boundary_center_restore
    (R : ℝ→Matrix I I ℝ) (m : I→Measure ℝ) (φ : ℝ→ℝ) (s x : ℝ)
    (hM : ∀ j,0<offLifetimeTail (m j) s) (A : Matrix I I ℝ) (a b : I) :
    (A*Matrix.of (fun i j=>Real.exp x*R x i j*effectivePathSpokeCov (m j) (φ x) s)) a b =
      (A*effectiveProxyBoundaryNormalizedCentre R m φ s x) a b*offLifetimeTail (m b) s := by
  unfold effectiveProxyBoundaryNormalizedCentre
  rw [Matrix.mul_apply,Matrix.mul_apply,Finset.sum_mul]
  simp only [Matrix.mul_diagonal, Matrix.of_apply]
  apply sum_congr rfl
  intro i _
  rw [mul_assoc (A a i) _ (offLifetimeTail (m b) s), mul_assoc (R x i b),
    mul_assoc (Real.exp x) _ (offLifetimeTail (m b) s), div_mul_cancel₀ _ (hM b).ne']
  ring

#print axioms effective_proxy_boundary_center_column
#print axioms effective_proxy_boundary_center_restore
end
end JSP960.TrueFourCycle
