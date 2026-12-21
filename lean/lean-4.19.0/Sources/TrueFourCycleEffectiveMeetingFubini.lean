module

public import TrueFourCycleEffectiveDuhamelMatrixIntegral
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Matrix
open scoped BigOperators
noncomputable section

/-- The two ordered arm integrals factor for a fixed central matrix.
This transports signed sums, not a product of absolute envelopes. -/
theorem effective_meeting_two_arms_fubini {I X Y : Type*}
    [Fintype I] [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (A : X→Matrix I I ℝ) (B : Y→Matrix I I ℝ) (C : Matrix I I ℝ)
    (hA : ∀ i j, Integrable (fun x=>A x i j) μ)
    (hB : ∀ i j, Integrable (fun y=>B y i j) ν)
    (i j : I) :
    (∫ z, (A z.1*C*(B z.2)ᵀ) i j ∂μ.prod ν) =
      (effectiveEntryIntegral μ A*C*(effectiveEntryIntegral ν B)ᵀ) i j := by
  classical
  simp only [Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul]
  have hI (u v : I) : Integrable (fun z : X×Y=>(A z.1 i v*C v u)*B z.2 j u) (μ.prod ν) := by
    simpa only [smul_eq_mul] using ((hA i v).mul_const (C v u)).smul_prod (hB j u)
  rw [integral_finset_sum _ (fun u _=>integrable_finset_sum _ (fun v _=>hI u v))]
  simp_rw [integral_finset_sum _ (fun v _=>hI _ v)]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  calc
    _ = (∫ x,A x i v*C v u ∂μ)*(∫ y,B y j u ∂ν) :=
      integral_prod_mul (fun x=>A x i v*C v u) (fun y=>B y j u)
    _ = _ := by rw [MeasureTheory.integral_mul_const]; rfl

#print axioms effective_meeting_two_arms_fubini
end
end JSP960.TrueFourCycle
