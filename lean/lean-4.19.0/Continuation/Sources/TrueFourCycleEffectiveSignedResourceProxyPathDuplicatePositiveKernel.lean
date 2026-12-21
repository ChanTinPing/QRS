module

public import TrueFourCycleEffectiveSignedResourceProxyPathDuplicateNativeEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set MeasureTheory
open scoped BigOperators Interval Classical
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_proxy_nonnegative_arm_convolution {k : ℕ}
    (w : Fin k→ℝ→ℝ) {a b : ℝ} (hab : a≤b)
    (hw : ∀ i z,z∈Icc a b→0≤w i z) :
    0≤effectiveArmOrderedConvolution w a b := by
  induction k generalizing b with
  | zero => simp [effectiveArmOrderedConvolution]
  | succ k ih =>
    rw [effectiveArmOrderedConvolution]
    apply intervalIntegral.integral_nonneg hab
    intro z hz
    exact mul_nonneg (hw 0 z hz) (ih (fun i=>w i.succ) hz.1
      (fun i y hy=>hw i.succ y ⟨hy.1,hy.2.trans hz.2⟩))

theorem effective_proxy_unsigned_dyson_entry_nonneg
    (W : ℝ→Matrix I I ℝ) (hW : Continuous W)
    (hw : ∀ t i j,0≤W t i j)
    (k : ℕ) {a b : ℝ} (hab : a≤b) (i j : I) :
    0≤effectiveOperatorMatrix (orderedLinkDyson false a
      (fun z=> -(effectiveMatrixCLM (I:=I) (W z))) (fun _=>1) k b) i j := by
  let F := fun z=>effectiveMatrixCLM (I:=I) (W z)
  have hF : Continuous F := effective_matrix_clm_continuous.comp hW
  change 0≤effectiveOperatorMatrix (orderedLinkDyson false a (fun z=>-F z) (fun _=>1) k b) i j
  rw [effective_proxy_walk_is_positive_dyson W hW F hF (fun _=>effective_operator_matrix_clm _)]
  unfold effectiveUnrestrictedArm
  apply Finset.sum_nonneg
  intro x _
  split
  · exact effective_proxy_nonnegative_arm_convolution _ hab (fun _ _ _=>hw _ _ _)
  · exact le_rfl

theorem effective_proxy_duplicate_kernel_entry_nonneg
    (W : ℝ→Matrix I I ℝ) (hw : ∀ t i j,0≤W t i j)
    (k : ℕ) (a b : Fin k→ℝ) (i j : I) :
    0≤effectiveDuplicatePathProduct W W k a b i j := by
  rw [effective_duplicate_product_walk_expansion]
  apply Finset.sum_nonneg
  intro z _
  split
  · exact Finset.prod_nonneg (fun _ _=>mul_nonneg (hw _ _ _) (hw _ _ _))
  · exact le_rfl

#print axioms effective_proxy_unsigned_dyson_entry_nonneg
#print axioms effective_proxy_duplicate_kernel_entry_nonneg
end
end JSP960.TrueFourCycle
