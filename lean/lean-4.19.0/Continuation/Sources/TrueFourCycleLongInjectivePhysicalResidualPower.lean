module

public import TrueFourCycleEffectivePhysicalWeightedLink
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped BigOperators
noncomputable section

theorem longInjective_matrix_entry_norm {I : Type*} [Fintype I] [DecidableEq I]
    (A : Matrix I I ℝ) (i j : I) : |A i j|≤‖effectiveMatrixCLM A‖ := by
  rw [←effective_euclidean_matrix_entry A i j,←Real.norm_eq_abs]
  exact (PiLp.norm_apply_le _ _).trans
    (by simpa only [EuclideanSpace.norm_single,norm_one,mul_one] using
      (effectiveMatrixCLM A).le_opNorm (EuclideanSpace.single j (1:ℝ)))

theorem longInjective_physical_residual_power
    (G : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible G q)
    (hPool : ∀ q,Eligible G q→q∈T) (hS : ∀ e∈G.toFinset,e.1<e.2)
    (D : ℝ) (u : GraphVertex G) (η : ℝ) (hη : 0≤η)
    (hNorm : ‖localLinkDiscrepancy (physicalTransition G T hT D)
      (graphLeft G) (graphRight G) u‖≤η)
    (m : ℕ) (x z : effectivePhysicalSpoke G u) :
      |((effectivePhysicalLink G u D -
      (flatLinkMatrix : Matrix (effectivePhysicalSpoke G u) (effectivePhysicalSpoke G u) ℝ))^m) x z|≤η^m := by
  let R : Matrix (effectivePhysicalSpoke G u) (effectivePhysicalSpoke G u) ℝ :=
    effectivePhysicalLink G u D-flatLinkMatrix
  have hR : ‖effectiveMatrixCLM R‖≤η :=
    effective_euclidean_matrix_norm_of_vec R hη (fun v=>
      (effective_physical_star_discrepancy G T hT hPool hS D u v).trans
        (mul_le_mul_of_nonneg_right hNorm (by unfold vectorTwoNorm; positivity)))
  calc
    _ ≤ ‖effectiveMatrixCLM (R^m)‖ := longInjective_matrix_entry_norm _ _ _
    _ = ‖(effectiveMatrixCLM R)^m‖ := by rw [map_pow]
    _ ≤ ‖effectiveMatrixCLM R‖^m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rw [pow_zero,pow_zero]
        exact ContinuousLinearMap.norm_id_le
      · exact norm_pow_le' _ hm
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) hR _

end
end JSP960.TrueFourCycle
