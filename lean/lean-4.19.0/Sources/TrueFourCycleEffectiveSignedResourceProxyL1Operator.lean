module

public import TrueFourCycleEffectiveSignedResourceFlow
public import TrueFourCycleEffectiveSignedResourceProxyEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Finset Set NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- Fixed true physical operator and the actual variable-weight
perturbation in the column norm requested by (20). -/
theorem effective_proxy_column_operator_inputs (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) {D R S δ P : ℝ}
    (hD : 0<D) (hR : 0≤R) (hδ : 0≤δ)
    (hCard : ∀ e : CutEdge g,((edgeHitChoices T e.val).card:ℝ)/D≤R)
    (hFix : ∀ u∈Set.Icc 0 S,‖exp ℝ ((-u) • physicalTransition g T hw D)‖≤P)
    (α : ℝ→CutEdge g→CutFace T→ℝ)
    (hα : ∀ e q,Continuous (fun t=>α t e q))
    (hBand : ∀ t e q,e∈physicalFace g T hw q→|α t e q-1|≤δ) :
    let F := resourceOpEuclidean (physicalTransition g T hw D)
    let W := fun u=>effectiveMatrixCLM (I:=CutEdge g) (effectiveResourceWeightedMatrix g T hw D α u)
    Continuous W ∧
      (∀ u∈Set.Icc 0 S,∀ j,columnAbs (effectiveOperatorMatrix (exp ℝ ((-u) • F))) j≤P) ∧
      ∀ u j,columnAbs (effectiveOperatorMatrix (W u-F)) j≤2*R*δ := by
  intro F W
  let M := effectiveOperatorMatrix F
  let A := effectiveResourceWeightedMatrix g T hw D α
  have hC : Continuous W := by
    change Continuous (fun t=>effectiveMatrixCLM (I:=CutEdge g) (A t))
    refine (effective_matrix_clm_continuous (I:=CutEdge g)).comp ?_
    apply continuous_pi
    intro e
    apply continuous_pi
    intro f
    unfold A effectiveResourceWeightedMatrix
    apply continuous_const.mul
    apply continuous_finset_sum
    intro q _
    split_ifs
    · exact hα e q
    · exact continuous_const
  have hA (t : ℝ) (i j : CutEdge g) : |A t i j-M i j|≤δ*|M i j| := by
    obtain ⟨hp,h⟩ := effective_resource_weighted_entry_close g T hw hD α t (hBand t) i j
    change |A t i j-M i j|≤δ*M i j at h
    rw [abs_of_nonneg hp]
    exact h
  have hM := effective_resource_base_norm g T hw hD hR hCard
  have hE (t : ℝ) (j : CutEdge g) : columnAbs (A t-M) j≤2*R*δ := by
    unfold columnAbs
    refine (Finset.sum_le_sum (s:=univ) (fun i _=>hA t i j)).trans ?_
    rw [←Finset.mul_sum,mul_comm δ]
    exact mul_le_mul_of_nonneg_right (hM.2 j) hδ
  refine ⟨hC,fun u hu j=>((effective_resource_fixed_semigroup g T hw D u).2 j).trans (hFix u hu),?_⟩
  intro u j
  have h (i : CutEdge g) : effectiveOperatorMatrix (W u-F) i j=(A u-M) i j := by
    change effectiveOpEntryCLM i j (W u-F) = _
    rw [map_sub]
    exact congrArg (fun x=>x-M i j) (congrFun (congrFun (effective_operator_matrix_clm (A u)) i) j)
  unfold columnAbs
  simp_rw [h]
  exact hE u j

#print axioms effective_proxy_column_operator_inputs
end
end JSP960.TrueFourCycle
