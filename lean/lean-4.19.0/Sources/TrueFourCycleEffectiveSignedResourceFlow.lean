module

public import TrueFourCycleEffectiveSignedResourceSemigroup
public import TrueFourCycleEffectiveSignedTwoArmDifference
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix Filter Set NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 3500000 in
theorem effective_resource_weighted_flow (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) {D R a b δ P : ℝ}
    (hD : 0<D) (hR : 0≤R) (hδ : 0≤δ) (hP : 0≤P) (hab : a≤b)
    (hCard : ∀ e : CutEdge g,((edgeHitChoices T e.val).card:ℝ)/D≤R)
    (hFix : ∀ t∈Set.Icc 0 (b-a),‖exp ((-t) • physicalTransition g T hw D)‖≤P)
    (α : ℝ→CutEdge g→CutFace T→ℝ)
    (hα : ∀ e q,Continuous (fun t=>α t e q))
    (hBand : ∀ t e q,e∈physicalFace g T hw q→|α t e q-1|≤δ) :
    let W := fun t=>effectiveMatrixCLM (I:=CutEdge g) (effectiveResourceWeightedMatrix g T hw D α t)
    ∀ right : Bool,∀ t∈Set.Icc a b,
      effectiveTwoMarginals (effectiveOrderedEvolution right a W t) (P*Real.exp ((P*(2*R*δ))*(t-a))) := by
  intro W
  let B := resourceOpEuclidean (physicalTransition g T hw D)
  let M := effectiveOperatorMatrix B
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
    apply continuous_finsetSum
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
  have hE (t : ℝ) : effectiveMatrixBothBound (A t-M) (2*R*δ) := by
    constructor
    · intro i
      unfold rowAbs
      refine (Finset.sum_le_sum (s:=univ) (fun j _=>hA t i j)).trans ?_
      rw [←Finset.mul_sum,mul_comm δ]
      exact mul_le_mul_of_nonneg_right (hM.1 i) hδ
    · intro j
      unfold columnAbs
      refine (Finset.sum_le_sum (s:=univ) (fun i _=>hA t i j)).trans ?_
      rw [←Finset.mul_sum,mul_comm δ]
      exact mul_le_mul_of_nonneg_right (hM.2 j) hδ
  have hWCap (t : ℝ) : ‖W t‖≤2*R*δ+2*R := by
    have H := effective_matrix_both_add (A t-M) M (hE t) hM
    have hEq : A t-M+M=A t := sub_add_cancel _ _
    rw [hEq] at H
    apply signed_operator_absolute_row_column _ (by positivity)
    · simpa only [W,A,effective_euclidean_matrix_entry,rowAbs] using H.1
    · simpa only [W,A,effective_euclidean_matrix_entry,columnAbs] using H.2
  have hWE (t : ℝ) : effectiveTwoMarginals (W t-B) (2*R*δ) := by
    have h (i j : CutEdge g) :
        effectiveOperatorMatrix (W t-B) i j=(A t-M) i j := by
      change effectiveOpEntryCLM i j (W t-B) = _
      rw [map_sub]
      exact congrArg (fun x=>x-M i j) (congrFun (congrFun (effective_operator_matrix_clm (A t)) i) j)
    exact ⟨fun i=>by unfold rowAbs; simp_rw [h]; exact (hE t).1 i,
      fun j=>by unfold columnAbs; simp_rw [h]; exact (hE t).2 j⟩
  exact effective_signed_propagator_both B W hC (by positivity) hWCap hP (by positivity) hab
    (fun t ht=>⟨fun i=>((effective_resource_fixed_semigroup g T hw D t).1 i).trans (hFix t ht),
      fun i=>((effective_resource_fixed_semigroup g T hw D t).2 i).trans (hFix t ht)⟩)
    (fun t _=>hWE t)

#print axioms effective_resource_weighted_flow
end
end JSP960.TrueFourCycle
