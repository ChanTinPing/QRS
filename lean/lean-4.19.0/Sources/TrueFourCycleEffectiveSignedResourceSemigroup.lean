module

public import TrueFourCycleEffectiveSignedResourceCoefficient
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalOneSemigroup
public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualCal
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Matrix Filter Set NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical Topology BigOperators RealInnerProductSpace
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem effective_resource_matrix_conjugate_entry
    (B : (I→ℝ)→L[ℝ] (I→ℝ)) (i j : I) :
    effectiveOperatorMatrix (resourceOpEuclidean B) i j=degreeGateOperatorEntry B i j := by
  have he : resourceEuclidean.symm (EuclideanSpace.single j (1:ℝ))=Pi.single j 1 := by
    ext k
    simp only [resourceEuclidean_symm_coord, PiLp.single_apply, Pi.single_apply]
  change B (resourceEuclidean.symm (EuclideanSpace.single j 1)) i=B (Pi.single j 1) i
  rw [he]

theorem effective_resource_symmetric_two_marginals
    (B : (I→ℝ)→L[ℝ] (I→ℝ))
    (hB : cavitySymmetric (resourceOpEuclidean B)) :
    effectiveTwoMarginals (resourceOpEuclidean B) ‖B‖ := by
  have hSym (i j : I) : effectiveOperatorMatrix (resourceOpEuclidean B) i j =
      effectiveOperatorMatrix (resourceOpEuclidean B) j i := by
    have H := hB (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [EuclideanSpace.inner_single_left,EuclideanSpace.inner_single_right,
      starRingEnd_apply,star_trivial,one_mul] at H
    exact H
  have hRow (i : I) : rowAbs (effectiveOperatorMatrix (resourceOpEuclidean B)) i≤‖B‖ := by
    unfold rowAbs
    simp_rw [effective_resource_matrix_conjugate_entry]
    exact degree_gate_operator_abs_row B i
  refine ⟨hRow,fun j=>?_⟩
  change ∑ i, |effectiveOperatorMatrix (resourceOpEuclidean B) i j|≤‖B‖
  simp_rw [hSym _ j]
  exact hRow j

theorem effective_resource_fixed_semigroup (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) (D t : ℝ) :
    let B := physicalTransition g T hw D
    effectiveTwoMarginals (exp ((-t) • resourceOpEuclidean B)) ‖exp ((-t) • B)‖ := by
  intro B
  let : NormedAlgebra ℚ (ResourceOp (CutEdge g)) := NormedAlgebra.restrictScalars ℚ ℝ _
  let : NormedAlgebra ℚ (EffectiveEucEnd (CutEdge g)) := NormedAlgebra.restrictScalars ℚ ℝ _
  let U := resourceOpEuclidean B
  have hSelf : IsSelfAdjoint U := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun x y=>(physicalTransition_symmetric g T hw D x y).symm)
  have hExp := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp
    (degree_gate_signed_selfadjoint_exp U t hSelf)
  rw [←map_smul, ←map_exp _ resourceOpEuclidean_continuous]
  apply effective_resource_symmetric_two_marginals
  intro x y
  have h := (hExp x y).symm
  rw [←map_smul, ←map_exp _ resourceOpEuclidean_continuous] at h
  exact h

theorem effective_resource_base_norm (g : Graph) (T : Finset Offer)
    (hw : ∀ t∈T,Eligible g t) {D R : ℝ} (hD : 0<D) (hR : 0≤R)
    (hCard : ∀ e : CutEdge g,((edgeHitChoices T e.val).card:ℝ)/D≤R) :
    effectiveTwoMarginals (resourceOpEuclidean (physicalTransition g T hw D)) (2*R) := by
  have H := effective_resource_symmetric_two_marginals (physicalTransition g T hw D)
    (physicalTransition_symmetric g T hw D)
  have hN : ‖physicalTransition g T hw D‖≤2*R := by
    rw [←degree_gate_physical_gate_transition]
    apply transition_row_norm _ hD hR
    intro e
    have H := degree_gate_physical_offers_card_exact g T hw e
    simpa only [degree_gate_incidence_face_card,H] using hCard e
  exact ⟨fun i=>(H.1 i).trans hN,fun j=>(H.2 j).trans hN⟩

#print axioms effective_resource_fixed_semigroup
#print axioms effective_resource_base_norm
end
end JSP960.TrueFourCycle
