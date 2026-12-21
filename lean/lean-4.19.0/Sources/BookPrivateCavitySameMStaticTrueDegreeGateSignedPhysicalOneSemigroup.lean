module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedOneOperator
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

theorem degree_gate_physicalC_one_semigroup (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h s : ℝ) :
    let A := degreeGatePhysicalC g T hw h
    ‖exp ℝ ((-s) • degreeGateConjugate degreeGateToOne A)‖≤‖exp ℝ ((-s) • A)‖ := by
  intro A
  let B := degreeGateConjugate degreeGateToEuclidean A
  have hSym := degree_gate_euclidean_operator_symm A (degree_gate_physicalC_symmetric_entries g T hw h)
  have hSelf : IsSelfAdjoint B := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun u v=> (hSym u v).symm)
  have hE := degree_gate_signed_selfadjoint_exp B s hSelf
  have hEE := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hE
  let L := degreeGateToEuclidean (E:=CutEdge g)
  let F := exp ℝ ((-s) • A)
  have hEntry (i j : CutEdge g) : degreeGateOperatorEntry F i j = degreeGateOperatorEntry F j i := by
    have hEin (i : CutEdge g) : L (Pi.single i 1) = EuclideanSpace.single i 1 := rfl
    have hI := hEE (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    simp only [←hEin] at hI
    change ⟪(exp ℝ ((-s) • B)) (L (Pi.single i 1)),L (Pi.single j 1)⟫=
      ⟪L (Pi.single i 1),(exp ℝ ((-s) • B)) (L (Pi.single j 1))⟫ at hI
    have hF (j : CutEdge g) : (exp ℝ ((-s) • B)) (L (Pi.single j 1))=L (F (Pi.single j 1)) :=
      degree_gate_conjugate_exp L A (-s) (Pi.single j 1)
    simp only [hEin,EuclideanSpace.inner_single_right,EuclideanSpace.inner_single_left] at hI
    have hFi (i j : CutEdge g) : (exp ℝ ((-s) • B)) (EuclideanSpace.single j 1) i=degreeGateOperatorEntry F i j := by
      rw [←hEin,hF]
      rfl
    simpa only [hFi,starRingEnd_apply,star_trivial,one_mul] using hI.symm
  have hNorm := degree_gate_one_from_symmetric_max_rows F hEntry
  let L₁ := degreeGateToOne (E:=CutEdge g)
  change ‖degreeGateConjugate L₁ F‖≤‖F‖ at hNorm
  rw [show degreeGateConjugate L₁ F=exp ℝ ((-s) • degreeGateConjugate L₁ A) by
    unfold F
    rw [map_exp ℝ _ (degree_gate_conjugate_continuous L₁),degree_gate_conjugate_smul]
    ] at hNorm
  exact hNorm

end
end JSP960.BookPrivateCavity
