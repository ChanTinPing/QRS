module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalGram
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelGram
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

theorem degree_gate_physical_kernel_eval (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h s : ℝ) (τ : CutFace T) (i : CutEdge g) :
    let B := degreeGatePhysicalC g T hw h
    let A := degreeGateConjugate degreeGateToEuclidean B
    let b := EuclideanSpace.single i (1:ℝ)
    let w := fun x : CutEdge g=>degreeGateIncWeight τ.1 x.1
    ⟪b,degreeGateSignedKernelOperator A h s (degreeGatePhysicalWeight g T τ)⟫=
      degreeGateSignedFirstKernel B h s w i := by
  intro B A b w
  rw [degree_gate_signed_kernel_operator_apply]
  change ⟪b,degreeGateSignedFirstKernel A h s (degreeGateToEuclidean w)⟫=_
  have H := degree_gate_signed_kernel_conjugate degreeGateToEuclidean B h s w
  change degreeGateSignedFirstKernel A h s (degreeGateToEuclidean w)=_ at H
  rw [H]
  simp [b,EuclideanSpace.inner_single_left]
  rfl

theorem degree_gate_physical_kernel_readouts (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h s : ℝ) (i j : CutEdge g) :
    let B := degreeGatePhysicalC g T hw h
    let A := degreeGateConjugate degreeGateToEuclidean B
    let b := fun i : CutEdge g=>EuclideanSpace.single i (1:ℝ)
    let K := degreeGateSignedKernelOperator A h s
    let G := degreeGateSignedGram Finset.univ (degreeGatePhysicalWeight g T)
    let X := fun τ i=>degreeGateSignedFirstKernel B h s (fun x=>degreeGateIncWeight τ.1 x.1) i
    (∑ τ : CutFace T,X τ i*X τ j)=⟪K (b i),G (K (b j))⟫ ∧
      (∑ τ : CutFace T,X τ i*degreeGateIncWeight τ.1 j.1)=⟪b i,K (G (b j))⟫ := by
  intro B A b K G X
  have hs := degree_gate_euclidean_operator_symm B (degree_gate_physicalC_symmetric_entries g T hw h)
  have hA : IsSelfAdjoint A := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    (fun u v=>(hs u v).symm)
  have he (τ : CutFace T) (i : CutEdge g) :
      ⟪b i,K (degreeGatePhysicalWeight g T τ)⟫=X τ i :=
    degree_gate_physical_kernel_eval g T hw h s τ i
  have hg (τ : CutFace T) : ⟪b j,degreeGatePhysicalWeight g T τ⟫=degreeGateIncWeight τ.1 j.1 := by
    simp [b,EuclideanSpace.inner_single_left,degree_gate_physical_weight_comp]
  constructor
  · have H := degree_gate_signed_kernel_gram_covariance (univ:Finset (CutFace T))
      (degreeGatePhysicalWeight g T) A h s hA (b i) (b j)
    change (∑ τ : CutFace T,⟪b i,K (degreeGatePhysicalWeight g T τ)⟫*
      ⟪b j,K (degreeGatePhysicalWeight g T τ)⟫)=_ at H
    simpa only [he] using H
  · have H := degree_gate_signed_kernel_gram_restricted (univ:Finset (CutFace T))
      (degreeGatePhysicalWeight g T) A h s hA (b i) (b j)
    change (∑ τ : CutFace T,⟪b i,K (degreeGatePhysicalWeight g T τ)⟫*
      ⟪b j,degreeGatePhysicalWeight g T τ⟫)=_ at H
    simpa only [he,hg] using H

end
end JSP960.BookPrivateCavity
