module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalBasis
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalCovariance
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalKernel
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedRestrictedCenter
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalKernelEstimates
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

theorem degree_gate_physical_kernel_covariance_error (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h s B m n ζ : ℝ) (hh : 0<h) (hs : 0≤s)
    (hB : 0≤B) (hm : 0≤m) (hn : 0≤n) (hζ : 0≤ζ) :
    let C := degreeGatePhysicalC g T hw h
    let A := degreeGateConjugate degreeGateToEuclidean C
    let b := fun i : CutEdge g=>EuclideanSpace.single i (1:ℝ)
    let G := degreeGateSignedGram univ (degreeGatePhysicalWeight g T)
    let X := fun τ i=>degreeGateSignedFirstKernel C h s (fun x=>degreeGateIncWeight τ.1 x.1) i
    let J := s*(B*s*n+B*((2/h)*(s+1)))
    (∀ t∈Icc 0 s,‖exp ℝ ((-t) • C)‖≤B)→
    (∀ i,‖A (b i)‖≤m ∧ ‖A (A (b i))‖≤n)→
    (∀ i : CutEdge g, |degreeGateIncDegree T i.1/h-1|≤ζ)→
    ∀ i j : CutEdge g,
      |(∑ τ : CutFace T,X τ i*X τ j)-s^2*(degreeGateWalk2 g.toFinset T i.1 j.1/h)|≤
      ‖G‖*(J*(s*m+J)+s*m*J)+s^2*(m*((h*ζ)*m+h*n)) := by
  intro C A b G X J hOp hNorm hRow i j
  let K := degreeGateSignedKernelOperator A h s
  let E := G-h • (1:EuclideanSpace ℝ (CutEdge g)→L[ℝ] EuclideanSpace ℝ (CutEdge g))-h • A
  have hNoise : ‖E‖≤h*ζ := degree_gate_physical_gram_noise_norm g T hw h ζ hh hζ hRow
  have hRaw := degree_gate_signed_kernel_gram_covariance_error A E K h s (b i) (b j) hh.le hs
  have he : h • (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (CutEdge g)))+E+h • A=G := by
    change h • (1:EuclideanSpace ℝ (CutEdge g)→L[ℝ] EuclideanSpace ℝ (CutEdge g))+E+h • A=G
    dsimp [E]
    abel
  dsimp only at hRaw
  rw [he] at hRaw
  have hhI := (degree_gate_physical_kernel_readouts g T hw h s i j).1
  change (∑ τ : CutFace T,X τ i*X τ j)=⟪K (b i),G (K (b j))⟫ at hhI
  have hWalk := degree_gate_physical_quadratic_covariance g T hw h hh i j
  change h*⟪A (b i),A (b j)⟫=_ at hWalk
  rw [←hhI,mul_assoc (s^2),hWalk] at hRaw
  have hBnd := (degree_gate_physical_kernel_intermediate_estimates g T hw h s B m n hh hs hB hm hn hOp hNorm).1
  have hJ : 0≤J := by dsimp [J]; positivity
  change ∀ i : CutEdge g, ‖K (b i)-s • A (b i)‖≤J ∧ ‖K (b i)‖≤s*m+J at hBnd
  refine hRaw.trans (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (norm_nonneg G))
    (mul_le_mul_of_nonneg_left (mul_le_mul (hNorm i).1 (add_le_add ?_ ?_) (by positivity) hm) (sq_nonneg s)))
  · exact mul_le_mul (hBnd i).1 (hBnd j).2 (norm_nonneg _) hJ
  · exact mul_le_mul (mul_le_mul_of_nonneg_left (hNorm i).1 hs) (hBnd j).1 (norm_nonneg _) (by positivity)
  · exact mul_le_mul hNoise (hNorm j).1 (norm_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_left (hNorm j).2 hh.le

end
end JSP960.BookPrivateCavity
