module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalMatrix
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedScalarIntegrated
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedScalarComposed
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedKernelGram
@[expose] public section

namespace JSP960.BookPrivateCavity
open Set Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical RealInnerProductSpace
noncomputable section

theorem degree_gate_physical_kernel_intermediate_estimates (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h s B m n : ℝ) (hh : 0<h) (hs : 0≤s) (hB : 0≤B) (hm : 0≤m) (_hn : 0≤n) :
    let C := degreeGatePhysicalC g T hw h
    let A := degreeGateConjugate degreeGateToEuclidean C
    let b := fun i : CutEdge g=>EuclideanSpace.single i (1:ℝ)
    let K := degreeGateSignedKernelOperator A h s
    (∀ t∈Icc 0 s,‖exp ℝ ((-t) • C)‖≤B)→
    (∀ i,‖A (b i)‖≤m ∧ ‖A (A (b i))‖≤n)→
      (∀ i,
        ‖K (b i)-s • A (b i)‖≤s*(B*s*n+B*((2/h)*(s+1))) ∧
        ‖K (b i)‖≤s*m+s*(B*s*n+B*((2/h)*(s+1)))) ∧
      (∀ i j,
        |⟪b i,K (b j)⟫-
          (s*⟪b i,A (b j)⟫-s^2/2*⟪A (b i),A (b j)⟫+(2/h)*(s^2/2-s)*⟪b i,b j⟫)|≤
          s*(m*(B*s^2*n)+((2/h)*(s+1))*(B*s*m)) ∧
        |⟪b i,K (A (b j))⟫-s*⟪A (b i),A (b j)⟫|≤
          s*(B*s*m*n+((2/h)*(s+1))*B*m)) := by
  intro C A b K hOp hNorm
  have hSym := degree_gate_euclidean_operator_symm C (degree_gate_physicalC_symmetric_entries g T hw h)
  have hb (i : CutEdge g) : ‖b i‖=1 := by simp [b]
  have hOp' (t : ℝ) (ht : t∈Icc 0 s) : ‖exp ℝ ((-t) • A)‖≤B :=
    (degree_gate_physicalC_euclidean_semigroup g T hw h t).trans (hOp t ht)
  have hJ (i : CutEdge g) : ‖K (b i)-s • A (b i)‖≤s*(B*s*n+B*((2/h)*(s+1))) := by
    rw [show K (b i)=degreeGateSignedFirstKernel A h s (b i) from degree_gate_signed_kernel_operator_apply A h s _]
    have H := degree_gate_signed_kernel_column_error A h s B (b i) hh hs hB hOp'
    rw [hb,mul_one] at H
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (hNorm i).2 (mul_nonneg hB hs)) _) hs)
  refine ⟨?_,?_⟩
  · intro i
    refine ⟨hJ i,?_⟩
    have hA := (norm_add_le (K (b i)-s • A (b i)) (s • A (b i)))
    rw [sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] at hA
    exact hA.trans ((add_le_add (hJ i) (mul_le_mul_of_nonneg_left (hNorm i).1 hs)).trans_eq (add_comm _ _))
  · intro i j
    simp only [K,degree_gate_signed_kernel_operator_apply]
    have H₁ := degree_gate_signed_scalar_kernel_error A B h s (b i) (b j) hB hh hs hSym hOp'
    have H₂ := degree_gate_signed_scalar_kernel_composed_error A B h s (b i) (b j) hB hh hs hSym hOp'
    rw [hb,mul_one] at H₁
    rw [hb,mul_one] at H₂
    refine ⟨H₁.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hs),
      H₂.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hs)⟩
    · exact mul_le_mul (hNorm i).1 (mul_le_mul_of_nonneg_left (hNorm j).2 (by positivity))
        (by positivity) hm
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hNorm i).1 (by positivity)) (by positivity)
    · exact mul_le_mul (mul_le_mul_of_nonneg_left (hNorm i).1 (by positivity)) (hNorm j).2 (norm_nonneg _) (by positivity)
    · exact mul_le_mul_of_nonneg_left (hNorm j).1 (by positivity)

end
end JSP960.BookPrivateCavity
