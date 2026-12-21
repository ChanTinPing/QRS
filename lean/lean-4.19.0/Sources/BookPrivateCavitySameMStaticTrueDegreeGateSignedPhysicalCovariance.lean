module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalColumns
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalGram
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

theorem degree_gate_physical_quadratic_covariance (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (hh : 0<h) (i j : CutEdge g) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    let b := fun x : CutEdge g=>EuclideanSpace.single x (1:ℝ)
    h*⟪A (b i),A (b j)⟫=degreeGateWalk2 g.toFinset T i.1 j.1/h := by
  intro A b
  have hSym := degree_gate_euclidean_operator_symm (degreeGatePhysicalC g T hw h)
    (degree_gate_physicalC_symmetric_entries g T hw h)
  rw [←hSym (b i) (A (b j))]
  have hCoord : ⟪b i,A (A (b j))⟫=(A (A (b j))) i := by
    simp [b,EuclideanSpace.inner_single_left]
  rw [hCoord]
  have hA := degree_gate_physical_euclidean_second_column g T hw h i j
  change (A (A (b j))) i=_ at hA
  rw [hA,degree_gate_normalized_adj_sq_eq]
  field_simp
  ring

theorem degree_gate_physical_quadratic_diagonal (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h ζ : ℝ) (hh : 0<h) (i : CutEdge g)
    (hRow : |degreeGateIncDegree T i.1/h-1|≤ζ) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    let b := EuclideanSpace.single i (1:ℝ)
    |h*⟪A b,A b⟫-2|≤2*ζ := by
  intro A b
  have hQ := degree_gate_physical_quadratic_covariance g T hw h hh i i
  change h*⟪A b,A b⟫=_ at hQ
  rw [hQ,degree_gate_walk2_diagonal g T hw]
  rw [show 2*degreeGateIncDegree T i.1/h-2=2*(degreeGateIncDegree T i.1/h-1) by ring,
    abs_mul,abs_of_nonneg (show (0:ℝ)≤2 by norm_num)]
  exact mul_le_mul_of_nonneg_left hRow (by norm_num)

theorem degree_gate_physical_quadratic_off_diagonal (N K : ℕ) (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (hK : ∀ x y w : ℕ,x<N→y<N→w<N→x≠y→x≠w→y≠w→(degreeGateTripleLabelSet N g x y w).card≤K)
    (h : ℝ) (hh : 0<h) (i j : CutEdge g) (hij : i≠j) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    let b := fun x : CutEdge g=>EuclideanSpace.single x (1:ℝ)
    |h*⟪A (b i),A (b j)⟫|≤(K+4:ℕ)/h := by
  intro A b
  have hQ := degree_gate_physical_quadratic_covariance g T hw h hh i j
  change h*⟪A (b i),A (b j)⟫=_ at hQ
  rw [hQ,abs_of_nonneg (div_nonneg (degree_gate_walk2_nonnegative _ _ _ _) hh.le)]
  exact div_le_div_of_nonneg_right (degree_gate_walk2_offdiag N K g T hw hG hK i.1 j.1
    (List.mem_toFinset.mp i.2) (List.mem_toFinset.mp j.2) (fun h=>hij (Subtype.ext h))) hh.le

end
end JSP960.BookPrivateCavity
