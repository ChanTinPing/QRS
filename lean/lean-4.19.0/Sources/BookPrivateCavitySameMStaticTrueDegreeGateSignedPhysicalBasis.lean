module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalGram
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalColumns
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical RealInnerProductSpace
noncomputable section

theorem degree_gate_physical_gram_basis (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (hh : 0<h) (j : CutEdge g) :
    let G := degreeGateSignedGram Finset.univ (degreeGatePhysicalWeight g T)
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    let b := EuclideanSpace.single j (1:ℝ)
    G b=h • b+h • A b+(degreeGateIncDegree T j.1-h) • b := by
  intro G A b
  apply degreeGateToEuclidean.symm.injective
  funext i
  have H := degree_gate_physical_gram_comp g T hw h hh b i
  change (G b) i=degreeGateIncDegree T i.1*b i+h*(A b) i at H
  change (G b) i=h*b i+h*(A b) i+(degreeGateIncDegree T j.1-h)*b i
  rw [H]
  by_cases hij : i=j
  · subst i
    ring
  · simp [b,EuclideanSpace.single_apply,hij]

theorem degree_gate_physical_basis_eval (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (i j : CutEdge g) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    let b := fun e : CutEdge g=>EuclideanSpace.single e (1:ℝ)
    ⟪b i,b j⟫=(if i=j then 1 else 0) ∧ ⟪b i,A (b j)⟫=degreeGateNormalizedAdj T h i.1 j.1 := by
  intro A b
  constructor
  · simp [b,EuclideanSpace.inner_single_left,EuclideanSpace.single_apply]
  · change ⟪EuclideanSpace.single i (1:ℝ),A (b j)⟫=_
    simp only [EuclideanSpace.inner_single_left,map_one,one_mul]
    exact degree_gate_physical_euclidean_first_column g T hw h i j

theorem degree_gate_physical_basis_same (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (i : CutEdge g) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    let b := EuclideanSpace.single i (1:ℝ)
    ⟪b,A b⟫=0 := by
  intro A b
  have H := (degree_gate_physical_basis_eval g T hw h i i).2
  change ⟪b,A b⟫=_ at H
  rw [H]
  simp [degreeGateNormalizedAdj,degreeGateTriangleAdj]

theorem degree_gate_physical_basis_incident (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (hh : 0<h) (i j : CutEdge g)
    (hij : i≠j) (q : CutFace T) (hi : i.1∈q.1.edges) (hj : j.1∈q.1.edges) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    let b := fun e : CutEdge g=>EuclideanSpace.single e (1:ℝ)
    h*⟪b i,A (b j)⟫=1 := by
  intro A b
  have H := (degree_gate_physical_basis_eval g T hw h i j).2
  change ⟪b i,A (b j)⟫=_ at H
  rw [H,degreeGateNormalizedAdj,degree_gate_adj_is_indicator]
  have hW : degreeGateAdjWitness T i.1 j.1 := ⟨fun heq=>hij (Subtype.ext heq),q.1,q.2,hi,hj⟩
  rw [if_pos hW]
  field_simp

end
end JSP960.BookPrivateCavity
