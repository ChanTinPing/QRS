module

public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalMatrix
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedNormalizedColumn
@[expose] public section

namespace JSP960.BookPrivateCavity
open Finset NormedSpace JSP960.BookJointSurvival JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators RealInnerProductSpace
noncomputable section

theorem degree_gate_physical_euclidean_first_column (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (i j : CutEdge g) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    (A (EuclideanSpace.single j 1)) i=degreeGateNormalizedAdj T h i.1 j.1 := by
  intro A
  have he : degreeGateToEuclidean (Pi.single j 1)=EuclideanSpace.single j 1 := rfl
  rw [←he]
  change degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    (degreeGateToEuclidean (Pi.single j 1)) i=_
  rw [degree_gate_conjugate_apply]
  exact degree_gate_physicalC_entry g T hw h i j

theorem degree_gate_physical_euclidean_second_column (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (h : ℝ) (i j : CutEdge g) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    (A (A (EuclideanSpace.single j 1))) i=degreeGateNormalizedAdjSq g.toFinset T h i.1 j.1 := by
  intro A
  change (degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    (A (EuclideanSpace.single j 1))) i=_
  rw [degree_gate_euclidean_apply]
  simp_rw [degree_gate_physicalC_entry]
  have hApply (k : CutEdge g) : (A (EuclideanSpace.single j 1)) k=degreeGateNormalizedAdj T h k.1 j.1 :=
    degree_gate_physical_euclidean_first_column g T hw h k j
  simp_rw [hApply]
  unfold degreeGateNormalizedAdjSq
  rw [Finset.univ_eq_attach,Finset.sum_attach g.toFinset
    (fun k=>degreeGateNormalizedAdj T h i.1 k*degreeGateNormalizedAdj T h k j.1)]

theorem degree_gate_physical_euclidean_column_norms (N r : ℕ) (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (hG : ∀ e∈g,e.1<e.2 ∧ e.2<N)
    (hT : ¬degreeGateTripleLarge N r g) (h : ℝ) (hh : 0<h)
    (hRow : ∀ e∈g,degreeGateIncDegree T e≤2*h) (e : CutEdge g) :
    let A := degreeGateConjugate degreeGateToEuclidean (degreeGatePhysicalC g T hw h)
    let b := EuclideanSpace.single e (1:ℝ)
    ‖A b‖^2≤4/h ∧ ‖A (A b)‖^2≤16*(1+(r+4:ℕ))/h^2 := by
  intro A b
  have hBs := degree_gate_normalized_walk_columns N r g T hw hG hT h hh hRow e.1 (List.mem_toFinset.mp e.2)
  rw [degree_gate_euclidean_norm_sq,degree_gate_euclidean_norm_sq]
  have hs (i j : Edge) : degreeGateNormalizedAdj T h i j=degreeGateNormalizedAdj T h j i := by
    unfold degreeGateNormalizedAdj degreeGateTriangleAdj
    simp only [eq_comm,and_comm]
  have hs2 (i j : Edge) : degreeGateNormalizedAdjSq g.toFinset T h i j=degreeGateNormalizedAdjSq g.toFinset T h j i := by
    unfold degreeGateNormalizedAdjSq
    apply sum_congr rfl
    intro k _
    rw [←hs k j,←hs k i,mul_comm]
  constructor
  · calc
      _ = ∑ f : CutEdge g,(degreeGateNormalizedAdj T h e.1 f.1)^2 := by
        apply sum_congr rfl
        intro f _
        rw [degree_gate_physical_euclidean_first_column g T hw h,hs]
      _ ≤ _ := by rw [Finset.univ_eq_attach,Finset.sum_attach g.toFinset (fun f=>(degreeGateNormalizedAdj T h e.1 f)^2)]; exact hBs.1
  · calc
      _ = ∑ f : CutEdge g,(degreeGateNormalizedAdjSq g.toFinset T h e.1 f.1)^2 := by
        apply sum_congr rfl
        intro f _
        rw [degree_gate_physical_euclidean_second_column g T hw h,hs2]
      _ ≤ _ := by rw [Finset.univ_eq_attach,Finset.sum_attach g.toFinset (fun f=>(degreeGateNormalizedAdjSq g.toFinset T h e.1 f)^2)]; exact hBs.2

end
end JSP960.BookPrivateCavity
