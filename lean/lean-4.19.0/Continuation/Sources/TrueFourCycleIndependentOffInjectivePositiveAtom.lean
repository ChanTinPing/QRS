module

public import TrueFourCycleIndependentOffVisitedPositiveSupport
public import BookPrivateCavitySameMStaticTrueDegreeGateInjectiveAtomIsolation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- In the literal injective sector the chart's strict support theorem
identifies the type of every positive ancestor. No ancestor can be
one of the absent terminal marks of a genuine fork. -/
theorem off_native_injective_positive_ancestor_clean
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (hTri : degreeGateTrianglesAreBirths S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster)
    (hne : t≠u) (hSame : S.physical t=S.physical u) :
    let e := degreeGateBirthParent t
    let f := degreeGateBirthParent u
    let L := degreeGateAncestralBirths S hs e (S.live t ht).1
    let R := degreeGateAncestralBirths S hs f (S.live u hu).1
    let X := L.toFinset∪R.toFinset
    Set.InjOn S.φ ↑(degreeGateEdgeVertices (degreeGatePositiveSupport X)) →
    t∉L → t∉R → u∉L → u∉R →
    ∀ w∈X,S.physical w≠S.physical t := by
  intro e f L R X hInj htL htR huL huR w hw hW
  have hLG := degree_gate_ancestral_births_geom S hs e (S.live t ht).1
  have hRG := degree_gate_ancestral_births_geom S hs f (S.live u hu).1
  have hX : X⊆S.roster := Finset.union_subset hLG.1 hRG.1
  have hAnc : DegreeGateAncestral X := by
    intro q hq
    rw [degree_gate_union_positive_support]
    exact (Finset.mem_union.mp hq).elim
      (fun h=>Finset.mem_union_left _ (hLG.2.1 q h))
      (fun h=>Finset.mem_union_right _ (hRG.2.1 q h))
  have hE : e∈degreeGatePositiveSupport X := by
    rw [degree_gate_union_positive_support]
    exact Finset.mem_union_left _ hLG.2.2
  have hF : f∈degreeGatePositiveSupport X := by
    rw [degree_gate_union_positive_support]
    exact Finset.mem_union_right _ hRG.2.2
  have hT : e∈t.edges := by simp [e,degreeGateBirthParent,Offer.edges]
  have hU : f∈u.edges := by simp [f,degreeGateBirthParent,Offer.edges]
  have hP : degreeGateBirthParent w∈w.edges := by simp [degreeGateBirthParent,Offer.edges]
  have hCases := degree_gate_injective_marks_unique_on_support S hs hTri X hX hInj
    t u (S.physical t) ht hu hne rfl hSame.symm e f hT hU hE hF
    w (hX hw) hW (degreeGateBirthParent w) hP (hAnc w hw)
  rcases hCases with rfl|rfl
  · rcases Finset.mem_union.mp hw with h|h
    · exact htL (List.mem_toFinset.mp h)
    · exact htR (List.mem_toFinset.mp h)
  · rcases Finset.mem_union.mp hw with h|h
    · exact huL (List.mem_toFinset.mp h)
    · exact huR (List.mem_toFinset.mp h)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
