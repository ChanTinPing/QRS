module

public import TrueFourCycleIndependentOffFreshShortWheelPrice
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeSector
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical BigOperators
noncomputable section

/-- The enrolled set of the actual two-mark canonical atlas includes
all three labels of each selected birth and both initial endpoints. -/
theorem off_fresh_enrolled_endpoints_from_ancestry
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) :
    let L := degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1
    let R := degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1
    let X := L.toFinset∪R.toFinset
    let U := degreeGateEdgeVertices (degreeGatePositiveSupport X)
    0∈U ∧ 1∈U ∧
      (∀ o∈L,o.a∈U ∧ o.b∈U ∧ o.c∈U) ∧
      (∀ o∈R,o.a∈U ∧ o.b∈U ∧ o.c∈U) := by
  intro L R X U
  have hG := degree_gate_two_mark_positive_ancestry S hs t u ht hu
  have hr : (0,1)∈degreeGatePositiveSupport X := by simp [degreeGatePositiveSupport]
  have h0 : 0∈U := mem_biUnion.mpr ⟨(0,1),hr,by simp⟩
  have h1 : 1∈U := mem_biUnion.mpr ⟨(0,1),hr,by simp⟩
  have hX (o : Offer) (ho : o∈X) : o.a∈U ∧ o.b∈U ∧ o.c∈U := by
    have hParent : degreeGateBirthParent o∈degreeGatePositiveSupport X := hG.2.1 o ho
    have hChild : (o.a,o.c)∈degreeGatePositiveSupport X := by
      apply Finset.mem_insert_of_mem
      exact mem_biUnion.mpr ⟨o,ho,by simp⟩
    exact ⟨mem_biUnion.mpr ⟨degreeGateBirthParent o,hParent,by simp [degreeGateBirthParent]⟩,
      mem_biUnion.mpr ⟨degreeGateBirthParent o,hParent,by simp [degreeGateBirthParent]⟩,
      mem_biUnion.mpr ⟨(o.a,o.c),hChild,by simp⟩⟩
  exact ⟨h0,h1,fun o ho=>hX o (mem_union_left _ (List.mem_toFinset.mpr ho)),
    fun o ho=>hX o (mem_union_right _ (List.mem_toFinset.mpr ho))⟩

#print axioms off_fresh_enrolled_endpoints_from_ancestry
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
