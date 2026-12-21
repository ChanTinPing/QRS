module

public import TrueFourCycleIndependentOffNativeMinimalDisjointNoCrossOrdinary
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Two different formal occurrences of one physical offer cannot
have the same two formal parent endpoints. Use the chart's local
uniqueness on their common edge, not a statement about equality
of physical raw words. -/
theorem off_native_common_type_parents_unequal
    (C : DegreeGateCoverChart) (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hNe : m≠n) (hType : C.physical m=C.physical n) :
    degreeGateBirthParent m≠degreeGateBirthParent n := by
  intro h
  apply hNe
  apply C.localUnique m hm n hn hType
  refine ⟨degreeGateBirthParent m,by simp [degreeGateBirthParent,Offer.edges],?_⟩
  rw [h]
  simp [degreeGateBirthParent,Offer.edges]

/-- Canonical formal parent edges cannot differ only by swapping
their endpoints. Hence one shared endpoint or none is exhaustive. -/
theorem off_native_distinct_mark_formal_endpoint_sets
    (C : DegreeGateCoverChart) (m n : Offer) (hm : m∈C.roster) (hn : n∈C.roster)
    (hNe : m≠n) (hType : C.physical m=C.physical n) :
    offExposeEndpoints (degreeGateBirthParent m)≠offExposeEndpoints (degreeGateBirthParent n) := by
  intro h
  have ha : m.a∈offExposeEndpoints (degreeGateBirthParent n) := by
    rw [←h]; simp [offExposeEndpoints,degreeGateBirthParent]
  have hb : m.b∈offExposeEndpoints (degreeGateBirthParent n) := by
    rw [←h]; simp [offExposeEndpoints,degreeGateBirthParent]
  have hm' := m.ab
  have hn' := n.ab
  apply off_native_common_type_parents_unequal C m n hm hn hNe hType
  simp only [offExposeEndpoints,degreeGateBirthParent,Prod.fst,Prod.snd,mem_insert,mem_singleton] at ha hb
  change (m.a,m.b)=(n.a,n.b)
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · omega
  · exact Prod.ext ha hb
  · omega
  · omega

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
