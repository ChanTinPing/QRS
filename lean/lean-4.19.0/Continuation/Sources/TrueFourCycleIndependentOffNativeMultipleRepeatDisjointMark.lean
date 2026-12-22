module

public import TrueFourCycleIndependentOffNativeMultipleRepeatDisjointPrice
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- One retained physical mark. The unequal case lifts the exact
two-focus test to the full proposal catalogue for its singleton
cap. The equal case never lifts to that catalogue: it pays one
actual live row. -/
def offNativeDisjointDecodedMarks {N s : ℕ}
    (equal : Bool) (A : Finset Offer) (G : Graph) (l r k : ℕ)
    (D : ℕ→Bool) (b : Bool) (Z : List ℕ) (I : DegreeGatePlanLabels N s) (O : List ℕ) : Finset Offer :=
  if equal then
    let E := degreeGateCountDecodedEnds A l r k D b Z I O
    (liveProposals A G).filter fun t =>
      canonicalEdge E.1.1 E.1.2∈t.edges ∧ canonicalEdge E.2.1 E.2.2∈t.edges
  else offNativeUnequalDecodedMarks A A l r k D b Z I O

theorem off_native_disjoint_decoded_marks_cap {N s : ℕ}
    (equal : Bool) (A : Finset Offer) (G : Graph) (l r k : ℕ)
    (D : ℕ→Bool) (b : Bool) (Z : List ℕ) (I : DegreeGatePlanLabels N s) (O : List ℕ)
    (L : ℕ) (hRow : ∀ x y,((liveProposals A G).filter fun t=>canonicalEdge x y∈t.edges).card≤L) :
    (offNativeDisjointDecodedMarks equal A G l r k D b Z I O).card≤
      offNativeDisjointRepeatMarkWidth equal L := by
  cases equal
  · exact off_native_unequal_decoded_marks_cap A A l r k D b Z I O
  · let E := degreeGateCountDecodedEnds A l r k D b Z I O
    have hSub : (liveProposals A G).filter (fun t => canonicalEdge E.1.1 E.1.2∈t.edges ∧
        canonicalEdge E.2.1 E.2.2∈t.edges) ⊆
        (liveProposals A G).filter (fun t=>canonicalEdge E.1.1 E.1.2∈t.edges) := by
      intro t ht
      exact mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩
    exact (Finset.card_le_card hSub).trans (hRow E.1.1 E.1.2)

theorem off_native_disjoint_decoded_mark_mem {N s : ℕ}
    (equal : Bool) (A : Finset Offer) (G : Graph) (l r k : ℕ)
    (D : ℕ→Bool) (b : Bool) (Z : List ℕ) (I : DegreeGatePlanLabels N s) (O : List ℕ) (t : Offer) :
    let E := degreeGateCountDecodedEnds A l r k D b Z I O
    t∈liveProposals A G →
    canonicalEdge E.1.1 E.1.2∈t.edges → canonicalEdge E.2.1 E.2.2∈t.edges →
    (equal=false → canonicalEdge E.1.1 E.1.2≠canonicalEdge E.2.1 E.2.2) →
    t∈offNativeDisjointDecodedMarks equal A G l r k D b Z I O := by
  intro E ht h₁ h₂ hDif
  cases equal
  · change t∈offNativeUnequalDecodedMarks A A l r k D b Z I O
    change t∈(if canonicalEdge E.1.1 E.1.2≠canonicalEdge E.2.1 E.2.2 then
      A.filter (fun τ=>canonicalEdge E.1.1 E.1.2∈τ.edges ∧ canonicalEdge E.2.1 E.2.2∈τ.edges) else ∅)
    rw [ite_eq_left (hDif rfl)]
    exact mem_filter.mpr ⟨(mem_filter.mp ht).1,h₁,h₂⟩
  · exact mem_filter.mpr ⟨ht,h₁,h₂⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
