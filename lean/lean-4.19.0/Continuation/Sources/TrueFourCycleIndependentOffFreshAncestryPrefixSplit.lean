module

public import TrueFourCycleIndependentOffFreshActualAtlasSupportChart
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

/-- Compute the three support blocks from the two literal ancestry
lists; the shared trunk is included once, regardless of ordering of
the two outward arms. -/
theorem off_fresh_ancestry_union_of_common_take (V W : List Offer) (k : ℕ)
    (hTake : V.take k = W.take k) :
    V.toFinset ∪ W.toFinset =
      (V.take k).toFinset ∪ (V.drop k).toFinset ∪ (W.drop k).toFinset := by
  have hV : V.toFinset = (V.take k).toFinset ∪ (V.drop k).toFinset := by
    rw [←List.toFinset_append,List.take_append_drop]
  have hW : W.toFinset = (V.take k).toFinset ∪ (W.drop k).toFinset := by
    rw [hTake,←List.toFinset_append,List.take_append_drop]
  rw [hV,hW]
  ext o
  simp only [Finset.mem_union]
  tauto

/-- In the canonical two-address atlas, the actual formal prefix
itself, rather than equality of the painted terminal focuses,
identifies the trunk roster. -/
theorem off_fresh_actual_atlas_ancestry_prefix_split
    (S : DegreeGateCoverChart) (hs : DegreeGateTreeChart S)
    (t u : Offer) (ht : t∈S.roster) (hu : u∈S.roster) (k : ℕ) :
    let V := degreeGateAncestralBirths S hs (degreeGateBirthParent t) (S.live t ht).1
    let W := degreeGateAncestralBirths S hs (degreeGateBirthParent u) (S.live u hu).1
    V.take k = W.take k → V.toFinset∪W.toFinset =
      (V.take k).toFinset∪(V.drop k).toFinset∪(W.drop k).toFinset := by
  intro V W hTake
  exact off_fresh_ancestry_union_of_common_take V W k hTake

#print axioms off_fresh_actual_atlas_ancestry_prefix_split
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
