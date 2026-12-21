module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeTransport
public import TrueFourCycleOpenWedgeExcessNativeHost
@[expose] public section

/-! The full offer-row cardinality, unlike a singleton survival
upper bound, does transfer to the augmented host, since the new
row is exactly empty. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
noncomputable section

theorem closure_full_catalogue_width
    (g : Graph) (d : Edge) (S : Finset Offer)
    (hw : ∀ U∈S,Eligible g U) (hw' : ∀ U∈S,Eligible (d::g) U)
    (row : ℕ) (hW : ∀ e,((physicalCatalog g S hw).offers e).card≤row) :
    ∀ e,((physicalCatalog (d::g) S hw').offers e).card≤row := by
  classical
  intro e
  let E := closureHostEdge (fake_cons_real_subset g d)
  let C := physicalCatalog (d::g) S hw'
  by_cases h : e.val∈g.toFinset
  · let f : CutEdge g := ⟨e.val,h⟩
    have hE : E f=e := Subtype.ext rfl
    have hRows := (closure_physicalCatalog_child_transport (fake_cons_real_subset g d) S hw hw').1 f
    change (C.offers e).card≤row
    rw [←hE,hRows]
    exact hW f
  · have hEmpty : C.offers e=∅ := by
      apply Finset.eq_empty_iff_forall_not_mem.mpr
      intro u hu
      have hMem := (mem_physicalCatalog (d::g) S hw' u e).mp hu
      exact h (List.mem_toFinset.mpr (eligible_iff_edges.mp (hw u.val u.property) _ (mem_faceEdges.mp hMem)))
    change (C.offers e).card≤row
    rw [hEmpty,Finset.card_empty]
    exact Nat.zero_le _

end
end JSP960.TrueFourCycle
