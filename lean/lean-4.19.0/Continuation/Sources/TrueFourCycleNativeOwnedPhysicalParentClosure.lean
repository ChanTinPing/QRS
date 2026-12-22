module

public import TrueFourCycleNativeDeclaredReverseBirths
public import TrueFourCycleNativeParentHullDefs
@[expose] public section

/-! The literal old-enrollment test on a declared cell supplies actual
parent closure, using its unchanged actions and the original first-birth
ledger. The closure is not taken in the enlarged preplant. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 6000000 in
theorem known_clean_preplant_is_original_parent_closed
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    {seed core : Finset Edge} {seen ext : Finset ℕ} {full : List (Action C O)}
    (h : Chronology P seen full) (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : seed⊆within seen g.toFinset)
    (hWithin : core⊆within (seen∪ext) g.toFinset)
    (hKnown : ext⊆advance P seen full)
    (hClean : extraSnapshot P core (seen∪ext) full=∅) :
    ActualVertexParentClosed (h.birthLog P hHost hCanon hSeed) (seen∪ext) := by
  classical
  let L := h.birthLog P hHost hCanon hSeed
  have hOrd := clean_preplant_covers_original_birth_rows P hHost h hCanon hSeed hKnown hClean
  change ActualVertexParentClosed L (seen∪ext)
  intro x hx y hy
  by_cases he : ∃ i,L.label i=x
  · obtain ⟨i,rfl⟩ := he
    have hx₀ : L.label i∉seen := by
      intro hI
      exact (L.freshRank i).ne' (L.initRank _ hI)
    have hx₁ : L.label i∈ext := (Finset.mem_union.mp hx).resolve_left hx₀
    rw [L.backSlots_at_birth] at hy
    have hEnds (b : Bool) : L.parent i b∈seen∪ext := by
      have hh := hWithin (hOrd i hx₁ b)
      have hp : L.parent i b∈edgeEnds (L.bornEdge i b) := by
        change L.parent i b∈edgeEnds (edge (L.label i) (L.parent i b))
        rw [edgeEnds_edge]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have hFin := (Finset.mem_filter.mp hh).2
      change L.parent i b∈{(L.bornEdge i b).1,(L.bornEdge i b).2} at hp
      rcases Finset.mem_insert.mp hp with hL|hR
      · exact hL.symm ▸ hFin.1
      · exact (Finset.mem_singleton.mp hR).symm ▸ hFin.2
    rcases Finset.mem_insert.mp hy with h0|h1
    · exact h0.symm ▸ hEnds false
    · exact (Finset.mem_singleton.mp h1).symm ▸ hEnds true
  · rw [BirthLog.backSlots,dite_eq_right he] at hy
    exact (Finset.notMem_empty _ hy).elim

end
end JSP960.TrueFourCycle
