module

public import TrueFourCycleForwardOverflowComparison
public import TrueFourCycleForwardLocalSupportTransfer
public import BookJointSurvivalOutsideTypes
@[expose] public section

/-! A physical-type inclusion between two genuine transcripts
implies enrolled-label inclusion, even when the two chronological
orders and first insertion sites differ. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section

theorem actual_enrollment_inclusion_from_invoked_labels
    {O C O' C' : Type*} {g : Graph} {os os' : List Offer}
    (P : Presentation O C g os) (Q : Presentation O' C' g os')
    {leftSeeds rightSeeds : Finset ℕ}
    {A : List (Action C O)} {B : List (Action C' O')}
    (hA : Chronology P leftSeeds A) (hB : Chronology Q rightSeeds B)
    (hSeed : leftSeeds⊆advance Q rightSeeds B)
    (hTypes : ∀ d o,Action.invoke d o∈A →
      P.kind o∈invocationCode (fun _ p => Q.kind p) B ∨
        faceVerts (P.kind o)⊆advance Q rightSeeds B) :
    advance P leftSeeds A⊆advance Q rightSeeds B := by
  rw [advance_eq_seenAfter]
  intro x hx
  rcases Finset.mem_union.mp hx with hx|hx
  · exact hSeed hx
  · obtain ⟨v,hV,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    obtain ⟨⟨d,o⟩,hI,rfl⟩ := List.mem_map.mp hV
    have hA' : Action.invoke d o∈A := mem_invocations_iff.mp hI
    have hv := (visit_spec P (hA.invoked_face_known P hA').1).1
    have ht : (visit P d o).third∈faceVerts (P.kind o) := hv ▸ (visit P d o).third_mem
    rcases hTypes d o hA' with h|h
    · obtain ⟨⟨d',o'⟩,hJ,he⟩ := List.mem_map.mp h
      rw [←he] at ht
      exact (hB.invoked_face_known Q (mem_invocations_iff.mp hJ)).2 ht
    · exact h ht

end
end JSP960.TrueFourCycle
