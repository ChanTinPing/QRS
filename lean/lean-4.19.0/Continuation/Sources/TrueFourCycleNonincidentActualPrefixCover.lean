module

public import TrueFourCycleNonincidentLiteralBirth
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

/-- A real invoked face exposes all three labels at that exact prefix.
This does not count any eager candidate which was merely read. -/
theorem physical_invoked_face_covered
    (P : Presentation O C g os) {seen : Finset ℕ} {xs : List (Action C O)}
    (h : Chronology P seen xs)
    {c : C} {o : O} (hin : Action.invoke c o∈xs) :
    faceVerts (P.kind o)⊆advance P seen xs := by
  obtain ⟨a,b,he⟩ := List.append_of_mem hin
  have H : Chronology P seen (a++Action.invoke c o::b) := he ▸ h
  obtain ⟨hC,hFocus⟩ := H.at_invoke P
  let v := visit P c o
  obtain ⟨hT,hEdge⟩ := visit_spec P hC
  have hBoth := hFocus _ hEdge
  rw [he,advance_append,advance_cons,stepSeen_invoke]
  refine (show faceVerts (P.kind o)⊆insert v.third (advance P seen a) from ?_).trans
    (advance_extends P _ _)
  rw [←hT,v.verts]
  intro z hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl|rfl|rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem hBoth.1
  · exact Finset.mem_insert_of_mem hBoth.2

/-- In the actual first-hit split, the witness x is inherited from a
prefix predecessor face, not created by the hit. This is the concrete
side condition used to locate its first birth in the earlier prefix. -/
theorem nonincident_first_hit_actual_support
    (P : Presentation O C g os) (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {pre post : List (Action C O)}
    (h : Chronology P seen (pre++post))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (x y : ℕ) (hy : y∈seen) (hx : x∉seen)
    (hPrev : ∃ c o,Action.invoke c o∈pre ∧ x∈faceVerts (P.kind o))
    (hBefore : ∀ c o,Action.invoke c o∈pre → y∉faceVerts (P.kind o))
    (hHit : ∃ T∈os,edge x y∈faceEdges T) :
    ∃ F : Finset Edge,seed⊆F ∧ F⊆g.toFinset ∧
      F.card=seed.card+2*(firstIntroductions seen (timelineVisits P (pre++post))).length+1 := by
  obtain ⟨c,o,hMem,hX⟩ := hPrev
  obtain ⟨T,hT,hCross⟩ := hHit
  exact nonincident_literal_birth_support P hHost h hCanon hSeed x y hy hx
    (physical_invoked_face_covered P (h.prefix P) hMem hX) hBefore (hHost T hT hCross)

end
end JSP960.TrueFourCycle
