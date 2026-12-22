module

public import BookJointSurvivalBirthPrefix
public import TrueFourCycleNonincidentCrossEdge
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

/-- The outside endpoint born before the first y-face has its actual birth
in that strict action prefix. Its registered parents do not include y.
Therefore the literal chronological birth log pays the extra edge. -/
theorem nonincident_literal_birth_support
    (P : Presentation O C g os)
    (hHost : ∀ T∈os, faceEdges T⊆g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {pre post : List (Action C O)}
    (h : Chronology P seen (pre++post))
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hSeed : seed⊆within seen g.toFinset)
    (x y : ℕ) (hy : y∈seen) (hx : x∉seen)
    (hOld : x∈advance P seen pre)
    (hBefore : ∀ c o,Action.invoke c o∈pre → y∉faceVerts (P.kind o))
    (hXY : edge x y∈g.toFinset) :
    ∃ F : Finset Edge,seed⊆F ∧ F⊆g.toFinset ∧
      F.card=seed.card+2*(firstIntroductions seen (timelineVisits P (pre++post))).length+1 := by
  classical
  let B := h.birthLog P hHost hCanon hSeed
  have hxFull : x∈B.enrolled := by
    rw [show B.enrolled=advance P seen (pre++post) from h.birthLog_enrolled P hHost hCanon hSeed,
      advance_append]
    exact advance_extends P _ _ hOld
  change x∈seen∪Finset.univ.image B.label at hxFull
  have hxLabel : x∈Finset.univ.image B.label :=
    (Finset.mem_union.mp hxFull).resolve_left hx
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hxLabel
  have hXEarlier : B.label i∈advance P seen pre := hi.symm ▸ hOld
  obtain ⟨a,b,c,o,hxPre,_,hParent,_⟩ := full_birth_from_earlier_prefix P hHost h hCanon hSeed i hXEarlier
  have hMem : Action.invoke c o ∈ pre := by rw [hxPre]; simp
  have hChron : Chronology P seen (a++Action.invoke c o::b) := by
    rw [←hxPre]
    exact h.prefix P
  have hCat := (hChron.at_invoke P).1
  have hPar (j : Bool) : B.parent i j ≠ y := by
    intro hEq
    have hPivot := congrFun hParent j
    have hFace : (visit P c o).pivot j∈faceVerts (P.kind o) := by
      rw [←(visit_spec P hCat).1]
      cases j
      · exact (visit P c o).left_mem
      · exact (visit P c o).right_mem
    exact hBefore c o hMem (by simpa only [hPivot.trans hEq] using hFace)
  exact nonincident_cross_edge_adds_one B i y hy hPar (by
    change edge (B.label i) y ∈ g.toFinset
    rw [hi]
    exact hXY)

end
end JSP960.TrueFourCycle
