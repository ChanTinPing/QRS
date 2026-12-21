module

public import BookJointSurvivalOutsideOrientation
@[expose] public section

/-! On the actual completed positive-extra prefix, two different
off-core focus resources cannot expose the same genuine type.
No fresh/never-invoked shortcut is used. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual PhysicalInvocation

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem Chronology.invoked_face_known
    {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs)
    {c : C} {o : O} (hm : Action.invoke c o ∈ xs) :
    o ∈ P.catalog c ∧ faceVerts (P.kind o) ⊆ advance P seen xs := by
  obtain ⟨u,v,he⟩ := List.append_of_mem hm
  have hu := ((he ▸ h : Chronology P seen (u++Action.invoke c o::v)).at_invoke P)
  have hv := visit_spec P hu.1
  have hOld := hu.2 _ hv.2
  refine ⟨hu.1,?_⟩
  rw [he,advance_append,advance_cons,stepSeen_invoke,← hv.1,(visit P c o).verts]
  intro x hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hx
  apply advance_extends P _ _
  rcases hx with rfl | rfl | rfl
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem hOld.1
  · exact Finset.mem_insert_of_mem hOld.2

theorem Chronology.read_focus_known_at_end
    {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs)
    {c : C} {o : O} (hm : Action.read c o ∈ xs) :
    o ∈ P.catalog c ∧ coversFocus (advance P seen xs) (P.data c).focus := by
  obtain ⟨u,v,he⟩ := List.append_of_mem hm
  have hu := ((he ▸ h : Chronology P seen (u++Action.read c o::v)).at_read P)
  refine ⟨hu.1,hu.2.mono ?_⟩
  rw [he,advance_append]
  exact advance_extends P _ _

theorem BirthLog.marks_in_retained_core {m : ℕ} (L : BirthLog m) (offers : Finset Offer) :
    L.repairMarks offers ⊆ L.asResourceForest.retain (L.repairMarks offers) := by
  classical
  intro x hx
  have hX : x ∈ L.asResourceForest.nodes := L.ordinaryWithin (L.repairMarks_subset_ordinary offers hx)
  simp only [ResourceForest.retain,Finset.mem_filter]
  exact ⟨hX,x,hx,Relation.ReflTransGen.refl⟩

theorem Chronology.actual_outside_parent_orientation
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers) :
    let L := h.birthLog P hHost hCanon hSeed
    let core := L.asResourceForest.retain (L.repairMarks offers)
    (∀ c o, Action.read c o ∈ xs → outsideCanonical P L core c) ∧
    (∀ c o, Action.invoke c o ∈ xs → outsideCanonical P L core c) := by
  intro L core
  refine outsideCanonical_all_reads P L offers core (BirthLog.marks_in_retained_core L offers)
    (L.asResourceForest.retain_closed (L.repairMarks offers)) hRoots h hc ?_
  intro c o ho
  have hV := h.invoked_face_known P ho
  have hM := (P.sound c o hV.1).1
  have he : L.enrolled = advance P seen xs := h.birthLog_enrolled P hHost hCanon hSeed
  exact ⟨hOffer _ hM,L.known_face_registered _ (hHost _ hM) (he.symm ▸ hV.2),hEnabled _ hM⟩

/-- On the repaired genuine trace, a repeated type at *different*
off-core ordinary focuses is impossible: a nonbirth face would mark
both of its ordinary contacts, and a birth face cannot be listed from
either of its two new spokes. Same-focus logical ownership between
different retained assays is a separate condition. -/
theorem actual_offcore_distinct_focus_no_repeat
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} {roots : Set C}
    (h : Chronology P seen xs) (hc : Causal P.next (roots,∅) xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true)
    (hRoots : ∀ c ∈ roots, (P.data c).focus ⊆ seed)
    (offers : Finset Offer) (hOffer : ∀ T ∈ os, T ∈ offers)
    {c d : C} {o p : O} (ho : Action.read c o ∈ xs) (hp : Action.read d p ∈ xs)
    {e f : Edge} (heFocus : e ∈ (P.data c).focus) (hfFocus : f ∈ (P.data d).focus)
    (heType : e ∈ faceEdges (P.kind o)) (hfType : f ∈ faceEdges (P.kind p))
    (hSame : P.kind o = P.kind p) :
    let L := h.birthLog P hHost hCanon hSeed
    let core := L.asResourceForest.retain (L.repairMarks offers)
    e ∈ L.ordinary → f ∈ L.ordinary → e ∉ core → f ∉ core → e = f := by
  intro L core heOrd hfOrd heOut hfOut
  by_contra hNe
  have hM := h.actual_outside_parent_orientation P hHost hc hCanon hSeed hEnabled hRoots offers hOffer
  have hC := h.read_focus_known_at_end P ho
  have hD := h.read_focus_known_at_end P hp
  have hF₀ := hD.2 f hfFocus
  have hE₀ := hC.2 e heFocus
  have hep : L.enrolled = advance P seen xs := h.birthLog_enrolled P hHost hCanon hSeed
  have hAll := two_focus_resources_enroll_face (hSame ▸ heType) hfType hNe hE₀.1 hE₀.2 hF₀.1 hF₀.2
  have ht := (P.sound d p hD.1).1
  have hAd : L.asEnrollment.admitted (P.kind p) := ⟨L.known_face_registered _
      (hHost _ ht) (hep.symm ▸ hAll),hEnabled _ ht⟩
  have hB : L.asEnrollment.birthFace (P.kind p) := by
    by_contra hN
    have hR := exceptional_ordinary_contact_marked (hOffer _ ht) hAd hN hfType hfOrd
    exact hfOut (BirthLog.marks_in_retained_core L offers (Finset.mem_union_left _ hR))
  obtain ⟨i,hi⟩ := L.birthFace_index hB
  have hOthers (q : C) (j : O) (hj : Action.read q j ∈ xs) (hE : P.kind j = P.kind p)
      (e' : Edge) (hF : e' ∈ (P.data q).focus) (hFType : e' ∈ faceEdges (P.kind p))
      (hOff : e' ∉ core) :
      e' = edge (L.parent i false) (L.parent i true) := by
    have hJ := (h.read_focus_known_at_end P hj).1
    have hSet := L.birthFace_edges i hi
    rw [hSet] at hFType
    simp only [Finset.mem_insert,Finset.mem_singleton] at hFType
    have hBad (b : Bool) (he : e' = L.bornEdge i b) : False := by
      obtain ⟨T,hKeep,hOwn⟩ := hM.1 q j hj _ hF (he ▸ L.bornEdge_ordinary i b)
        (he ▸ L.bornEdge_not_seed i b) hOff
      have hEq := L.ownsType_unique hOwn ⟨i,b,he,hi⟩
      exact (P.sound q j hJ).2.1 (hE.trans hEq.symm ▸ hKeep.symm)
    rcases hFType with h | h | h
    · exact h
    · exact (hBad false h).elim
    · exact (hBad true h).elim
  exact hNe ((hOthers c o ho hSame e heFocus (hSame ▸ heType) heOut).trans
    (hOthers d p hp rfl f hfFocus hfType hfOut).symm)

end JSP960.BookJointSurvival.Timeline
