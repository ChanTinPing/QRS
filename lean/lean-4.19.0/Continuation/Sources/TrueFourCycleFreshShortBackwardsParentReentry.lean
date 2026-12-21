module

public import TrueFourCycleFreshShortBackwardsActualPayment
public import TrueFourCycleIndependentOffFreshReducedPhysicalRead
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

/-- The third label with respect to one real spoke lies on either
other spoke of the same live face. In particular a reused face
does not create a fresh choice in the backward read. -/
theorem off_fresh_short_other_edge_has_third
    (τ : Offer) (e f : Edge)
    (hs : e.1≤e.2) (he : e∈τ.edges) (hf : f∈τ.edges) (hn : f≠e) :
    endpointOf f (degreeGateThird e τ) := by
  let z := degreeGateThird e τ
  have hE : canonicalEdge e.1 e.2=e := by
    rcases e with ⟨x,y⟩
    change x ≤ y at hs
    simp [canonicalEdge,min_eq_left hs,max_eq_right hs]
  have hShape := off_fresh_face_exact_from_real_tip τ e.1 e.2 z
    (by rw [hE]; exact he) (by rw [hE])
  have hF := List.mem_toFinset.mpr hf
  rw [hShape,hE] at hF
  have hh : f=canonicalEdge e.1 z ∨ f=canonicalEdge e.2 z := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,hn,false_or] using hF
  have hz (x : ℕ) : endpointOf (canonicalEdge x z) z := by
    rcases le_total x z with h|h
    · simp [canonicalEdge,min_eq_left h,max_eq_right h,endpointOf]
    · simp [canonicalEdge,min_eq_right h,max_eq_left h,endpointOf]
  rcases hh with h|h
  · rw [h]; exact hz _
  · rw [h]; exact hz _

/-- Consecutively re-reading the same actual face is included in
the marked old-label roster once the initial focus endpoints are
present. No independent parent-failure term is necessary. -/
theorem off_fresh_short_reentry_is_old_label {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (s : OffFreshBackwardState G)
    (b : OffFreshBackwardMove G T)
    (hE : s.1.val.1∈s.2 ∧ s.1.val.2∈s.2)
    (hOld : s.1∈physicalFace G T hw b.1)
    (hNew : b.2∈physicalFace G T hw b.1)
    (hNe : b.2≠s.1)
    (hs : b.2.val.1≤b.2.val.2) :
    degreeGateThird (offFreshShortBackwardEnroll s b).1.val b.1.val∈
      (offFreshShortBackwardEnroll s b).2 := by
  have hNe' : s.1.val≠b.2.val := fun h=>hNe (Subtype.ext h.symm)
  have hh := off_fresh_short_other_edge_has_third b.1.val b.2.val s.1.val hs
    (mem_faceEdges.mp ((mem_physicalFace G T hw b.1 b.2).mp hNew))
    (mem_faceEdges.mp ((mem_physicalFace G T hw b.1 s.1).mp hOld)) hNe'
  have hq : degreeGateThird b.2.val b.1.val∈s.2 := by
    rcases hh with h|h
    · rw [←h]; exact hE.1
    · rw [←h]; exact hE.2
  exact Finset.mem_insert_of_mem hq

/-- Init by both labelled pivot endpoints. The actual adjacent
resource after one backward birth is still supported on the seen
labels, so the parent reentry payment applies at every time. -/
theorem off_fresh_short_backward_focus_stays_seen {G : Graph} {T : Finset Offer}
    (hw : ∀ τ∈T,Eligible G τ) (s : OffFreshBackwardState G)
    (b : OffFreshBackwardMove G T)
    (hE : s.1.val.1∈s.2 ∧ s.1.val.2∈s.2)
    (hOld : s.1∈physicalFace G T hw b.1)
    (hNew : b.2∈physicalFace G T hw b.1)
    (hs : s.1.val.1≤s.1.val.2) :
    let u := offFreshShortBackwardEnroll s b
    u.1.val.1∈u.2 ∧ u.1.val.2∈u.2 := by
  intro u
  let e := s.1.val
  let z := degreeGateThird e b.1.val
  have he : canonicalEdge e.1 e.2=e := by
    change (min e.1 e.2,max e.1 e.2)=e
    rw [min_eq_left hs,max_eq_right hs]
  have hh := off_fresh_face_exact_from_real_tip b.1.val e.1 e.2 z
    (he.symm ▸ (mem_faceEdges.mp ((mem_physicalFace G T hw b.1 s.1).mp hOld)))
      (by rw [he])
  have hf := (mem_physicalFace G T hw b.1 b.2).mp hNew
  change b.2.val ∈ b.1.val.edges.toFinset at hf
  rw [hh,he] at hf
  change b.2.val.1∈insert z s.2 ∧ b.2.val.2∈insert z s.2
  have hZ : z∈insert z s.2 := Finset.mem_insert_self _ _
  have h₁ : e.1∈insert z s.2 := Finset.mem_insert_of_mem hE.1
  have h₂ : e.2∈insert z s.2 := Finset.mem_insert_of_mem hE.2
  have aux (x y : ℕ) (hx : x∈insert z s.2) (hy : y∈insert z s.2) :
      (canonicalEdge x y).1∈insert z s.2 ∧ (canonicalEdge x y).2∈insert z s.2 := by
    rcases le_total x y with h|h
    · simpa [canonicalEdge,min_eq_left h,max_eq_right h] using And.intro hx hy
    · simpa [canonicalEdge,min_eq_right h,max_eq_left h] using And.intro hy hx
  simp only [Finset.mem_insert,Finset.mem_singleton] at hf
  rcases hf with h|h|h
  · rw [h]; exact ⟨h₁,h₂⟩
  · rw [h]; exact aux e.1 z h₁ hZ
  · rw [h]; exact aux e.2 z h₂ hZ

#print axioms off_fresh_short_reentry_is_old_label
end
end JSP960.TrueFourCycle
