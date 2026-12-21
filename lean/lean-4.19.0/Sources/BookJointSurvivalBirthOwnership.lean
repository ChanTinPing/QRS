module

public import BookJointSurvivalPrune
@[expose] public section

/-! Birth ancestry connects a mathematical birth face back to an actual
invocation. In particular the paired descendants of a fresh birth are
the two new spokes, even when the parent call itself has two focuses. -/

namespace JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped List

theorem firstIntroductions_sublist (seen : Finset ℕ) (xs : List PivotVisit) :
    firstIntroductions seen xs <+ xs := by
  induction xs generalizing seen with
  | nil => rfl
  | cons v vs ih =>
    by_cases h : v.third ∈ seen
    · rw [firstIntroductions,ite_eq_left h]
      exact (ih _).cons _
    · rw [firstIntroductions,ite_eq_right h]
      exact (ih _).cons_cons _

theorem BirthLog.birthFace_index {m : ℕ} (L : BirthLog m) {t : Offer}
    (hb : L.asEnrollment.birthFace t) :
    ∃ i : Fin m, faceVerts t = {L.label i,L.parent i false,L.parent i true} := by
  classical
  obtain ⟨z,hz,hr,he⟩ := hb
  have hPar : (L.backSlots z).Nonempty := by
    by_contra hEmpty
    have h0 : L.backSlots z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hEmpty
    change faceVerts t = insert z (L.backSlots z) at he
    have hC := faceVerts_card t
    rw [he,h0] at hC
    simp at hC
  have hLabel : ∃ i, L.label i = z := by
    by_contra hNo
    have hh : L.backSlots z = ∅ := by simp [BirthLog.backSlots,hNo]
    exact (Finset.not_nonempty_iff_eq_empty.mpr hh) hPar
  obtain ⟨i,hi⟩ := hLabel
  subst z
  refine ⟨i,?_⟩
  change faceVerts t = insert (L.label i) (L.backSlots (L.label i)) at he
  rw [L.backSlots_at_birth] at he
  exact he

theorem VisitTrace.birthFace_of_invocation {host seed : Finset Edge} {seen : Finset ℕ}
    {xs : List PivotVisit} (h : VisitTrace host seen xs)
    (hCanon : ∀ e ∈ host, e.1 < e.2) (hSeed : seed ⊆ within seen host) {t : Offer}
    (hb : (h.birthLog hCanon hSeed).asEnrollment.birthFace t) :
    ∃ v ∈ firstIntroductions seen xs, v.face = t := by
  obtain ⟨i,hi⟩ := (h.birthLog hCanon hSeed).birthFace_index hb
  let v := (firstIntroductions seen xs).get i
  refine ⟨v,List.get_mem _ _,offer_eq_of_verts_eq ?_⟩
  rw [v.verts]
  exact hi.symm

namespace PhysicalInvocation
open JSP960.BookSingleSurvival.Actual

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

theorem fresh_child_is_two_spokes {c : C} {o : O} {seen : Finset ℕ}
    (hCanonical : ∀ e ∈ g, e.1 < e.2)
    (ho : o ∈ P.catalog c) (hSeen : coversFocus seen (P.data c).focus)
    (hFresh : (visit P c o).third ∉ seen) :
    (P.data (P.next o)).focus =
      {edge (visit P c o).third ((visit P c o).pivot false),
       edge (visit P c o).third ((visit P c o).pivot true)} := by
  let v := visit P c o
  have hV := visit_spec P ho
  have hc : edge (v.pivot false) (v.pivot true) ∈ (P.data c).focus := by
    have h0 := P.focusInHost _ _ hV.2
    have h1 := hCanonical _ h0
    change v.pivot false < v.pivot true at h1
    rw [edge_of_le h1.le]
    exact hV.2
  rw [P.childFocus c o ho,← hV.1]
  change faceEdges v.face \ (P.data c).focus = _
  have hEdges := faceEdges_eq_of_three v.left_mem v.right_mem v.third_mem v.pivot_ne
    (v.third_ne false).symm (v.third_ne true).symm
  rw [hEdges,edge_comm (v.pivot false) v.third,edge_comm (v.pivot true) v.third]
  have hn (b : Bool) : edge v.third (v.pivot b) ∉ (P.data c).focus := by
    intro he
    have hEnds := hSeen _ he
    apply hFresh
    rcases le_total v.third (v.pivot b) with hl | hl
    · rw [edge_of_le hl] at hEnds
      exact hEnds.1
    · rw [edge_comm,edge_of_le hl] at hEnds
      exact hEnds.2
  ext e
  simp only [Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | h | h,hm⟩
    · exact (hm hc).elim
    · exact Or.inl h
    · exact Or.inr h
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl),hn false⟩
    · exact ⟨Or.inr (Or.inr rfl),hn true⟩

theorem born_child_omits_parent {c : C} {o p : O}
    (ho : o ∈ P.catalog c) (hp : p ∈ P.catalog (P.next o)) :
    P.kind p ≠ P.kind o := by
  have h := (P.sound (P.next o) p hp).2.1
  rw [P.childParent c o ho] at h
  exact fun he => h (congrArg some he)

end PhysicalInvocation
end JSP960.BookJointSurvival
