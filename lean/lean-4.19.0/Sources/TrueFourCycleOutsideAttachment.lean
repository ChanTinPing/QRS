module

public import TrueFourCycleActualAnchorLink
public import BookJointSurvivalOutsideTypes
@[expose] public section

/-! An actual invocation outside an ancestor-closed core cannot return
to it: away from the marked exceptional incidences, the real parent
exclusion forces both new focuses to continue forward down one branch. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Actual
noncomputable section

variable {m : ℕ} {O C : Type*} {g : Graph} {os : List Offer}

def strictOutsideFocus (P : Presentation O C g os) (L : BirthLog m)
    (core : Finset Edge) (c : C) : Prop :=
  ∀ e ∈ (P.data c).focus, e ∈ L.ordinary ∧ e ∉ L.seed ∧ e ∉ core

theorem actual_outside_step_has_unique_forward_parent
    (P : Presentation O C g os) (L : BirthLog m) (offers : Finset Offer)
    (core : Finset Edge) (hMark : L.repairMarks offers ⊆ core)
    (hClosed : ∀ e ∈ core, ∀ p, L.resourceParent e = some p → p ∈ core)
    {c : C} {o : O} (ho : o ∈ P.catalog c)
    (hT : P.kind o ∈ offers) (hAd : L.asEnrollment.admitted (P.kind o))
    (hCan : outsideCanonical P L core c) (hOut : strictOutsideFocus P L core c) :
    ∃ e ∈ (P.data c).focus, e ∈ faceEdges (P.kind o) ∧
      (∀ e' ∈ (P.data c).focus, e' ∈ faceEdges (P.kind o) → e' = e) ∧
      strictOutsideFocus P L core (P.next o) ∧
      ∀ f ∈ (P.data (P.next o)).focus,
        L.asResourceForest.upOutside core f e := by
  classical
  obtain ⟨e,he,hF⟩ := (P.sound c o ho).2.2
  have heT := mem_faceEdges.mpr hF
  obtain ⟨heOrd,_,heOut⟩ := hOut e he
  have hBorn : L.asEnrollment.birthFace (P.kind o) := by
    by_contra hN
    exact heOut (hMark (Finset.mem_union_left _
      (exceptional_ordinary_contact_marked hT hAd hN heT heOrd)))
  obtain ⟨i,hi⟩ := L.birthFace_index hBorn
  have hFace := L.birthFace_edges i hi
  have hAny (e' : Edge) (he' : e' ∈ (P.data c).focus) (hT' : e' ∈ faceEdges (P.kind o)) :
      e' = edge (L.parent i false) (L.parent i true) := by
    rw [hFace] at hT'
    simp only [Finset.mem_insert,Finset.mem_singleton] at hT'
    have bad (b : Bool) (hb : e' = L.bornEdge i b) : False := by
      obtain ⟨hoOrd,hoSeed,hoOut⟩ := hOut e' he'
      obtain ⟨T,hp,hO⟩ := hCan e' he' hoOrd hoSeed hoOut
      have hEq := L.ownsType_unique hO ⟨i,b,hb,hi⟩
      exact (P.sound c o ho).2.1 (hEq ▸ hp.symm)
    rcases hT' with h | h | h
    · exact h
    · exact (bad false h).elim
    · exact (bad true h).elim
  have hPivot := hAny e he heT
  have hN (f : Edge) (hf : f ∈ (P.data (P.next o)).focus) :
      ∃ b, f = L.bornEdge i b := by
    rw [P.childFocus c o ho] at hf
    obtain ⟨hfF,hfN⟩ := Finset.mem_sdiff.mp hf
    change f ∈ faceEdges (P.kind o) at hfF
    rw [hFace] at hfF
    simp only [Finset.mem_insert,Finset.mem_singleton] at hfF
    rcases hfF with h | h | h
    · exact (hfN ((h.trans hPivot.symm).symm ▸ he)).elim
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩
  have hUp (f : Edge) (hf : f ∈ (P.data (P.next o)).focus) :
      f ∈ L.ordinary ∧ f ∉ L.seed ∧ L.asResourceForest.upOutside core f e := by
    obtain ⟨b,rfl⟩ := hN f hf
    have hp : L.resourceParent (L.bornEdge i b) = some e := by
      rw [hPivot]
      exact L.resourceParent_birth i b
    refine ⟨L.bornEdge_ordinary i b,L.bornEdge_not_seed i b,?_⟩
    exact ⟨L.ordinaryWithin (L.bornEdge_ordinary i b),L.ordinaryWithin heOrd,
      fun hf => heOut (hClosed _ hf _ hp),heOut,hp⟩
  refine ⟨e,he,mem_faceEdges.mpr hF,fun e' hE hT' => (hAny e' hE hT').trans hPivot.symm,
    fun f hf => ?_,fun f hf => (hUp f hf).2.2⟩
  obtain ⟨hfOrd,hfSeed,hfUp⟩ := hUp f hf
  exact ⟨hfOrd,hfSeed,hfUp.2.2.1⟩

/-- Every child edge of an actual outside continuation has the same
attachment as the unique chosen outside focus. -/
theorem actual_outside_step_keeps_basin
    (P : Presentation O C g os) (L : BirthLog m) (offers : Finset Offer)
    (core : Finset Edge) (hMark : L.repairMarks offers ⊆ core)
    (hClosed : ∀ e ∈ core, ∀ p, L.resourceParent e = some p → p ∈ core)
    {c : C} {o : O} (ho : o ∈ P.catalog c)
    (hT : P.kind o ∈ offers) (hAd : L.asEnrollment.admitted (P.kind o))
    (hCan : outsideCanonical P L core c) (hOut : strictOutsideFocus P L core c) :
    ∃ e ∈ (P.data c).focus, ∃ a,
      L.asResourceForest.outsideRoot core a ∧ e ∈ L.asResourceForest.outsideBasin core a ∧
      ∀ f ∈ (P.data (P.next o)).focus, f ∈ L.asResourceForest.outsideBasin core a := by
  obtain ⟨e,he,_,_,_,hStep⟩ :=
    actual_outside_step_has_unique_forward_parent P L offers core hMark hClosed ho hT hAd hCan hOut
  obtain ⟨eOrd,_,eOut⟩ := hOut e he
  obtain ⟨a,ha,heB⟩ := L.asResourceForest.outside_root_exists core e (L.ordinaryWithin eOrd) eOut
  refine ⟨e,he,a,ha,heB,fun f hf => ?_⟩
  have hf' := hStep f hf
  exact ⟨hf'.1,hf'.2.2.1,heB.2.2.head hf'⟩

end
end JSP960.TrueFourCycle

