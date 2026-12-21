module

public import BookJointSurvivalRetainedChecks
@[expose] public section

/-! Project a recorded ordinary resource to an actual visited birth,
then source its genuine priority path and preceding checks. The
first-introduction proof tracks the exact chronological occurrence, not
a later repeat of the same triangle. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Visits PhysicalInvocation
open scoped List

variable {O C : Type*} {g : Graph} {os : List Offer}
variable (P : Presentation O C g os)

@[simp] theorem timelineVisits_read_cons (c : C) (o : O) (xs : List (Action C O)) :
    timelineVisits P (Action.read c o::xs) = timelineVisits P xs := rfl

@[simp] theorem timelineVisits_invoke_cons (c : C) (o : O) (xs : List (Action C O)) :
    timelineVisits P (Action.invoke c o::xs) = visit P c o :: timelineVisits P xs := rfl

theorem firstIntro_actual_birth
    {seen : Finset ℕ} {xs : List (Action C O)} {v : PivotVisit}
    (hv : v ∈ firstIntroductions seen (timelineVisits P xs)) :
    ∃ early late c o, xs = early++Action.invoke c o::late ∧
      v = visit P c o ∧ v.third ∉ advance P seen early := by
  induction xs generalizing seen with
  | nil => simp [timelineVisits,invocations,firstIntroductions] at hv
  | cons act xs ih =>
    cases act with
    | read c o =>
      obtain ⟨early,late,d,p,he,hv',hn⟩ := ih hv
      exact ⟨Action.read c o::early,late,d,p,by rw [List.cons_append,he],hv',hn⟩
    | invoke c o =>
      by_cases hOld : (visit P c o).third ∈ seen
      · have hV : v ∈ firstIntroductions (insert (visit P c o).third seen) (timelineVisits P xs) := by
          simpa only [timelineVisits_invoke_cons,firstIntroductions,ite_eq_left hOld] using hv
        obtain ⟨early,late,d,p,he,hv',hn⟩ := ih hV
        exact ⟨Action.invoke c o::early,late,d,p,by rw [List.cons_append,he],hv',hn⟩
      · have hV : v = visit P c o ∨ v ∈ firstIntroductions (insert (visit P c o).third seen) (timelineVisits P xs) := by
          simpa only [timelineVisits_invoke_cons,firstIntroductions,ite_eq_right hOld,List.mem_cons] using hv
        rcases hV with rfl | ht
        · exact ⟨[],xs,c,o,rfl,rfl,hOld⟩
        · obtain ⟨early,late,d,p,he,hv',hn⟩ := ih ht
          exact ⟨Action.invoke c o::early,late,d,p,by rw [List.cons_append,he],hv',hn⟩

theorem Chronology.actual_birth_invocation
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    {seed : Finset Edge} {seen : Finset ℕ} {xs : List (Action C O)} (h : Chronology P seen xs)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    {e : Edge} (he : e ∈ (h.birthLog P hHost hCanon hSeed).ordinary) (heSeed : e ∉ seed) :
    ∃ early late c o, xs = early++Action.invoke c o::late ∧
      (visit P c o).third ∉ advance P seen early ∧ e ∈ (P.data (P.next o)).focus := by
  have hIntro := (h.invoked_legal P hHost).first_legal
  have hBR : e ∈ birthResources (hIntro.toBirthLog hCanon hSeed).label
      (hIntro.toBirthLog hCanon hSeed).parent :=
    (Finset.mem_union.mp he).resolve_left heSeed
  obtain ⟨v,hv,b,hEq⟩ := (IntroductionTrace.mem_birthResources_iff hIntro hCanon hSeed _).mp hBR
  obtain ⟨early,late,c,o,hx,hv',hNew⟩ := firstIntro_actual_birth P hv
  have hCall := (hx ▸ h : Chronology P seen (early ++ Action.invoke c o :: late)).at_invoke P
  rw [hv'] at hNew hEq
  refine ⟨early,late,c,o,hx,hNew,?_⟩
  rw [fresh_child_is_two_spokes P (fun f hf => hCanon f (List.mem_toFinset.mpr hf)) hCall.1 hCall.2 hNew,
    ← hEq]
  cases b <;> simp

variable {Root : Type*} {L : ℕ}

/-- Every nonseed resource selected for the actual compressed skeleton
comes from an actual birth ancestry. This is a physical prefix lemma;
it creates neither independent clocks nor additional available edges. -/
theorem canonical_birth_resource_path
    (hinit : ∀ T ∈ os, Eligible g T) (get : Address Root g os L → ℝ)
    (fuel : ℕ) (t : ℝ) (cs : List (Call Root g os L)) (seed : Finset Edge) (seen : Finset ℕ)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (hSeed : seed ⊆ within seen g.toFinset)
    (hRoots : ∀ c ∈ cs, coversFocus seen (physicalCall c).focus) (e : Edge)
    (he : let P₀ := actualPresentation Root g os L hinit
          let s := (timedBook_safe P₀ get fuel t cs seen hRoots).birthLog P₀
            (fun T hT f hf => List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf)))
            hCanon hSeed
          e ∈ s.ordinary)
    (heSeed : e ∉ seed) :
    ∃ o : Address Root g os L, e ∈ (physicalCall (nextCall o)).focus ∧
      ∃ c ∈ cs, ∃ path : List (OfferType os), path ≠ [] ∧ path.length ≤ fuel ∧
        (ancestryAddresses c path).getLast? = some o ∧
        (∀ q ∈ RetainedChecks.selectedChecks fuel c path ((ancestryAddresses c path).map get),
          ∀ keep, ((q.program keep).run get).2 = true) := by
  let P₀ := actualPresentation Root g os L hinit
  let hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset :=
    fun T hT f hf => List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
  have hS := timedBook_safe P₀ get fuel t cs seen hRoots
  obtain ⟨early,late,a,o,hx,_,hc⟩ := hS.actual_birth_invocation P₀ hHost hCanon hSeed he heSeed
  have ho : Action.invoke a o ∈ (timedBook get catalog nextCall fuel t cs).1 := by
    change Action.invoke a o ∈ (timedBook get P₀.catalog P₀.next fuel t cs).1
    rw [hx]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨c,hc',path,hNE,hL,hPath,hCheck⟩ :=
    RetainedChecks.actual_reached_path_recovers_checks get fuel t cs ho
  exact ⟨o,hc,c,hc',path,hNE,hL,hPath,hCheck⟩

end JSP960.BookJointSurvival.Timeline
