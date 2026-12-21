module

public import TrueFourCycleMixedBraceChronology
public import BookJointSurvivalZeroCanonical
@[expose] public section

/-! Every vertex and physical offer of a genuinely paired signed
pivotal path is registered in the common mixed-sweep chronology.
Neither a passive query nor an eager mere read is called an invocation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V] {g : Graph} {os : List Offer}

theorem pairedPivotPath_entered_either {T : Type*}
    (children : O → List O) (kind : O → T) (target : T)
    (k : ℕ) {left right : O → V} {t : V} {rs path : List O}
    (h : PairedPivotPath children kind target k left right t rs path) :
    ∀ o ∈ path,
      Event.enter o ∈ (scannerVisits children left k t rs).1 ∨
        Event.enter o ∈ (scannerVisits children right k t rs).1 := by
  induction k generalizing left right t rs path with
  | zero => cases h
  | succ k ih =>
    cases path with
    | nil => cases h
    | cons u path =>
      rcases h with ⟨_,_,_,hr,_,_,hBranch⟩
      intro o ho
      rcases List.mem_cons.mp ho with rfl | hTail
      · exact Or.inr (hr.subset List.mem_cons_self)
      · rcases hBranch with ⟨_,rfl⟩ | ⟨_,hAgree,hl,hInner⟩
        · cases hTail
        · rcases ih hInner o hTail with hR | hL
          · exact Or.inr (hr.subset (List.mem_cons_of_mem _ hR))
          · exact Or.inl (hl.subset (List.mem_cons_of_mem _ (hAgree.symm ▸ hL)))

theorem scanner_entry_is_timed_invoke (P : Presentation O C g os)
    (k : ℕ) (J : MixedJob O C V) {o : O}
    (h : Event.enter o ∈ (scannerVisits (P.catalog ∘ P.next) J.get k J.cutoff
      (P.catalog J.root)).1) :
    ∃ c, Action.invoke c o ∈ mixedJobTrace P k J := by
  have he := congrArg Prod.fst (timed_forget J.get P.catalog P.next k J.root J.cutoff)
  change ((mixedJobTrace P k J).map forgetCaller) = _ at he
  rw [← he] at h
  obtain ⟨q,hq,hr⟩ := List.mem_map.mp h
  cases q with
  | read c p => cases hr
  | invoke c p =>
    change Event.enter p = Event.enter o at hr
    cases hr
    exact ⟨c,hq⟩

theorem pairedPivotPath_invoked_in_mixed_trace (P : Presentation O C g os)
    (k : ℕ) (Js : List (MixedJob O C V)) (left right : O → V) (c : C) (t : V)
    (hL : MixedJob.mk left c t ∈ Js) (hR : MixedJob.mk right c t ∈ Js)
    (target : Offer) (path : List O)
    (hP : PairedPivotPath (P.catalog ∘ P.next) P.kind target k left right t (P.catalog c) path) :
    ∀ o ∈ path, ∃ caller, Action.invoke caller o ∈ mixedTrace P k Js := by
  intro o ho
  rcases pairedPivotPath_entered_either _ _ target k hP o ho with hr | hr
  · obtain ⟨c',hc'⟩ := scanner_entry_is_timed_invoke P k ⟨left,c,t⟩ hr
    exact ⟨c',(mixed_job_trace_sublist P k Js _ hL).subset hc'⟩
  · obtain ⟨c',hc'⟩ := scanner_entry_is_timed_invoke P k ⟨right,c,t⟩ hr
    exact ⟨c',(mixed_job_trace_sublist P k Js _ hR).subset hc'⟩

/-- The actual stopped host counts may charge the support of every
kept pivotal branch as a subgraph of the one combined witness log. -/
theorem pairedPivotPath_enrolled_in_mixed_trace (P : Presentation O C g os)
    (k : ℕ) (Js : List (MixedJob O C V)) (left right : O → V) (c : C) (t : V)
    (hL : MixedJob.mk left c t ∈ Js) (hR : MixedJob.mk right c t ∈ Js)
    (target : Offer) (path : List O)
    (hP : PairedPivotPath (P.catalog ∘ P.next) P.kind target k left right t (P.catalog c) path)
    (seen : Finset ℕ) (hSeen : ∀ J ∈ Js, coversFocus seen (P.data J.root).focus)
    (hHost : ∀ T ∈ os, faceEdges T ⊆ g.toFinset)
    (hCanon : ∀ e ∈ g.toFinset, e.1 < e.2) (seed : Finset Edge)
    (hSeed : seed ⊆ within seen g.toFinset)
    (hEnabled : ∀ T ∈ os, enabled seed T = true) :
    let hCh := mixedTrace_chronology P k Js seen hSeen
    let L := hCh.birthLog P hHost hCanon hSeed
    ∀ o ∈ path, L.asEnrollment.admitted (P.kind o) := by
  dsimp only
  let hCh := mixedTrace_chronology P k Js seen hSeen
  let L := hCh.birthLog P hHost hCanon hSeed
  intro o ho
  obtain ⟨caller,hc⟩ := pairedPivotPath_invoked_in_mixed_trace P k Js left right c t
    hL hR target path hP o ho
  have hC := hCh.invoked_face_known P hc
  have hT := (P.sound caller o hC.1).1
  have hE : L.enrolled = advance P seen (mixedTrace P k Js) :=
    hCh.birthLog_enrolled P hHost hCanon hSeed
  exact ⟨L.known_face_registered _ (hHost _ hT) (hE.symm ▸ hC.2),hEnabled _ hT⟩

end
end JSP960.TrueFourCycle

