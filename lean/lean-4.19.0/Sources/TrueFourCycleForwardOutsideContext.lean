module

public import TrueFourCycleForwardNativeRoot
public import BookJointSurvivalBlockContext
@[expose] public section

/-! Chronological certification for forward jobs: their artificial write
parent is already on the retained scaffold, not necessarily a seed.
Every actual private probe's positive child is registered in the same
completed graph; outside ownership propagates to eager-only reads too. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
noncomputable section
variable {O C : Type*} {g : Graph} {os : List Offer}

theorem forward_compilation_causal (P : Presentation O C g os) (k : ℕ)
    (jobs : List (ForwardPaidJob O C)) (s : Ready C O)
    (hRoots : ∀ J∈jobs,J.caller∈s.1) :
    Causal P.next s (forwardPaidCompilation P k jobs) := by
  induction jobs generalizing s with
  | nil => exact .nil _
  | cons J jobs ih =>
    have hr := hRoots J List.mem_cons_self
    have hBlock : Causal P.next s (forwardPaidBlock P k J) := by
      apply Causal.cons (e:=Action.read J.caller J.offer) hr
      apply Causal.cons (e:=Action.invoke J.caller J.offer)
        (Set.mem_insert _ _)
      exact timed_causal _ _ _ _ _ _ _ (Set.mem_insert _ _)
    exact hBlock.append (ih _ (fun U hU =>
      (memory_extends P.next s (forwardPaidBlock P k J)).1
        (hRoots U (List.mem_cons_of_mem _ hU))))

theorem forward_completed_outside_context
    (P : Presentation O C g os) (k : ℕ)
    (jobs : List (ForwardPaidJob O C))
    (hHost : ∀ T∈os,faceEdges T⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1 < e.2)
    (seen : Finset ℕ) (seed : Finset Edge) (hSeed : seed⊆within seen g.toFinset)
    (hReady : ForwardJobsReady P seen jobs)
    (hEnabled : ∀ T∈os,enabled seed T=true)
    (offers : Finset Offer) (hOffer : ∀ T∈os,T∈offers)
    (marks : Finset Edge) :
    let full := forwardPaidCompilation P k jobs
    let hFull := forward_paid_compilation_chronology P k seen jobs hReady
    let L := hFull.birthLog P hHost hCanon hSeed
    let core := L.asResourceForest.retain marks
    L.repairMarks offers⊆marks →
    (∀ J∈jobs,(P.data J.caller).focus⊆core) →
    ∀ J∈jobs,
      let xs := (timed J.get P.catalog P.next k (P.next J.offer) (J.get J.offer)).1
      xs⊆full ∧
      (∀ c o,Action.invoke c o∈xs → P.kind o∈offers ∧ L.asEnrollment.admitted (P.kind o)) ∧
      (∀ c o,Action.read c o∈xs → outsideCanonical P L core c) ∧
      (∀ c o,Action.invoke c o∈xs → outsideCanonical P L core c) := by
  intro full hFull L core hMark hRoots J hJ xs
  let roots : Set C := {c | ∃ U∈jobs, U.caller=c}
  have hc : Causal P.next (roots,∅) full :=
    forward_compilation_causal P k jobs _ (fun U hU => ⟨U,hU,rfl⟩)
  have hAd (c : C) (o : O) (ho : Action.invoke c o∈full) :
      P.kind o∈offers ∧ L.asEnrollment.admitted (P.kind o) := by
    have hK := hFull.invoked_face_known P ho
    have hO := (P.sound c o hK.1).1
    have hEn := hFull.birthLog_enrolled P hHost hCanon hSeed
    exact ⟨hOffer _ hO,L.known_face_registered _ (hHost _ hO) (hEn.symm ▸ hK.2),hEnabled _ hO⟩
  have hStart : ReadyGood (O:=O) (outsideCanonical P L core) (roots,∅) := by
    refine ⟨?_,by simp⟩
    intro c hc e he _ _ hOff
    change c∈roots at hc
    obtain ⟨U,hU,rfl⟩ := hc
    exact (hOff (hRoots U hU he)).elim
  have hMarkCore := L.repairMarks_in_larger_core offers marks hMark
  have hOrient := hc.good_callers hStart (fun c o ho hC => by
    obtain ⟨u,v,he⟩ := List.append_of_mem ho
    have hCat := ((he ▸ hFull : Chronology P seen (u++Action.invoke c o::v)).at_invoke P).1
    exact outsideCanonical_step P L offers core hMarkCore
      (L.asResourceForest.retain_closed marks) hCat (hAd c o ho).1 (hAd c o ho).2 hC)
  have hSub : xs⊆full := by
    intro a ha
    apply List.mem_flatMap.mpr
    exact ⟨J,hJ,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)⟩
  exact ⟨hSub,fun c o ho => hAd c o (hSub ho),
    fun c o ho => hOrient.1 c o (hSub ho),fun c o ho => hOrient.2 c o (hSub ho)⟩

end
end JSP960.TrueFourCycle
