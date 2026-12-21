module

public import TrueFourCycleTimedChildSupport
@[expose] public section

/-! The two source fragments for a retargeted paid pair already live
in one actual terminal sweep. The preceding fragment is successful
because the selected child was genuinely invoked, not merely read. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1250000 in
theorem forward_paid_pair_support_inside_actual_terminal_scan
    {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}
    (hinit : ∀ T∈os,Eligible g T)
    (p : OfferType os→ℝ) (hp : Function.Injective p) (k : ℕ)
    (root : Call Root g os L) (t : ℝ)
    (hRaw : ¬RawReach (p ∘ Prod.snd) catalog nextCall k root t)
    (outer : Call Root g os L) (a : Address Root g os L) (hA : a∈catalog outer)
    (hAsk : Action.invoke outer a∈(timed (p ∘ Prod.snd) catalog nextCall k root t).1)
    (dst : Call Root g os L) (e : Edge)
    (hDst : (physicalCall dst).focus=faceEdges a.2.val\{e})
    (hParent : (physicalCall dst).parent=some a.2.val)
    (hOuterContact : focusHasSingleContact outer)
    (hOuterParent : ∀ T : OfferType os,(physicalCall outer).parent=some T.val → p a.2≤p T)
    (hChild : (timed (p ∘ Prod.snd) catalog nextCall k (nextCall a) (p a.2)).2=true) :
    let stamp := fun (_ : Call Root g os L) (o : Address Root g os L) => o.2.val
    let F := timed (p ∘ Prod.snd) catalog nextCall k dst (p a.2)
    F.2=true ∧ invocationCode stamp F.1⊆
      invocationCode stamp (timed (p ∘ Prod.snd) catalog nextCall k root t).1 := by
  intro stamp F
  let get : Address Root g os L→ℝ := p ∘ Prod.snd
  obtain ⟨j,hj,early,gap,late,hLocal,hPass,hTrace⟩ :=
    timed_preceding_block_and_local_raw_bound get catalog nextCall k root t hRaw hAsk
  have hStable := timed_agrees_above_raw_bound get catalog nextCall j k j outer (get a) hj le_rfl hLocal
  have hOuter : (timed get catalog nextCall k outer (get a)).2=true :=
    (congrArg Prod.snd hStable).trans hPass
  have hPre : (timed get catalog nextCall k outer (get a)).1⊆(timed get catalog nextCall k root t).1 := by
    rw [hStable,hTrace]
    intro b hb
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hb))
  have hChildSub := (timed_actual_invoked_child_common_fuel_support get catalog nextCall k root t
    hRaw outer a hAsk).2
  obtain ⟨hQ,hSub⟩ := forward_pair_supported_by_backward_successes hinit p hp k outer a hA dst e
    hDst hParent hOuterContact hOuterParent hOuter hChild
  refine ⟨hQ,?_⟩
  intro T hT
  rcases hSub T hT with hT|hT
  · exact invocationCode_mem_mono stamp hPre hT
  · exact invocationCode_mem_mono stamp hChildSub hT

end
end JSP960.TrueFourCycle
