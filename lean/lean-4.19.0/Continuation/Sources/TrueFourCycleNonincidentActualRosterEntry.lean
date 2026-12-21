module

public import TrueFourCycleBackwardPivotInvocation
public import TrueFourCycleOneSupportedCutoffWord
public import TrueFourCycleNativeTerminalLowPairMass
public import BookJointSurvivalEarlierBlock
public import TrueFourCycleSuccessfulTraceSubset
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Visits
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_edge_cutoff_tapes_enter_the_pivot
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (B k : ℕ) (s : ℝ)
    (hRaw : ∀ b : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r b) k)
    (e : HostEdge g)
    (he : nativeCutoffDiscrepant label i r s e) :
    let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B) => o.2.val
    ∃ b : Bool,(label i).val∈invocationCode stamp ((timed
      (twoRawForwardGetter (label i).val r b) catalog nextCall k (nativeTerminalRoot B e) s).1) := by
  intro stamp
  let P := actualPresentation Unit g os B hinit
  let get (b : Bool) := nativeForwardPriority label i r b ∘ P.kind
  let c := nativeTerminalRoot (os:=os) B e
  obtain ⟨side,path,hP⟩ := native_edge_at_cutoff_has_alternating_path hinit hg ho label i r hr B k s hRaw e he
  obtain ⟨_,_,_,o,ho,hEnd⟩ := paired_path_drop_pivot_order (P.catalog ∘ P.next) P.kind (label i).val k
    (get side) (get (!side)) s (P.catalog c) path hP
  have hO : o∈path := hEnd.symm ▸ List.mem_append_right _ List.mem_cons_self
  have hOut := paired_path_invoked_somewhere (P.catalog ∘ P.next) P.kind (label i).val k
    (get side) (get (!side)) s (P.catalog c) path hP o hO
  have hInc (b : Bool) (h : Event.enter o∈(scannerVisits (P.catalog ∘ P.next) (get b)
      k s (P.catalog c)).1) :
      (label i).val∈invocationCode stamp (timed (twoRawForwardGetter (label i).val r b)
        catalog nextCall k (nativeTerminalRoot B e) s).1 := by
    rw [nativeForwardGetter_priority label i r b]
    obtain ⟨a,ha⟩ := timed_has_invoke_of_entered (get b) P.catalog P.next k c s o h
    exact List.mem_map.mpr ⟨(a,o),mem_invocations_iff.mpr ha,ho⟩
  exact hOut.elim (fun h => ⟨side,hInc side h⟩) (fun h => ⟨!side,hInc (!side) h⟩)


/-- Literal physical cutoff changes feed the same canonical word fibers
as terminal changes. Full cutoff 2 is used only to recognize overflow,
not as a substitute for the cutoff-s discrepancy. -/
theorem actual_cutoff_discrepancy_enters_native_roster
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (hCanon : ∀ u∈g.toFinset,u.1<u.2)
    (label : Fin d≃OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (B k ξ : ℕ) (s : ℝ) (hs : s≤2)
    (hGate : nativeTerminalClockGate k r)
    (e f : HostEdge g) (hGood : f.val∉forwardBadPartner os.toFinset e.val)
    (hf : f.val∈faceEdges (label i).val)
    (hDiff : nativeCutoffDiscrepant label i r s e) :
    ξ+2≤nativeTerminalFourExtra hinit label i B k e f r ∨
      ∃ w, w.length≤k ∧ (∃ A : List Offer,w=A.map (Prod.mk .left)) ∧
        (e.val,f.val)∈forwardWordCharged (label i).val w ∧
        ∃ W : NativeForwardWord os label i w,∃ J∈forwardOmissionChoices w.length (38*ξ),
          r∈W.rosterEvent B hinit k (faceVerts (label i).val) ξ J := by
  classical
  by_cases hBig : ξ+2≤nativeTerminalFourExtra hinit label i B k e f r
  · exact Or.inl hBig
  · apply Or.inr
    obtain ⟨hI,hU,hRaw⟩ := hGate
    have hR (b : Bool) : ¬rawOfferWalkWithin os.toFinset
        (nativeForwardPriority label i r b) k := by
      rw [native_forward_raw_selected]
      exact hRaw _
    obtain ⟨w,hLen,hLeft,hCharge,W,hAct,hSort,hSupport⟩ :=
      one_native_cutoff_difference_has_supported_paid_word hinit hg ho label i r hI B k s hR e f hDiff hf
    let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B)=>o.2.val
    let liftTrace (v : HostEdge g) (b : Bool) :=
      invocationCode_mem_mono stamp
        (timed_lower_prefix (twoRawForwardGetter (label i).val r b) catalog nextCall
          k (nativeTerminalRoot B v) s 2 hs).subset
    obtain ⟨b,hPivot⟩ := native_edge_cutoff_tapes_enter_the_pivot hinit hg ho label i r hI B k s hR e hDiff
    have hNe : e.val≠f.val := fun h =>
      hGood ((forwardBadPartner_mem _ _ _).mpr (Or.inl h.symm))
    have hS := separated_terminal_seen_ge_three e f hCanon hNe
    have hLe := supported_paid_word_extra_le_four_terminal hinit label i r B k e f hGood
      hCanon hS w W hCharge ⟨b,liftTrace e b hPivot⟩ (by
        intro _ _ j
        obtain ⟨v,hv,hM,hRun⟩ := hSupport j
        exact ⟨v,hv,liftTrace v _ hM,hRun.trans (liftTrace v _)⟩)
    change (W.extras B hinit k (faceVerts (label i).val) r).card+1 ≤
      nativeTerminalFourExtra hinit label i B k e f r at hLe
    have hEvent : r∈W.event B hinit k (faceVerts (label i).val) ξ :=
      ⟨hI,hU,hR,hSort,hAct,by omega⟩
    have hSeed := NativeForwardWord.actual_forward_seed_is_inside (label:=label) (i:=i) hinit
    obtain ⟨J,hJ,hRoster⟩ : ∃ J∈forwardOmissionChoices w.length (38*ξ),
        r∈W.rosterEvent B hinit k (faceVerts (label i).val) ξ J := by
      simpa only [Set.mem_iUnion,exists_prop] using
        W.event_is_roster_cover B hinit hg ho k (faceVerts (label i).val) ξ hCanon hSeed hEvent
    exact ⟨w,hLen,hLeft,hCharge,W,J,hJ,hRoster⟩

end
end JSP960.TrueFourCycle
