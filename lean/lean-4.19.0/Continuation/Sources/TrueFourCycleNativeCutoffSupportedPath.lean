module

public import TrueFourCycleBackwardPathChronology
public import TrueFourCycleNativeTerminalSupport
@[expose] public section

/-! Backward path at arbitrary strict cutoff on the physical clock tape. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookSingleSurvival.Visits
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

set_option maxHeartbeats 1650000 in
theorem native_edge_at_cutoff_has_alternating_path
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (B k : ℕ) (s : ℝ)
    (hRaw : ∀ b : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r b) k)
    (e : HostEdge g) :
    let lab := fun j => (label j).val
    let x := nativeForwardClock label r
    let L := c4PhaseOrder lab (hybrid x d)
    let R := c4PhaseOrder lab (hybrid (pointSwap i x) d)
    let P := actualPresentation Unit g os B hinit
    let get := fun b => nativeForwardPriority label i r b ∘ P.kind
    let root := nativeTerminalRoot (os:=os) B e
    let A := ChronologicalScan.prior (nativeForwardPriority label i r false) s L
    let Z := ChronologicalScan.prior (nativeForwardPriority label i r true) s R
    ((e.val∈(scan g A).1 ∧ e.val∉(scan g Z).1) ∨ (e.val∈(scan g Z).1 ∧ e.val∉(scan g A).1)) →
    ∃ side : Bool,∃ path,PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
      k (get side) (get (!side)) s (P.catalog root) path := by
  classical
  intro lab x L R P get root A Z hDiff
  let p := fun b => nativeForwardPriority label i r b
  obtain ⟨hOL,hOR,hSL,hSR⟩ := nativeForward_sorted_phases label ho i r hr
  have hF (b : Bool) (ord : List Offer) :
      ChronologicalScan.focusAlive g ord (p b) (P.data root).focus s ↔
      e.val∈(scan g (ChronologicalScan.prior (p b) s ord)).1 := by
    unfold ChronologicalScan.focusAlive ChronologicalScan.untouched
    change (∀ f∈(physicalCall root).focus,f∈(scan g (ChronologicalScan.prior (p b) s ord)).1) ↔ _
    rw [nativeTerminalRoot_focus]
    simp
  have hSame (T : Offer) (hT : T≠(label i).val) : p false T=p true T := by
    by_cases h : T∈os.toFinset
    · let U : OfferType os := ⟨T,h⟩
      change nativeForwardPriority label i r false U.val=nativeForwardPriority label i r true U.val
      rw [nativeForwardPriority_atom,nativeForwardPriority_atom]
      have hu : U.val≠(label i).val := hT
      simp [hu]
    · simp [p,nativeForwardPriority,forwardNamedPrio,h]
  have hDepth (b : Bool) := genuine_rawReach_excluded_by_offer_cap P (p b) k root s (hRaw b)
  rcases hDiff with ⟨hA,hB⟩|⟨hA,hB⟩
  · obtain ⟨path,hP⟩ := physical_paired_pivot P hg (p false) (p true) (label i).val hSame
      L R hOL hOR hSL hSR k root s rfl (hDepth false) (hDepth true)
      ((hF false L).mpr hA) ((hF true R).not.mpr hB)
    exact ⟨false,path,hP⟩
  · obtain ⟨path,hP⟩ := physical_paired_pivot P hg (p true) (p false) (label i).val
      (fun T h => (hSame T h).symm) R L hOR hOL hSR hSL k root s rfl (hDepth true) (hDepth false)
      ((hF true R).mpr hA) ((hF false L).not.mpr hB)
    exact ⟨true,path,hP⟩

set_option maxHeartbeats 2300000 in
theorem native_path_at_cutoff_nonpivot_support
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (B k : ℕ) (s : ℝ)
    (hRaw : ∀ b : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r b) k)
    (e : HostEdge g) (side : Bool) (path : List (Address Unit g os B))
    (hPath :
      let P := actualPresentation Unit g os B hinit
      let get := fun b => nativeForwardPriority label i r b ∘ P.kind
      PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
        k (get side) (get (!side)) s (catalog (nativeTerminalRoot B e)) path)
    (a : Address Unit g os B) (ha : a∈path) (hAway : a.2.val≠(label i).val) :
    let lab := fun j => (label j).val
    let x := nativeForwardClock label r
    let R := twoClockOrder i x
    let stamp := fun (_ : Call Unit g os B) (o : Address Unit g os B) => o.2.val
    let b := nativeActualAcceptWorld g label i r a.2
    let get := twoRawForwardGetter (g:=g) (B:=B) (Root:=Unit) (label i).val r b
    (∃ q∈activeTaggedDeleteTrace (trueFlaggedMark lab i) (g.toFinset,g.toFinset) R,lab q.1=a.2.val) ∧
    a.2.val∈invocationCode stamp (timed get catalog nextCall k (nativeTerminalRoot B e) s).1 ∧
    ∀ dst : Call Unit g os B,∀ pivot : Edge,
      (physicalCall dst).focus=faceEdges a.2.val\{pivot} →
      (physicalCall dst).parent=some a.2.val →
      (timed get catalog nextCall k dst (r (a.2,false))).2=true ∧
      invocationCode stamp (timed get catalog nextCall k dst (r (a.2,false))).1⊆
        invocationCode stamp (timed get catalog nextCall k (nativeTerminalRoot B e) s).1 := by
  classical
  intro lab x R stamp b get
  let P := actualPresentation Unit g os B hinit
  let root := nativeTerminalRoot (os:=os) B e
  let priority (b : Bool) := nativeForwardPriority label i r b
  let get' (b : Bool) := priority b ∘ P.kind
  let getTyped (b : Bool) (T : OfferType os) := r (T,b && decide (T.val=(label i).val))
  have hEqG (b : Bool) : get' b=getTyped b ∘ Prod.snd := by
    funext a
    exact nativeForwardPriority_atom label i r b a.2
  have hX (b : Bool) : Function.Injective (getTyped b) := fun _ _ h => congrArg Prod.fst (hr h)
  have hNo (b : Bool) : ¬RawReach (get' b) catalog nextCall k root s :=
    genuine_rawReach_excluded_by_offer_cap P (priority b) k root s (hRaw b)
  have hRecords := paired_path_ordinary_invoked_in_both_scans (P.catalog ∘ P.next) P.kind
    (label i).val k (get' side) (get' (!side)) s (P.catalog root) path hPath a ha hAway
  have hCalls (b : Bool) : ∃ c,Action.invoke c a∈(timed (get' b) catalog nextCall k root s).1 := by
    apply timed_has_invoke_of_entered
    cases side <;> cases b
    · exact hRecords.1
    · exact hRecords.2
    · exact hRecords.2
    · exact hRecords.1
  have hOpp := paired_path_ordinary_children_disagree_common_fuel P.catalog P.next P.kind
    (label i).val k k le_rfl (get' side) (get' (!side)) s root path
    (hNo side) (hNo (!side)) hPath a ha hAway
  have hDis : (timed (get' false) catalog nextCall k (nextCall a) (get' false a)).2≠
      (timed (get' true) catalog nextCall k (nextCall a) (get' true a)).2 := by
    cases side
    · exact hOpp.2
    · exact hOpp.2.symm
  let L := c4PhaseOrder lab (hybrid x d)
  let S := c4PhaseOrder lab (hybrid (pointSwap i x) d)
  obtain ⟨hOL,hOR,hSL,hSR⟩ := nativeForward_sorted_phases label ho i r hr
  have hData (b : Bool) (c : Call Unit g os B)
      (hc : Action.invoke c a∈(timed (get' b) catalog nextCall k root s).1) :
      a∈catalog c ∧ focusHasSingleContact c ∧ ∀ T : OfferType os,
        (physicalCall c).parent=some T.val → getTyped b a.2<getTyped b T := by
    rw [hEqG] at hc
    exact actual_invocation_caller_data hinit (getTyped b) k root s
      (just_one_focus_has_single_contact root e.val (nativeTerminalRoot_focus B e))
      (fun _ h => by change none=some _ at h; cases h) c a hc
  have hAccept (b : Bool) (order : List Offer) (hO : order.Perm os)
      (hs : order.Pairwise (fun U T => priority b U<priority b T)) :
      accepted g order a.2.val ↔ (timed (get' b) catalog nextCall k (nextCall a) (get' b a)).2=true := by
    let Q : Presentation (Address Unit g os B) (Call Unit g os B) g order :=
      { P with
        sound := fun c o h => ⟨hO.symm.mem_iff.mp (P.sound c o h).1,(P.sound c o h).2⟩
        complete := fun c T h => P.complete c T (hO.mem_iff.mp h) }
    obtain ⟨c,hc⟩ := hCalls b
    have hdat := hData b c hc
    apply chronological_acceptance_iff_child_of_actual_invoke Q hg (priority b) hs k root s
      (hNo b) c a hdat.1 hc
    intro T ht
    change (c.parent.map Subtype.val)=some T at ht
    obtain ⟨U,hU,hV⟩ := Option.mem_map.mp (Option.mem_def.mpr ht)
    have hPU : (physicalCall c).parent=some U.val := by
      change c.parent.map Subtype.val=some U.val
      rw [Option.mem_def.mp hU]
      rfl
    have h := (hdat.2.2 U hPU).le
    change nativeForwardPriority label i r b a.2.val≤nativeForwardPriority label i r b T
    rw [←hV,nativeForwardPriority_atom label i r b a.2,nativeForwardPriority_atom label i r b U]
    exact h
  obtain ⟨pre,post,hSplit,hLeft,hRight,hWorld⟩ :=
    native_actual_mark_acceptance_matches_raw hg ho label i r hr a.2 hAway
  let q := (label.symm a.2,false)
  let mark := trueFlaggedMark lab i
  let G := (pre.map mark).foldl commonDeleteStep (g.toFinset,g.toFinset)
  have hAcceptL := (hAccept false L hOL hSL)
  have hAcceptR := (hAccept true S hOR hSR)
  have hMismatch : acceptLeft G.1 (mark q)≠acceptRight G.2 (mark q) := by
    intro hh
    apply hDis
    exact Bool.eq_iff_iff.mpr (hAcceptL.symm.trans (hLeft.symm.trans
      ((congrArg (·=true) hh).to_iff.trans (hRight.trans hAcceptR))))
  have hWin : (timed (get' b) catalog nextCall k (nextCall a) (get' b a)).2=true := by
    have hW : b=(!(acceptLeft G.1 (mark q))) := hWorld
    rw [hW]
    cases hL : acceptLeft G.1 (mark q)
    · rw [Bool.not_false]
      exact hAcceptR.mp (hRight.mp (Bool.eq_true_of_not_eq_false (fun h => hMismatch (hL.trans h.symm))))
    · exact hAcceptL.mp (hLeft.mp hL)
  have hGetterWorld : get=get' b := nativeForwardGetter_priority label i r b
  refine ⟨⟨q,?_,congrArg Subtype.val (label.apply_symm_apply a.2)⟩,?_,?_⟩
  · rw [show R=pre++q::post from hSplit]
    exact active_tagged_of_exact_split mark (g.toFinset,g.toFinset) pre post q hMismatch
  · obtain ⟨c,hc⟩ := hCalls b
    rw [hGetterWorld]
    exact List.mem_map.mpr ⟨(c,a),mem_invocations_iff.mpr hc,rfl⟩
  · intro dst pivot hDst hParent
    obtain ⟨c,hc⟩ := hCalls b
    have hD := hData b c hc
    have hInv := hc
    rw [hEqG] at hInv hWin
    have hAwayLabel : a.2 ≠ label i := fun h => hAway (congrArg Subtype.val h)
    have hClock : getTyped b a.2=r (a.2,false) := by simp [getTyped,hAwayLabel]
    have hGetter : get=getTyped b ∘ Prod.snd := rfl
    have h := forward_paid_pair_support_inside_actual_terminal_scan hinit (getTyped b) (hX b)
      k root s (by rw [←hEqG b]; exact hNo b) c a hD.1 hInv dst pivot hDst hParent hD.2.1
      (fun T ht => (hD.2.2 T ht).le) hWin
    rwa [hGetter,←hClock]


end
end JSP960.TrueFourCycle
