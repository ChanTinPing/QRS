module

public import TrueFourCycleDirectThreeCleanWindow
public import TrueFourCycleNonincidentNativePhysicalScan
public import BookJointSurvivalRawSupportBound
public import BookJointSurvivalChronologicalScan
public import BookSingleSurvivalRealRankBridge
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Replay
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.ChronologicalScan
open JSP960.BookSingleSurvival.RealRankBridge
open JSP960.BookPrivateCavity MeasureTheory Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

/-- Exact cutoff semantics of the true raw all-off tape. Depth k is
paid by raw exhaustion, not by the cardinality of the suffix roster. -/
theorem direct_raw_root_eq_actual_cutoff
    {Root : Type*} {g : Graph} {os : List Offer} {L : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (hN : os.Nodup)
    (x : OfferType os→ℝ) (hx : Function.Injective x) (hUnit : ∀ a,x a≤1)
    (k : ℕ) (r : Root) (e : HostEdge g) (s : ℝ)
    (hTie : ∀ a,x a≠s)
    (hRaw : ¬rawOfferWalkWithin os.toFinset (forwardNamedPrio x) k) :
    ((callScan (rootCall (os:=os) (L:=L) r {e}) k s).run (x ∘ Prod.snd)).2=true ↔
    e.val∈(scan g (openedOrder os (forwardNamedPrio x) s)).1 := by
  classical
  let p := forwardNamedPrio x
  let ord := openedOrder os p 1
  have hI : Set.InjOn p {T | T∈os} := by
    intro A hA B hB he
    have hA' : A∈os.toFinset := List.mem_toFinset.mpr hA
    have hB' : B∈os.toFinset := List.mem_toFinset.mpr hB
    simp only [p,forwardNamedPrio,hA',hB',dite_eq_left] at he
    exact congrArg Subtype.val (hx he)
  have hOrd : ∀ T,T∈os ↔ T∈ord := by
    intro T
    rw [mem_openedOrder]
    refine ⟨fun hT=>⟨hT,?_⟩,fun hT=>hT.1⟩
    exact (forwardNamedPrio_on_type x ⟨T,List.mem_toFinset.mpr hT⟩).trans_le
      (hUnit ⟨T,List.mem_toFinset.mpr hT⟩)
  have hEq : ord.toFinset=os.toFinset := by ext T; simpa only [List.mem_toFinset] using (hOrd T).symm
  let P := reordered (actualPresentation Root g os L hinit) hOrd
  let c := rootCall (os:=os) (L:=L) r {e}
  have hr : ¬rawOfferWalkWithin ord.toFinset p k := by simpa only [hEq,p] using hRaw
  have hDepth := genuine_rawReach_excluded_by_offer_cap P p k c s hr
  have hExact := timed_actual_of_exhaustion P hg p (openedOrder_sorted hN p hI 1) k c s hDepth
    (by intro T hT; simp [P,reordered,actualPresentation,c,physicalCall,rootCall] at hT)
  have hGetter : p ∘ P.kind=x ∘ Prod.snd := by
    funext a
    exact forwardNamedPrio_on_type x a.2
  have hCut : prior p s ord=openedOrder os p s := by
    apply strict_prior_eq_physical_masked_order ord os p p s
      (openedOrder_nodup hN p 1) hN (openedOrder_sorted hN p hI 1) hI
      (fun _ _=>rfl)
    intro T
    rw [←hOrd T]
    refine ⟨fun h=>⟨h.1,h.2.le⟩,fun h=>⟨h.1,lt_of_le_of_ne h.2 ?_⟩⟩
    let a : OfferType os := ⟨T, List.mem_toFinset.mpr h.1⟩
    change forwardNamedPrio x a.val ≠ s
    rw [forwardNamedPrio_on_type]
    exact hTie a
  have hFocus : (P.data c).focus=({e.val}:Finset Edge) := by
    simp [P,reordered,actualPresentation,c,physicalCall,physicalFocus,rootCall]
  rw [hGetter] at hExact
  change (timed (x ∘ Prod.snd) catalog nextCall k c s).2=true ↔ _ at hExact
  unfold ChronologicalScan.focusAlive ChronologicalScan.untouched at hExact
  rw [hFocus,hCut] at hExact
  have hReader : (timed (x ∘ Prod.snd) catalog nextCall k c s).2 =
      ((callScan c k s).run (x ∘ Prod.snd)).2 :=
    congrArg Prod.snd (timed_reads (x ∘ Prod.snd) catalog nextCall k c s)
  rw [hReader] at hExact
  simpa [c, p] using hExact

end
end JSP960.TrueFourCycle
