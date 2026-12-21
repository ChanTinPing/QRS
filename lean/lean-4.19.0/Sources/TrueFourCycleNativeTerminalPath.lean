module

public import TrueFourCycleBackwardPathChronology
public import TrueFourCycleNativeActualAcceptance
@[expose] public section

/-! A particular final edge discrepancy has a backward alternating
pivotal path in the original two capped full scans, with exact
strict cutoff after every clock. The orientation records which
replica retains the edge. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.ChronologicalScan
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def nativeTerminalRoot {g : Graph} {os : List Offer} (B : ℕ) (e : HostEdge g) : Call Unit g os B :=
  rootCall () {e}

theorem nativeTerminalRoot_focus {g : Graph} {os : List Offer} (B : ℕ) (e : HostEdge g) :
    (physicalCall (nativeTerminalRoot (os:=os) B e)).focus={e.val} := by
  simp [nativeTerminalRoot,physicalCall,physicalFocus,rootCall]

theorem nativeForwardPriority_atom {d : ℕ} {os : List Offer}
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (b : Bool) (T : OfferType os) :
    nativeForwardPriority label i r b T.val = r (T,b && decide (T.val=(label i).val)) :=
  forwardNamedPrio_on_type _ _

set_option maxHeartbeats 1650000 in
theorem native_terminal_edge_has_alternating_path
    {g : Graph} {os : List Offer} {d : ℕ}
    (hinit : ∀ T∈os,Eligible g T) (hg : g.Nodup) (ho : os.Nodup)
    (label : Fin d ≃ OfferType os) (i : Fin d) (r : OfferType os×Bool→ℝ)
    (hr : Function.Injective r) (hUnit : ∀ T,r T≤1) (B k : ℕ)
    (hRaw : ∀ b : Bool,¬rawOfferWalkWithin os.toFinset (nativeForwardPriority label i r b) k)
    (e : HostEdge g) :
    let lab := fun j => (label j).val
    let x := nativeForwardClock label r
    let L := c4PhaseOrder lab (hybrid x d)
    let R := c4PhaseOrder lab (hybrid (pointSwap i x) d)
    let P := actualPresentation Unit g os B hinit
    let get := fun b => nativeForwardPriority label i r b ∘ P.kind
    let root := nativeTerminalRoot (os:=os) B e
    ((e.val∈(scan g L).1 ∧ e.val∉(scan g R).1) ∨ (e.val∈(scan g R).1 ∧ e.val∉(scan g L).1)) →
    ∃ side : Bool,∃ path,PairedPivotPath (P.catalog ∘ P.next) P.kind (label i).val
      k (get side) (get (!side)) (2:ℝ) (P.catalog root) path := by
  classical
  intro lab x L R P get root hDiff
  let p := fun b => nativeForwardPriority label i r b
  obtain ⟨hOL,hOR,hSL,hSR⟩ := nativeForward_sorted_phases label ho i r hr
  have hPrior (b : Bool) (ord : List Offer) (hO : ord.Perm os) :
      ChronologicalScan.prior (p b) (2:ℝ) ord=ord := by
    apply List.filter_eq_self.mpr
    intro T hT
    let U : OfferType os := ⟨T,List.mem_toFinset.mpr (hO.mem_iff.mp hT)⟩
    apply decide_eq_true
    change nativeForwardPriority label i r b U.val<(2:ℝ)
    rw [nativeForwardPriority_atom]
    exact (hUnit _).trans_lt (by norm_num)
  have hF (b : Bool) (ord : List Offer) (hO : ord.Perm os) :
      ChronologicalScan.focusAlive g ord (p b) (P.data root).focus (2:ℝ) ↔ e.val∈(scan g ord).1 := by
    unfold ChronologicalScan.focusAlive ChronologicalScan.untouched
    rw [hPrior b ord hO]
    change (∀ f∈(physicalCall root).focus,f∈(scan g ord).1) ↔ _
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
  have hDepth (b : Bool) := genuine_rawReach_excluded_by_offer_cap P (p b) k root (2:ℝ) (hRaw b)
  rcases hDiff with ⟨hA,hB⟩|⟨hA,hB⟩
  · obtain ⟨path,hP⟩ := physical_paired_pivot P hg (p false) (p true) (label i).val hSame
      L R hOL hOR hSL hSR k root (2:ℝ) rfl (hDepth false) (hDepth true)
      ((hF false L hOL).mpr hA) ((hF true R hOR).not.mpr hB)
    exact ⟨false,path,hP⟩
  · obtain ⟨path,hP⟩ := physical_paired_pivot P hg (p true) (p false) (label i).val
      (fun T h => (hSame T h).symm) R L hOR hOL hSR hSL k root (2:ℝ) rfl (hDepth true) (hDepth false)
      ((hF true R hOR).mpr hA) ((hF false L hOL).not.mpr hB)
    exact ⟨true,path,hP⟩

end
end JSP960.TrueFourCycle
