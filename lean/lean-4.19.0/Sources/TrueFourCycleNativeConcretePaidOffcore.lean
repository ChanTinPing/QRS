module

public import TrueFourCycleNativeEffectiveCallerPorts
@[expose] public section

/-! Extract every ordinary effective positive branch of a fixed
priced pivotal trail as an actual trimmed two-spoke row, with its
physical parent and correct X/Y array. The retained terminal word
set may contain both active trails and any old repair markers. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open Set
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B : ℕ}

set_option maxHeartbeats 3500000 in
theorem effective_pivotal_trail_all_paid_offcore_rows_are_concrete
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (pivot : EffectiveScopedBase g os B ban)
    (depth k : ℕ) (hDepth : depth≤k+1)
    (l r : EffectiveScopedBase g os B ban→ℝ)
    (c : Call Root g os B) (t : ℝ)
    (hStart : ActualCorePort os.toFinset c) (hPort : EffectiveCallerPort seed ban c)
    (hCap : depth+c.history.back.length≤B)
    (L : List (Address Root g os B))
    (retained : HostEdge g→Set (List (OfferType (trimOffers os ban)))) :
    let P := actualPresentation Root g os B hinit
    let cat := logicalEffectiveCatalog (Root:=Root) (g:=g) (os:=os) (B:=B) ban
    let kind := logicalMarkerOf (Root:=Root) seed ban
    let left := l∘kind
    let right := r∘kind
    ¬RawReach left cat nextCall depth c t →
    ¬RawReach right cat nextCall depth c t →
    PairedPivotPath (cat∘nextCall) kind pivot depth left right t (cat c) L →
    (∀ m∈pivotalPaidSteps nextCall c left right t L,k+2+m.2.1.1.history.back.length≤B) →
    ∃ d a u v,CatalogReadAncestry P c d a (pivotalActions nextCall c L) ∧ kind a=pivot ∧
    pivotalLast nextCall c left right t L=some (d,a,u,v) ∧ v<u ∧
    ∀ m∈pivotalPaidSteps nextCall c left right t L,∀ (hoff : m.2.1.2.val∉ban),
      ∃ (tag e f : HostEdge g) (b : Bool),
        let replica := if b then l else r
        let row := logicalPrivateReroot ban tag (nextCall m.2.1)
        let arrival := trimmedPresentType ban m.2.1.2 hoff
        logicalSeedPort seed ban m.2.1=some tag ∧
        e≠f ∧ row.focus={e,f} ∧ row.parent=some arrival ∧
        e.val∈faceEdges arrival.val ∧ f.val∈faceEdges arrival.val ∧
        m.2.2.2=replica (kind m.2.1) ∧
        privateRowPass (retainedSideCatalog (retained tag) row) k m.2.2.2
          (effectivePrivateArray ban tag replica) := by
  intro P cat kind left right hL hR hPair hRoom
  have hSu : ∀ c,cat c⊆P.catalog c := logical_effective_catalog_subset_raw ban
  obtain ⟨d,a,u,v,hLast,hK,hV,hAnc,_,hPrices⟩ := paired_pivotal_trace_has_actual_prices P cat hSu
    kind pivot depth (k+1) hDepth left right t c L hL hR hPair
  refine ⟨d,a,u,v,hAnc,hK,hLast,hV,?_⟩
  intro m hm hoff
  have hAt := hPrices m hm
  obtain ⟨hCat,hGeom⟩ := hAnc.invoked_catalog_with_admissible_port hinit hStart _ _ hAt.1
  have hB := hRoom _ hm
  obtain ⟨tag,hTag⟩ := paired_effective_paid_steps_have_private_port hinit seed seen ban
    hAll hBan kind pivot depth left right t c hPort hCap L hPair m hm hoff
  obtain ⟨e,f,hNE,hF,hP,he,hf⟩ := ordinary_paired_child_keeps_parent_in_private_reroot hinit
    m.1 hGeom m.2.1 hCat (by omega) ban hoff tag
  rcases hAt.2.2.2.2.2 with hLeft|hRight
  · refine ⟨tag,e,f,true,hTag,hNE,hF,hP,he,hf,hAt.2.2.2.2.1,?_⟩
    exact effective_private_paid_side_row seed ban m.2.1 hoff tag hTag l k hB (retained tag)
      m.2.2.2 hAt.2.2.2.2.1.le hLeft.1
  · have hMark : m.2.2.2=right m.2.1 := hAt.2.2.2.2.1.trans hAt.2.2.2.1
    refine ⟨tag,e,f,false,hTag,hNE,hF,hP,he,hf,hMark,?_⟩
    exact effective_private_paid_side_row seed ban m.2.1 hoff tag hTag r k hB (retained tag)
      m.2.2.2 hMark.le hRight.2

end
end JSP960.TrueFourCycle

