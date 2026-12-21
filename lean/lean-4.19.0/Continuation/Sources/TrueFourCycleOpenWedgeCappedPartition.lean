module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeForwardOwner
public import TrueFourCycleOpenWedgeGenuineSpokes
public import TrueFourCycleNativeMarkedCoreOwner
public import TrueFourCycleOpenWedgeOwnerCap
public import TrueFourCycleNativeOwnedCoreRoster
@[expose] public section

/-! Genuine signed low-extra readout, partitioned by oriented open
cores. The first cut is on the same physical six-stage history. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline PhysicalInvocation
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped BigOperators List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
local instance : DecidableEq OpenWedgeChartCore := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

def nativeOpenWedgeOwnerRoster (n q : ℕ) : Finset OpenWedgeChartCore :=
  (Finset.range (2*q+1)).biUnion fun L=>
    (nativeBoundedConeWords n L).image (OpenWedgeChartCore.mk L)

theorem native_open_wedge_owner_mem {n q : ℕ} {F : OpenWedgeChartCore}
    (hL : F.len≤2*q) (hV : ∀ j,F.path j<n) :
    F∈nativeOpenWedgeOwnerRoster n q := by
  rcases F with ⟨L,xs⟩
  unfold nativeOpenWedgeOwnerRoster
  exact Finset.mem_biUnion.mpr ⟨L,Finset.mem_range.mpr (Nat.lt_succ_of_le hL),
    Finset.mem_image.mpr ⟨xs,native_bounded_cone_word_mem n L xs hV,rfl⟩⟩

set_option maxHeartbeats 21000000 in
theorem genuine_open_wedge_capped_fiber_partition
    (hinit : ∀ U∈os,Eligible g U)
    (T : Offer) (v r s : ℕ) (hvR : v≠r) (hvS : v≠s) (hrS : r≠s)
    (hT : faceVerts T={v,r,s})
    (hNo : ∀ W∈os,edge r s∉faceEdges W)
    (ban : Finset Offer) (phys : OfferType os≃Fin m) (q n : ℕ) (hB : 0<B) (hQ : q≤B)
    (roots : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hPool : ∀ U : Offer,faceEdges U⊆g.toFinset→edge r s∉faceEdges U→U∈os)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (tag : Fin 3→SeedTag (faceEdges T)) (hTag : ∀ j : Fin 3,j≠0→tag 0≠tag j)
    (hFoc : ∀ j,(physicalCall (roots j)).focus={(tag j).val})
    (hScope : ∀ j,coversFocus (faceVerts T) (physicalCall (roots j)).focus)
    (e : Fin 3→HostEdge g) (rtag : Fin 3→Root) (hR : ∀ j,roots j=rootCall (rtag j) {e j})
    (he₀ : (e 0).val=edge v r) (he₁ : (e 1).val=edge v s) (he₂ : (e 2).val=edge r s)
    (x : RealKeys os Bool→ℝ) :
    let P := actualPresentation Root g os B hinit
    let S (pivot : OfferType os) := sixGroupedPhysicalStages phys pivot roots t
    let y := x∘scopedReplayClockPhysical ban
    let Js (pivot : OfferType os) := (S pivot).map (fromScopedStage (faceEdges T) ban y)
    let trace (pivot : OfferType os) := mixedTrace P q (Js pivot)
    let mark (pivot : OfferType os) :=
      signedSixReadout ((scopedCatalogueAnswerHistory catalog (faceEdges T) ban q (S pivot)).run y).2
    (∑ F∈nativeOpenWedgeOwnerRoster n q,∑ pivot : OfferType os,
      signedEventCut (OpenWedgeChartCore.owns T v (edge v r) (edge r s) P (trace pivot) F) (mark pivot)) =
      ∑ pivot : OfferType os,
        signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T) (trace pivot)).card≤1) (mark pivot) := by
  classical
  intro P S y Js trace mark
  have hJ (p : OfferType os) (J) (hJ : J∈Js p) :
      coversFocus (faceVerts T) (P.data J.root).focus := by
    unfold Js at hJ
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hJ
    unfold S sixGroupedPhysicalStages at ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hScope (sixSelectorRoot i)
  have hCh (p : OfferType os) : Chronology P (faceVerts T) (trace p) :=
    mixedTrace_chronology P q (Js p) (faceVerts T) (hJ p)
  refine signed_core_partition_exact_on_trace
    (Finset.univ : Finset (OfferType os)) (nativeOpenWedgeOwnerRoster n q)
    (fun p (_ : Unit)=>mark p)
    (fun p _=>((extraSnapshot P (faceEdges T) (faceVerts T) (trace p)).card≤1))
    (fun F p _=>OpenWedgeChartCore.owns T v (edge v r) (edge r s) P (trace p) F)
    ?_ ?_ ?_ ()
  · intro p _ _ hm hSmall
    have h := (hCh p).extraSnapshot_eq P hHost hCanon hSeed
    rw [h] at hSmall
    have hFrame := genuine_two_active_nonzero_six_open_wedge_real_spokes
      hinit T ban phys p q roots t x hHost hCanon hSeed hEnabled tag hTag hFoc (hJ p) hm hSmall
    obtain ⟨F,hOwn⟩ := real_spoke_first_extra_frame_has_open_wedge_owner
      P hHost (hCh p) hCanon hSeed v r s hvR hvS hrS hT hNo hFrame
    have hLedger := literal_raw_six_ledger_is_scoped hinit (faceEdges T) ban phys p q roots t x
    have hRead := literal_raw_six_mark_is_scoped (faceEdges T) ban phys p q roots t x
    have hOwn' : OpenWedgeChartCore.owns T v (edge v r) (edge r s) P
        (mixedTrace P q (List.ofFn (trueRawSixJob phys p roots t x))) F := by
      rw [hLedger]
      exact hOwn
    have hm' : literalNativeRawSixMark phys p q roots t x≠0 := by
      rw [hRead]
      exact hm
    have hL := nonzero_raw_open_wedge_owner_has_capped_length hinit T v r s hNo hPool hCanon
      phys p q hB hQ roots t e rtag hR he₀ he₁ he₂ x F hOwn' hm'
    have hLabels := actual_induced_cone_vertices_bounded v F.path hBound hOwn.1.2.2.2.2.1
    exact ⟨F,native_open_wedge_owner_mem hL hLabels.2,hOwn⟩
  · intro p _ _ F _ _ hOwn
    obtain ⟨e,he,_⟩ := open_wedge_owner_hull P hHost (hCh p) hCanon hSeed hOwn
    rw [(hCh p).extraSnapshot_eq P hHost hCanon hSeed,he,Finset.card_singleton]
  · intro p _ _ F _ J _ _ hF hJ
    exact open_wedge_owner_unique P hHost (hCh p) hCanon hSeed hF hJ

end
end JSP960.TrueFourCycle
