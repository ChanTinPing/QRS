module

-- UNVERIFIED recovery draft: awaiting sole-compiler replay.
public import TrueFourCycleOpenWedgeFirstExtraRealSpokes
public import TrueFourCycleOpenWedgeFirstExtraFrame
public import TrueFourCycleNativeActualFirstExtraFrame
public import TrueFourCycleNativeLateGenuineActualPaths
@[expose] public section

/-! Reach the physical frame theorem from the literal six scans on the
original two arrays. The frame is drawn from their shared completed
chronological birth log, not produced by changing the clock law. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

set_option maxHeartbeats 19000000 in
theorem genuine_two_active_nonzero_six_open_wedge_real_spokes
    (hinit : ∀ T∈os,Eligible g T) (T : Offer) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (pivot : OfferType os) (d : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (qtag : Fin 3→SeedTag (faceEdges T)) (hTag : ∀ j : Fin 3, j≠0 → qtag 0≠qtag j)
    (hFoc : ∀ j,(physicalCall (r j)).focus={(qtag j).val}) :
    let P := actualPresentation Root g os B hinit
    let s := sixGroupedPhysicalStages phys pivot r t
    let y := x∘scopedReplayClockPhysical ban
    let Js := s.map (fromScopedStage (faceEdges T) ban y)
    ∀ hJ : ∀ J∈Js,coversFocus (faceVerts T) (P.data J.root).focus,
    let L := (mixedTrace_chronology P d Js (faceVerts T) hJ).birthLog P hHost hCanon hSeed
    signedSixReadout ((scopedCatalogueAnswerHistory catalog (faceEdges T) ban d s).run y).2≠0 →
    L.extra.card≤1 →
    NativeActualRealSpokeFirstExtraFrame L T os.toFinset := by
  classical
  intro P s y Js hJ L hn hSmall
  obtain ⟨hA,j,hj,hB⟩ := genuine_nonzero_six_pullback_has_two_actual_marked_paths hinit
    (faceEdges T) ban phys pivot d r t x hn
  obtain ⟨l₁,r₁,p₁,_,_,hPath₁,hPay₁⟩ :=
    hA.enrolled P d pivot.val Js (r 0) (t 0) (faceVerts T)
      hJ hHost hCanon (faceEdges T) hSeed hEnabled
  obtain ⟨l₂,r₂,p₂,_,_,hPath₂,hPay₂⟩ :=
    hB.enrolled P d pivot.val Js (r j) (t j) (faceVerts T)
      hJ hHost hCanon (faceEdges T) hSeed hEnabled
  let E : ActualTwoSeedPivot (V:=ℝ) P L os.toFinset (qtag 0) (qtag j) pivot.val :=
    { k₁ := d, k₂ := d, left₁ := l₁, right₁ := r₁, left₂ := l₂, right₂ := r₂
      t₁ := t 0, t₂ := t j, c₁ := r 0, c₂ := r j, p₁ := p₁, p₂ := p₂
      distinct := hTag j hj
      root₁ := hFoc 0, root₂ := hFoc j, path₁ := hPath₁, path₂ := hPath₂
      admits := fun o ho=>⟨o.2.prop,(List.mem_append.mp ho).elim (hPay₁ o) (hPay₂ o)⟩ }
  exact E.native_open_wedge_first_extra_real_spokes rfl rfl hSmall
    (actual_birth_face_pool_membership P hHost (mixedTrace_chronology P d Js (faceVerts T) hJ) hCanon hSeed)

end
end JSP960.TrueFourCycle

