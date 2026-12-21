module

public import TrueFourCycleNativeActualKnownTetraReplay
public import TrueFourCycleNativeLateGenuineActualFrame
public import TrueFourCycleNativeActualIndexedReplay
@[expose] public section

/-! Forward selection from a true marked readout to one physical
preplant on exactly the same six-job record. Shapes are the actual
indexed open cone, or a literal four-label K4, with no length-two
double booking. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

def ActualOwnedCleanIndexedCore (P : Presentation (Address Root g os B)
    (Call Root g os B) g os) (T : Offer)
    (full : CatalogTape Root g os B) : Prop :=
  (∃ (v J : ℕ) (xs : Fin (J+1)↪ℕ),
    3≤J ∧ (∀ i,v≠xs i) ∧ faceEdges T=conePathSeed v xs ∧
    within (conePathVertices v xs) g.toFinset=conePathCore v xs ∧
    conePathVertices v xs⊆advance P (faceVerts T) full ∧
    Chronology P (conePathVertices v xs) full ∧
    extraSnapshot P (conePathCore v xs) (conePathVertices v xs) full=∅) ∨
  (∃ x : ℕ,
    let S := insert x (faceVerts T)
    let core := tetraNamedSeed S
    S.card=4 ∧ within S g.toFinset=core ∧ faceEdges T⊆core ∧
    S⊆advance P (faceVerts T) full ∧ Chronology P S full ∧ extraSnapshot P core S full=∅)

set_option maxHeartbeats 19000000 in
theorem genuine_nonzero_six_selects_owned_clean_indexed_physical_core
    (hinit : ∀ U∈os,Eligible g U) (T : Offer) (ban : Finset Offer)
    (phys : OfferType os≃Fin m) (pivot : OfferType os) (d : ℕ)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (qtag : Fin 3→SeedTag (faceEdges T)) (hTag : Function.Injective qtag)
    (hFoc : ∀ j,(physicalCall (r j)).focus={(qtag j).val})
    (hComplete : ∀ U : Offer,faceEdges U⊆g.toFinset→U≠T→U∈os) :
    let P := actualPresentation Root g os B hinit
    let s := sixGroupedPhysicalStages phys pivot r t
    let y := x∘scopedReplayClockPhysical ban
    let Js := s.map (fromScopedStage (faceEdges T) ban y)
    let full := mixedTrace P d Js
    signedSixReadout ((scopedCatalogueAnswerHistory catalog (faceEdges T) ban d s).run y).2≠0 →
    (extraSnapshot P (faceEdges T) (faceVerts T) full).card≤1 →
    ActualOwnedCleanIndexedCore P T full := by
  classical
  intro P s y Js full hMark hSmall
  have hSeen : ∀ J∈Js,coversFocus (faceVerts T) (P.data J.root).focus := by
    intro J hJ
    have hJs : Js=List.ofFn (trueRawSixJob phys pivot r t x) :=
      trueRawSixJobs_eq_scoped_physical_pullback (faceEdges T) ban phys pivot r t x
    rw [hJs] at hJ
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
    intro e he
    change e∈(physicalCall (r (sixSelectorRoot j))).focus at he
    rw [hFoc,Finset.mem_singleton] at he
    subst e
    exact (Finset.mem_filter.mp (hSeed (qtag (sixSelectorRoot j)).property)).2
  let hChron := mixedTrace_chronology P d Js (faceVerts T) hSeen
  have hEx := hChron.extraSnapshot_eq P hHost hCanon hSeed
  rw [hEx] at hSmall
  obtain ⟨a,b,hab,hOne,hFrames⟩ := genuine_nonzero_six_with_at_most_one_extra_has_actual_frame hinit T
    ban phys pivot d r t x hHost hCanon hSeed hEnabled qtag hTag hFoc hComplete hSeen hMark hSmall
  rcases hFrames with hO|hT
  · exact Or.inl (genuine_actual_open_frame_realizes_indexed_cone P hHost hChron hCanon hSeed
      (edge a b) hOne hO)
  · exact Or.inr ⟨a,literal_tetra_frame_preplants_known_clean_same_actions P hHost hChron hCanon
      hSeed hab hOne hT⟩

end
end JSP960.TrueFourCycle

