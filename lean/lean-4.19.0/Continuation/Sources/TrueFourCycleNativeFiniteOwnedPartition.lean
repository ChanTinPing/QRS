module

public import TrueFourCycleNativeForwardOwnedCore
public import TrueFourCycleNativeOwnedIntegralTools
public import TrueFourCycleNativeRawOwnedCell
@[expose] public section

/-! Exact finite partition of the capped native signed six-query
Σ into physical owner cells. Original priorities, logical depth,
and complete action order are common to all tagged cells. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m : ℕ}

set_option maxHeartbeats 14000000 in
theorem literal_native_capped_signed_six_partition
    (hinit : ∀ U∈os,Eligible g U) (T : Offer)
    (phys : OfferType os≃Fin m) (q n : ℕ) (hB : 0<B) (hQ : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ) (x : RealKeys os Bool→ℝ)
    (a : Fin 3→HostEdge g) (tag : Fin 3→Root) (hR : ∀ j,r j=rootCall (tag j) {a j})
    (hA : Function.Injective a) (hOrigin : ∀ j,(a j).val∈faceEdges T)
    (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<n)
    (hSeed : faceEdges T⊆within (faceVerts T) g.toFinset)
    (hEnabled : ∀ U∈os,enabled (faceEdges T) U=true)
    (hComplete : ∀ U : Offer,faceEdges U⊆g.toFinset→U≠T→U∈os) :
    let P := actualPresentation Root g os B hinit
    let full (p : OfferType os) := mixedTrace P q (List.ofFn (trueRawSixJob phys p r t x))
    let mark (p : OfferType os) := literalNativeRawSixMark phys p q r t x
    (∑ F∈nativeOwnedCoreRoster n q,∑ p : OfferType os,
      signedEventCut (F.owns T (a 0).val P (full p)) (mark p)) =
    ∑ p : OfferType os,
      signedEventCut ((extraSnapshot P (faceEdges T) (faceVerts T) (full p)).card≤1) (mark p) := by
  classical
  intro P full mark
  let J (p : OfferType os) := List.ofFn (trueRawSixJob phys p r t x)
  have hFocus (j : Fin 3) : coversFocus (faceVerts T) (P.data (r j)).focus := by
    change coversFocus (faceVerts T) (physicalCall (r j)).focus
    rw [hR]
    intro e he
    have hE : e=(a j).val := by simpa [rootCall,physicalCall,physicalFocus] using he
    exact hE.symm ▸ face_edge_endpoints (hOrigin j)
  have hCh (p : OfferType os) : Chronology P (faceVerts T) (full p) := by
    apply mixedTrace_chronology P q (J p) (faceVerts T)
    intro Y hY
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hY
    exact hFocus (sixSelectorRoot j)
  let trace (p : OfferType os) (_ : Unit) := full p
  let weight (p : OfferType os) (_ : Unit) := mark p
  exact actual_low_extra_signed_partition (X:=Unit) Finset.univ (nativeOwnedCoreRoster n q) (a 0).val
    P hHost hCanon hSeed trace weight (fun p _ _=>hCh p)
    (fun p _ _ hNon hFew=>actual_capped_nonzero_raw_six_has_finite_owner hinit T phys p q n hB hQ
      r t x a tag hR hA hOrigin hHost hCanon hBound hSeed hEnabled hComplete hNon hFew) ()

end
end JSP960.TrueFourCycle
