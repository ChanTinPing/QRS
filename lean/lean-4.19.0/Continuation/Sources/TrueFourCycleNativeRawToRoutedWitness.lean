module

public import TrueFourCycleNativeLateFiberCollapse
@[expose] public section

/-! The clean scoped collapse is a deterministic pathwise identity.
It can be used on the diagonal physical pullback tape even though
that tape is not independent in the effective coordinates. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram
open scoped BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

set_option maxHeartbeats 10500000 in
theorem nonzero_owned_clean_physical_mark_has_routed_witness
    (hinit : ∀ U∈os,Eligible g U)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ U∈os,U∈ban↔faceEdges U⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (T : OfferType os) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j))
    (x : RealKeys os Bool→ℝ) :
    let Q := ScopeKeys g os B ban Bool
    let y : Q→ℝ := x∘scopedReplayClockPhysical ban
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys T r t
    let P := actualPresentation Root g os B hinit
    let old := mixedTrace P q (Js.map (fromScopedStage seed ban y))
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    extraSnapshot P seed seen old=∅ →
    signedSixReadout ((scopedCatalogueAnswerHistory catalog seed ban q Js).run y).2≠0 →
    ∃ u : EffectiveScopedBase g os B ban,raw u=T ∧
      activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num y)≠0 := by
  classical
  intro Q y raw num Js P old f hClean hNon
  have hRead := scoped_six_actual_answer_list seed ban phys T q r t y
  have hMain := actual_clean_single_raw_fiber_signed_collapse hinit seed seen ban hCanon hAll hBan
    phys localOrd T q hLen hCap r t hFocus hStart hSup y hClean
  change signedSixReadout ((scopedCatalogueAnswerHistory catalog seed ban q Js).run y).2≠0 at hNon
  rw [hRead,signedSixReadout_ofFn] at hNon
  have hN : sixSignedScore (fun j=>(timed
      (sixScopedPhysicalJob seed ban phys T r t y j).get catalog nextCall q
        (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).2)≠0 := by
    simpa only [sixScopedPhysicalJob] using hNon
  by_contra hNo
  apply hN
  refine hMain.symm.trans ?_
  apply Finset.sum_eq_zero
  intro u hu
  by_contra hu'
  exact hNo ⟨u,(Finset.mem_filter.mp hu).2,hu'⟩

end
end JSP960.TrueFourCycle
