module

public import TrueFourCycleNativeLateFiberCollapse
@[expose] public section

/-! On an induced core the clean *integrated* marked score matches
the whole grouped logical fiber, not a product with the probability
of geometric cleanliness. The same stopped record determines
whether to retain the fiber. All terms outside the identity have a
real additional geometry marker. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

def completedSixScore {A : Type*} (r : List A×(List Bool⊕A)) : ℝ :=
  match r.2 with
  | .inl b => signedSixReadout b
  | .inr _ => 0

def completedIndicator {A L : Type*} (r : L⊕A) : ℝ :=
  match r with
  | .inl _ => 1
  | .inr _ => 0

set_option maxHeartbeats 6200000 in
theorem actual_clean_raw_brace_integral_eq_grouped_fiber_with_same_stop
    [Fintype Root] (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (T : OfferType os) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j)) :
    let Q := ScopeKeys g os B ban Bool
    let K := RealKeys os Bool
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys T r t
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    let G := U.stopAtMarkerGuard guard []
    let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban q Js).stopAtMarkerGuard
      guard []
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let μ := PriorityClockLaw.clockMeasure clockMeasure
    (∫ x : Tape Q K ℝ,completedSixScore (G.run (fun a=>x (.inr (scopedReplayClockPhysical ban a)))) ∂μ) =
      ∫ x : Tape Q K ℝ,
        let y := fun a=>x (.inl a)
        completedIndicator (E.run y).2 * ∑ u∈Finset.univ.filter (fun z=>raw z=T),
          activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num y) ∂μ := by
  classical
  intro Q K raw num Js P guard U G E f μ
  have hOf (J : PhysicalTimedStage (Call Root g os B) Bool) (hJ : J∈Js) :
      ∃ j : Fin 6,J.root=r (sixSelectorRoot j) := by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hJ
    exact ⟨j,rfl⟩
  have hFoc : ∀ J∈Js,(physicalCall J.root).focus⊆seed := by
    intro J hJ
    obtain ⟨j,hj⟩ := hOf J hJ
    rw [hj]
    exact hFocus _
  have hWord : ∀ J∈Js,J.root.history.back=[] ∧ J.root.parent=none := by
    intro J hJ
    obtain ⟨j,hj⟩ := hOf J hJ
    rw [hj]
    exact hStart _
  have hFuel : ∀ J∈Js,q+J.root.history.back.length≤B := by
    intro J hJ
    simpa only [(hWord J hJ).1,List.length_nil,Nat.add_zero] using hCap
  have hLaw := actual_stopped_signed_answers_equal_effective hinit seed seen ban q Js hLen hFoc hWord
    hFuel hCanon hAll hBan completedSixScore
  refine hLaw.trans (integral_congr_ae (Filter.Eventually.of_forall ?_))
  intro x
  let y : Q→ℝ := fun a=>x (.inl a)
  change completedSixScore (E.run y)=completedIndicator (E.run y).2 *
    ∑ u∈Finset.univ.filter (fun z=>raw z=T),
      activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num y)
  have hEq : G.run y=E.run y :=
    actual_scoped_answer_geometry_and_effective_stop_are_identical hinit seed seen ban q Js hFoc
      (fun j hj=>(hWord j hj).1) hCanon hAll hBan y
  rw [←hEq]
  cases h : (G.run y).2 with
  | inr a => simp only [completedSixScore,h,completedIndicator,zero_mul]
  | inl bits =>
    have hL := marker_guard_completed_exact guard y [] U bits h
    have hEmpty0 : extraSnapshot P seed seen []=∅ := by
      simp [P,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
    have hClean : extraSnapshot P seed seen (G.run y).1=∅ :=
      U.markerGuard_all_available_prefixes_good (fun xs=>extraSnapshot P seed seen xs=∅)
        y [] hEmpty0 List.prefix_rfl
    have hLog : (U.run y).1=mixedTrace P q (Js.map (fromScopedStage seed ban y)) := by
      change (U.run y).1=mixedTrace (actualPresentation Root g os B hinit) q
        (Js.map (fromScopedStage seed ban y))
      unfold U
      rw [←scopedTimedHistory_run_is_actual_mixed hinit seed ban q Js y,
        ←scopedCatalogueHistory_native seed ban q Js,←scoped_catalogue_answer_history_erase catalog seed ban q Js,
        mapOutcome_run]
    have hReady : extraSnapshot P seed seen (mixedTrace P q (Js.map (fromScopedStage seed ban y)))=∅ := by
      rw [←hLog,show (U.run y).1=(G.run y).1 from congrArg Prod.fst hL]
      exact hClean
    have hRead := (congrArg Prod.snd hL).symm.trans (scoped_six_actual_answer_list seed ban phys T q r t y)
    change bits=_ at hRead
    have hMain := actual_clean_single_raw_fiber_signed_collapse hinit seed seen ban hCanon hAll hBan
      phys localOrd T q hLen hCap r t hFocus hStart hSup y hReady
    simp only [completedSixScore,completedIndicator,h,one_mul]
    rw [hRead,signedSixReadout_ofFn]
    exact hMain.symm

end
end JSP960.TrueFourCycle
