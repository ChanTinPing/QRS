module

public import TrueFourCycleNativeLateSixStageAlias
public import TrueFourCycleNativeLateScopedStoppedBits
@[expose] public section

/-! A genuinely read six-phase answer is linked to the active/passive
product on the grouped independent tape. If the old physical-selected
sweep is complete but the two signed values differ, the resulting
certificate names the exact old phase and its already-read alternate
owner of the current raw type. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory JSP960.BookPrivateCavity
open scoped List
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

def signedSixReadout (xs : List Bool) : ℝ :=
  sixSignedScore fun j=>(xs[j.val]?).getD false

theorem scoped_six_actual_answer_list
    (seed : Finset Edge) (ban : Finset Offer) (phys : OfferType os≃Fin m)
    (pivot : OfferType os) (q : ℕ) (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (x : ScopeKeys g os B ban Bool→ℝ) :
    let sc := logicalMarkerOf (Root:=Root) seed ban
    let bit (j : Fin 6) := (timed (fun o : Address Root g os B=>
      x (sc o,(sixSelectorMode j).pick phys pivot o.2)) catalog nextCall q
        (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).2
    ((scopedCatalogueAnswerHistory catalog seed ban q (sixGroupedPhysicalStages phys pivot r t)).run x).2 =
      List.ofFn bit := by
  intro sc bit
  rw [scoped_complete_answer_vector_is_literal]
  unfold sixGroupedPhysicalStages
  rw [List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have h : x∘scopedStageClock seed ban
    (⟨r (sixSelectorRoot j),t (sixSelectorRoot j),physicalSelectorOnOffer phys pivot (sixSelectorMode j)⟩ :
      PhysicalTimedStage (Call Root g os B) Bool) =
    fun o : Address Root g os B=>x (sc o,(sixSelectorMode j).pick phys pivot o.2) := by
    funext o
    change x (predictableScopedReplayClock seed ban o
      (physicalSelectorOnOffer phys pivot (sixSelectorMode j) o.2.val)) =
        x (sc o,(sixSelectorMode j).pick phys pivot o.2)
    rw [physical_selector_on_own_type]
    rfl
  change (timed _ catalog nextCall q (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).2=bit j
  rw [h]

theorem signedSixReadout_ofFn (f : Fin 6→Bool) : signedSixReadout (List.ofFn f)=sixSignedScore f := by
  unfold signedSixReadout
  congr 1
  funext j
  rw [List.getElem?_eq_getElem (by simpa only [List.length_ofFn] using j.isLt)]
  rw [Option.getD_some,List.getElem_ofFn]

set_option maxHeartbeats 6300000 in
theorem coupled_six_completion_disagreement_has_an_old_read
    [Fintype Root] (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (pivot : EffectiveScopedBase g os B ban) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j)) :
    let Q := ScopeKeys g os B ban Bool
    let K := RealKeys os Bool
    let sc := logicalMarkerOf (Root:=Root) seed ban
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys (raw pivot) r t
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    let G := U.stopAtMarkerGuard guard []
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    ∃ F : Tape Q K ℝ→Tape Q K ℝ,
      MeasurePreserving F (PriorityClockLaw.clockMeasure clockMeasure)
        (PriorityClockLaw.clockMeasure clockMeasure) ∧
      ∀ x : Tape Q K ℝ,
        let phy := fun q=>x (.inr (scopedReplayClockPhysical ban q))
        let log := fun q=>F x (.inl q)
        let old := mixedTrace P q (Js.map (fromScopedStage seed ban log))
        (∀ u∈(G.queryProgram.run phy).1,phy u=log u) ∧
        ∀ bits, (G.run phy).2=.inl bits →
          (old=(G.run phy).1 ∧
          (signedSixReadout bits≠activePassiveBrace (num pivot) (f 0) (f 1) (f 2) (ordinalMasterTape num log) →
            ∃ j : Fin 6,∃ c o,
              let trace := (timed (fun a : Address Root g os B=>
                log (sc a,(sixSelectorMode j).pick phys (raw pivot) a.2)) catalog nextCall q
                  (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).1
              Action.read c o∈trace ∧ trace⊆old ∧
              Causal nextCall ({r (sixSelectorRoot j)},∅) trace ∧
              o.2=raw pivot ∧ sc o≠pivot)) := by
  classical
  intro Q K sc raw num Js P guard U G f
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
  have hCapJ : ∀ J∈Js,q+J.root.history.back.length≤B := by
    intro J hJ
    simpa only [(hWord J hJ).1,List.length_nil,Nat.add_zero] using hCap
  obtain ⟨F,hF,hX⟩ := actual_geometry_tape_coupling_answers_effective_and_old_pins
    hinit seed seen ban q Js hLen hFoc hWord hCapJ hCanon hAll hBan
  refine ⟨F,hF,?_⟩
  intro x phy log old
  obtain ⟨hSame,_,hPins,_⟩ := hX x
  refine ⟨hPins,?_⟩
  intro bits hBits
  have hDone : (G.run log).2=.inl bits := (congrArg Prod.snd hSame).symm.trans hBits
  have hL := marker_guard_completed_exact guard log [] U bits hDone
  have hTrace : (U.run log).1=old := by
    change (U.run log).1=mixedTrace (actualPresentation Root g os B hinit) q
      (Js.map (fromScopedStage seed ban log))
    unfold U
    rw [←scopedTimedHistory_run_is_actual_mixed hinit seed ban q Js log,
      ←scopedCatalogueHistory_native seed ban q Js,←scoped_catalogue_answer_history_erase catalog seed ban q Js,
      mapOutcome_run]
  have hOld : old=(G.run phy).1 :=
    hTrace.symm.trans ((congrArg Prod.fst hL).trans (congrArg Prod.fst hSame).symm)
  refine ⟨hOld,?_⟩
  have hEmpty0 : extraSnapshot P seed seen []=∅ := by
    simp [P,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hGclean : extraSnapshot P seed seen (G.run log).1=∅ := by
    exact U.markerGuard_all_available_prefixes_good
      (fun xs=>extraSnapshot P seed seen xs=∅) log [] hEmpty0 List.prefix_rfl
  have hClean : extraSnapshot P seed seen old=∅ := by
    rw [hOld,congrArg Prod.fst hSame]
    exact hGclean
  intro hBad
  have hBitsL : (U.run log).2=bits := congrArg Prod.snd hL
  have hAns := scoped_six_actual_answer_list seed ban phys (raw pivot) q r t log
  have hReadable : signedSixReadout bits= _ :=
    (congrArg signedSixReadout (hBitsL.symm.trans hAns)).trans (signedSixReadout_ofFn _)
  rw [hReadable] at hBad
  exact actual_six_grouped_brace_disagreement_has_a_real_old_alias_after_clean_sweep
    hinit seed seen ban hCanon hAll hBan phys localOrd log pivot q r t hFocus
    (fun j=>(hStart j).1) hCap hSup hClean hBad

end
end JSP960.TrueFourCycle
