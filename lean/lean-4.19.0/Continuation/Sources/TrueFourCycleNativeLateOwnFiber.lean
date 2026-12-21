module

public import TrueFourCycleNativeLateFiberIntegral
@[expose] public section

/-! Adding old-real support ownership to the signed per-core fibre law.
The owning event is a function of the unchanged action history. Cross-core
probability spaces need not be jointly identified. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory
open scoped List BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root : Type*} {g : Graph} {os : List Offer} {B m d : ℕ}

def ownedCompletedSixScore {A : Type*}
    (own : List A → Prop) (z : List A × (List Bool ⊕ A)) : ℝ := by
  classical
  exact if own z.1 then completedSixScore z else 0

/- Giving the six-score an additional ownership test on the original
actions does not change its integral, if on a clean effective run every
nonzero *selected* summand forces that test. The test is not a new early
stop, and need not itself be hereditary along prefixes. -/
set_option maxHeartbeats 12000000 in
theorem actual_clean_axis_owned_integral_eq_clean_integral
    [Fintype Root] (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (phys : OfferType os≃Fin m) (localOrd : EffectiveScopedBase g os B ban≃Fin d)
    (T : OfferType os) (q : ℕ) (hLen : 0<B) (hCap : q≤B)
    (r : Fin 3→Call Root g os B) (t : Fin 3→ℝ)
    (hFocus : ∀ j,(physicalCall (r j)).focus⊆seed)
    (hStart : ∀ j,(r j).history.back=[] ∧ (r j).parent=none)
    (hSup : ∀ j,supportedFocus (r j))
    (own : List (Action (Call Root g os B) (Address Root g os B)) → Prop) :
    let Q := ScopeKeys g os B ban Bool
    let K := RealKeys os Bool
    let raw := rawMarkerOf (g:=g) (os:=os) (B:=B) ban
    let num := groupedClockOrdinal raw phys localOrd
    let Js := sixGroupedPhysicalStages phys T r t
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let U := scopedCatalogueAnswerHistory catalog seed ban q Js
    let G := U.stopAtMarkerGuard guard []
    let f (j : Fin 3) := routedBraceScore ban num q (r j) (t j)
    let μ := PriorityClockLaw.clockMeasure clockMeasure
    (∀ (y : Q→ℝ) (u : EffectiveScopedBase g os B ban),
      raw u=T →
      extraSnapshot P seed seen (U.run y).1=∅ →
      (∃ c a,Action.read c a∈(U.run y).1 ∧ logicalMarkerOf (Root:=Root) seed ban a=u) →
      activePassiveBrace (num u) (f 0) (f 1) (f 2) (ordinalMasterTape num y)≠0 →
      own (U.run y).1) →
    (∫ x : Tape Q K ℝ,ownedCompletedSixScore own (G.run (fun a=>x (.inr (scopedReplayClockPhysical ban a)))) ∂μ) =
      ∫ x : Tape Q K ℝ,completedSixScore (G.run (fun a=>x (.inr (scopedReplayClockPhysical ban a)))) ∂μ := by
  classical
  intro Q K raw num Js P guard U G f μ hOwn
  let E := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban q Js).stopAtMarkerGuard guard []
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
    hFuel hCanon hAll hBan (ownedCompletedSixScore own)
  have hUnowned := actual_stopped_signed_answers_equal_effective hinit seed seen ban q Js hLen hFoc hWord
    hFuel hCanon hAll hBan completedSixScore
  refine hLaw.trans ((integral_congr_ae (Filter.Eventually.of_forall ?_)).trans hUnowned.symm)
  intro x
  let y : Q→ℝ := fun a=>x (.inl a)
  change ownedCompletedSixScore own (E.run y)=completedSixScore (E.run y)
  have hEq : G.run y=E.run y :=
    actual_scoped_answer_geometry_and_effective_stop_are_identical hinit seed seen ban q Js hFoc
      (fun j hj=>(hWord j hj).1) hCanon hAll hBan y
  rw [←hEq]
  by_cases hO : own (G.run y).1
  · simp [ownedCompletedSixScore,hO]
  · suffices hzero : completedSixScore (G.run y)=0 by simp [ownedCompletedSixScore,hO,hzero]
    cases h : (G.run y).2 with
    | inr a => simp only [completedSixScore,h]
    | inl bits =>
      have hC := marker_guard_completed_exact guard y [] U bits h
      have hFirst : (U.run y).1=(G.run y).1 := congrArg Prod.fst hC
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
        rw [←hLog,hFirst]; exact hClean
      have hRead := (congrArg Prod.snd hC).symm.trans (scoped_six_actual_answer_list seed ban phys T q r t y)
      change bits=_ at hRead
      have hMain := actual_clean_single_raw_fiber_signed_collapse hinit seed seen ban hCanon hAll hBan
        phys localOrd T q hLen hCap r t hFocus hStart hSup y hReady
      simp only [completedSixScore,h]
      rw [hRead,signedSixReadout_ofFn]
      change (sixSignedScore fun j=>(timed (sixScopedPhysicalJob seed ban phys T r t y j).get
        catalog nextCall q (r (sixSelectorRoot j)) (t (sixSelectorRoot j))).2)=0
      rw [←hMain]
      apply Finset.sum_eq_zero
      intro u hu
      have hRaw : raw u=T := (Finset.mem_filter.mp hu).2
      by_contra hn
      have hHit : ∃ c a,Action.read c a∈(U.run y).1 ∧ logicalMarkerOf (Root:=Root) seed ban a=u := by
        by_contra hNo
        let J := Js.map (fromScopedStage seed ban y)
        let job := sixScopedPhysicalJob seed ban phys T r t y
        let sc : Address Root g os B→EffectiveScopedBase g os B ban := logicalMarkerOf seed ban
        have hJobs : J=List.ofFn job := six_grouped_jobs_eq_physical_jobs seed ban phys T r t y
        have hRoots (Z : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hZ : Z∈J) :
            ∃ i : Fin 6,Z.root=r (sixSelectorRoot i) := by
          rw [hJobs] at hZ
          obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hZ
          exact ⟨i,rfl⟩
        have hSeen (Z : MixedJob (Address Root g os B) (Call Root g os B) ℝ) (hZ : Z∈J) :
            coversFocus seen (P.data Z.root).focus := by
          obtain ⟨i,hi⟩ := hRoots Z hZ
          intro a ha
          have hh : a∈within seen g.toFinset := hAll.symm ▸ hFocus (sixSelectorRoot i) (hi ▸ ha)
          exact (Finset.mem_filter.mp hh).2
        have hc := mixedTrace_chronology P q J seen hSeen
        have ha := mixedTrace_causal P q J (Set.range r,∅) (fun Z hZ=>by
          obtain ⟨i,hi⟩ := hRoots Z hZ
          exact ⟨sixSelectorRoot i,hi.symm⟩)
        have hRoot : ∀ a∈Set.range r,(physicalCall a).focus⊆seed := by
          rintro _ ⟨i,rfl⟩
          exact hFocus i
        have hJob : job 0∈J := by
          rw [hJobs]
          exact List.mem_ofFn.mpr ⟨0,rfl⟩
        have hBase : (job 0).get=fun a=>y (sc a,false) := by
          funext a
          simp [job,sixScopedPhysicalJob,sixSelectorMode,OrdinalPivotSelector.pick,scopedFullSelector,sc]
        have hSub : (timed (fun a=>y (sc a,false)) catalog nextCall q (r 0) (t 0)).1⊆
            mixedTrace P q J := by
          have hh := (mixed_job_trace_sublist P q J (job 0) hJob).subset
          change (timed (job 0).get catalog nextCall q (r 0) (t 0)).1⊆mixedTrace P q J at hh
          rw [hBase] at hh
          exact hh
        have hL := routed_left_flip_eq_zero_if_not_read_on_clean_genuine_base hinit seed seen ban hCanon
          hAll hBan num y u q (r 0) (t 0) (hFocus 0) (hStart 0).1 hCap (hSup 0)
          (mixedTrace P q J) (Set.range r) hc ha hRoot hReady hSub
          (fun c o ho he=>hNo ⟨c,o,hLog.symm ▸ hSub ho,he⟩)
        apply hn
        unfold activePassiveBrace
        rw [hL,zero_mul]
      exact hO (hFirst ▸ hOwn y u hRaw (hFirst.symm ▸ hClean) hHit hn)

end
end JSP960.TrueFourCycle
