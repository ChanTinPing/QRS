module

public import TrueFourCycleNativeLateNamedPivotStopLaw
public import TrueFourCycleNativePredictableCoordInjective
@[expose] public section

/-! The true side of a named-pivot diagnostic is literally a
preplanted physical mixed-trace cap. There are no logical
copies or future-chart choices in this event. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity AnnotatedProgram MeasureTheory Set
open scoped List ENNReal BigOperators
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep I : Type*} {g : Graph} {os : List Offer} {B : ℕ}

def purePhysicalStageJob
    (J : PhysicalTimedStage (Call Root g os B) Rep) (x : RealKeys os Rep→ℝ) :
    MixedJob (Address Root g os B) (Call Root g os B) ℝ :=
  ⟨fun o=>x (o.2,J.select o.2.val),J.root,J.horizon⟩

theorem raw_scoped_job_is_pure_physical
    (seed : Finset Edge) (ban : Finset Offer) (x : RealKeys os Rep→ℝ)
    (J : PhysicalTimedStage (Call Root g os B) Rep) :
    fromScopedStage seed ban (x∘scopedReplayClockPhysical ban) J=purePhysicalStageJob J x := by
  have h : (x∘scopedReplayClockPhysical ban)∘scopedStageClock seed ban J=
      fun o=>x (o.2,J.select o.2.val) := by
    funext o
    change x (scopedReplayClockPhysical ban (predictableScopedReplayClock seed ban o
      (J.select o.2.val)))=_
    rw [predictableScopedReplayClock_physical]
  exact congrArg (fun get=>MixedJob.mk get J.root J.horizon) h

set_option maxHeartbeats 5000000 in
theorem preplanted_raw_rejection_iff_physical_full_trace_extra
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (hRoot : ∀ J∈Js,(physicalCall J.root).focus⊆seed)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (x : RealKeys os Rep→ℝ) :
    let P := actualPresentation Root g os B hinit
    let y := x∘scopedReplayClockPhysical (B:=B) ban
    let good := fun xs=>extraSnapshot P seed seen xs=∅
    let U := scopedCatalogueAnswerHistory catalog seed ban D Js
    let G := U.stopAtMarkerGuard (sequenceGuard good) []
    (∃ z,(G.run y).2=.inr z) ↔
      1≤(extraSnapshot P seed seen (mixedTrace P D (Js.map (fun J=>purePhysicalStageJob J x)))).card := by
  classical
  intro P y good U G
  let jobs := Js.map (fun J=>purePhysicalStageJob J x)
  have hJobs : Js.map (fromScopedStage seed ban y)=jobs := by
    apply List.map_congr_left
    intro J _
    exact raw_scoped_job_is_pure_physical seed ban x J
  have hFull : (U.run y).1=mixedTrace P D jobs := by
    change (U.run y).1=mixedTrace (actualPresentation Root g os B hinit) D jobs
    rw [←hJobs,←scopedTimedHistory_run_is_actual_mixed hinit seed ban D Js y,
      ←scopedCatalogueHistory_native seed ban D Js,
      ←scoped_catalogue_answer_history_erase catalog seed ban D Js,mapOutcome_run]
  have hSeen : ∀ J∈jobs,coversFocus seen (P.data J.root).focus := by
    intro J hJ f hf
    obtain ⟨L,hL,rfl⟩ := List.mem_map.mp hJ
    have h := hAll.symm ▸ hRoot L hL hf
    exact (Finset.mem_filter.mp h).2
  have hH : ∀ T∈os,faceEdges T⊆g.toFinset := fun T hT f hf=>
    List.mem_toFinset.mpr ((eligible_iff_edges.mp (hinit T hT)) f (mem_faceEdges.mp hf))
  have hS : seed⊆within seen g.toFinset := hAll.symm ▸ Finset.Subset.rfl
  have hEmpty : good [] := by simp [good,extraSnapshot,timelineVisits,advance,hAll,listedBirthEdges]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨hPre,hBad⟩ := marker_guard_comes_from_actual_prefix (sequenceGuard good) y [] U z hz
    have hN : extraSnapshot P seed seen ((G.run y).1++[z])≠∅ := by
      simpa only [good,sequenceGuard,List.nil_append,decide_eq_true_eq] using hBad
    rw [hFull] at hPre
    obtain ⟨later,hL⟩ := hPre
    have h := extraSnapshot_monotone_append P hH
      (hL ▸ mixedTrace_chronology P D jobs seen hSeen) hCanon hS
    rw [←hL]
    exact (Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hN)).trans_le (Finset.card_le_card h)
  · intro hFullExtra
    cases hAt : (G.run y).2 with
    | inr z => exact ⟨z,rfl⟩
    | inl bits =>
      have hC := marker_guard_completed_exact (sequenceGuard good) y [] U bits hAt
      have hClean : good (G.run y).1 :=
        U.markerGuard_all_available_prefixes_good good y [] hEmpty List.prefix_rfl
      have hZero : extraSnapshot P seed seen (mixedTrace P D jobs)=∅ := by
        rw [←hFull,congrArg Prod.fst hC]
        exact hClean
      change 1≤(extraSnapshot P seed seen (mixedTrace P D jobs)).card at hFullExtra
      rw [hZero,Finset.card_empty] at hFullExtra
      omega

set_option maxHeartbeats 5000000 in
theorem fixed_core_named_pivot_family_le_physical_rejection_budget
    [Fintype Root] [Fintype Rep] [Fintype I]
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (seen : Finset ℕ) (ban : Finset Offer) (D : ℕ)
    (Js : I→List (PhysicalTimedStage (Call Root g os B) Rep))
    (hLen : 0<B)
    (hRoot : ∀ i J,J∈Js i→(physicalCall J.root).focus⊆seed)
    (hWord : ∀ i J,J∈Js i→J.root.history.back=[] ∧ J.root.parent=none)
    (hCap : ∀ i J,J∈Js i→D+J.root.history.back.length≤B)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed)
    (hBan : ∀ T∈os,T∈ban↔faceEdges T⊆seed)
    (A : I→Set (ScopeKeys g os B ban Rep→ℝ)) :
    let P := actualPresentation Root g os B hinit
    let guard := sequenceGuard (fun xs=>extraSnapshot P seed seen xs=∅)
    let E i := (scopedCatalogueAnswerHistory (logicalEffectiveCatalog ban) seed ban D (Js i)).stopAtMarkerGuard guard []
    (∀ i x,x∈A i→∃ z,((E i).run x).2=.inr z) →
    (∑ i,(PriorityClockLaw.clockMeasure clockMeasure) (A i))≤
      ∑ i,(PriorityClockLaw.clockMeasure clockMeasure)
        {x : RealKeys os Rep→ℝ | 1≤(extraSnapshot P seed seen
          (mixedTrace P D ((Js i).map (fun J=>purePhysicalStageJob J x)))).card} := by
  classical
  intro P guard E hA
  apply Finset.sum_le_sum
  intro i _
  have hSub : A i ⊆ {x | ∃ z, ((E i).run x).2 = .inr z} := fun _ hx => hA i _ hx
  apply (measure_mono hSub).trans
  have h := preplanted_late_rejection_physical_effective_probability_eq hinit seed seen ban D (Js i)
    hLen (hRoot i) (hWord i) (hCap i) hCanon hAll hBan
  refine h.le.trans ?_
  apply measure_mono
  intro x hx
  exact (preplanted_raw_rejection_iff_physical_full_trace_extra hinit seed seen ban D (Js i)
    (hRoot i) hCanon hAll x).mp hx

end
end JSP960.TrueFourCycle

