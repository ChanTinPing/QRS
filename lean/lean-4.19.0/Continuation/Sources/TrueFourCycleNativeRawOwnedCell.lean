module

public import TrueFourCycleNativeLateOwnFiber
public import TrueFourCycleNativeCoreStageOrder
public import TrueFourCycleCoreSignedPartition
@[expose] public section

/-! The owning raw score can be read from the complete original record.
Adding the geometric stop changes precisely the indicator, never the
score on a successful cell. Applies to an arbitrary raw catalogue sweep. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open AnnotatedProgram
open scoped List
noncomputable section
variable {O C K : Type*} {g : Graph} {os : List Offer}

set_option maxHeartbeats 5500000 in
theorem owned_raw_stop_eq_complete_raw_cell
    (P : Presentation O C g os) (hHost : ∀ U∈os,faceEdges U⊆g.toFinset)
    (U : AnnotatedProgram K ℝ (Action C O) (List Bool)) (x : K→ℝ)
    (seed : Finset Edge) (seen orig : Finset ℕ)
    (hCh : Chronology P seen (U.run x).1)
    (hCanon : ∀ e∈g.toFinset,e.1<e.2) (hAll : within seen g.toFinset=seed) :
    let good := fun z=>extraSnapshot P seed seen z=∅
    let W := U.stopAtMarkerGuard (sequenceGuard good) []
    ownedCompletedSixScore (fun z=>seen⊆advance P orig z) (W.run x) =
      signedEventCut (extraSnapshot P seed seen (U.run x).1=∅ ∧ seen⊆advance P orig (U.run x).1)
        (signedSixReadout (U.run x).2) := by
  classical
  intro good W
  have hEmpty : good [] := by
    simp [good,extraSnapshot,timelineVisits,advance,hAll,firstIntroductions,listedBirthEdges]
  have hSub : seed⊆within seen g.toFinset := hAll ▸ Finset.Subset.refl _
  by_cases hG : good (U.run x).1
  · have hRun : W.run x=((U.run x).1,.inl (U.run x).2) := by
      apply marker_guard_completes_on_safe_trace
      intro pre e hPref
      obtain ⟨s,hs⟩ := hPref
      have hCh' : Chronology P seen ((pre++[e])++s) := hs.symm ▸ hCh
      have hm := extraSnapshot_monotone_append P hHost hCh' hCanon hSub
      rw [hs] at hm
      have hE : extraSnapshot P seed seen (U.run x).1 = ∅ := hG
      rw [hE] at hm
      have hg : good (pre++[e]) := Finset.subset_empty.mp hm
      change sequenceGuard good ([]++pre) e=false
      simp [sequenceGuard,hg]
    rw [hRun]
    by_cases hN : seen⊆advance P orig (U.run x).1
    · rw [signedEventCut_true ⟨hG,hN⟩]
      simp [ownedCompletedSixScore,completedSixScore,hN]
    · rw [signedEventCut_false (fun h=>hN h.2)]
      simp [ownedCompletedSixScore,hN]
  · rw [signedEventCut_false (fun h=>hG h.1)]
    cases h : (W.run x).2 with
    | inl a =>
      have hEq := marker_guard_completed_exact (sequenceGuard good) x [] U a h
      have hSafe := U.markerGuard_all_available_prefixes_good good x [] hEmpty List.prefix_rfl
      have hClear : good (W.run x).1 := by simpa using hSafe
      exact (hG ((congrArg Prod.fst hEq).symm ▸ hClear)).elim
    | inr a => simp [ownedCompletedSixScore,completedSixScore,h]

end
end JSP960.TrueFourCycle
