module

public import TrueFourCycleNativeLateFailedEffectiveChart
public import TrueFourCycleNativePositionalCapture
public import TrueFourCycleNativeCleanSignedReadout
@[expose] public section

/-! Positive old assays transfer using their own actual read set,
not a raw-depth assertion about the hypothetical future of the
replacement tape. Their horizon is the copied incoming priority.
Even a captured caller located in an early stage whose suffix was
never read has an exact (trace, bit) transfer. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram
open scoped List

variable {O C : Type*}

theorem timed_full_run_congr_on_actual_read_actions
    (x y : O→ℝ) (cat : C→List O) (next : O→C) (q : ℕ) (c : C) (t : ℝ)
    (h : ∀ d a,Action.read d a∈(timed x cat next q c t).1 → x a=y a) :
    timed x cat next q c t=timed y cat next q c t := by
  let V := annotatedTimed cat next q c t
  have hV := annotatedTimed_all_catalogReads cat next q c t
  have hEq : V.run x=V.run y := by
    apply annotated_run_of_agree_on_queries
    intro z hz
    obtain ⟨w,hw,d,_,hW⟩ := actual_marker_for_every_queried_coordinate _ V hV x z hz
    rw [hW] at hw
    change Action.read d z∈((annotatedTimed cat next q c t).run x).1 at hw
    rw [annotatedTimed_runs] at hw
    exact h d z hw
  change (annotatedTimed cat next q c t).run x=(annotatedTimed cat next q c t).run y at hEq
  simpa only [annotatedTimed_runs] using hEq

theorem actual_captured_positive_assay_replays_on_old_read_pins
    (x y : O→ℝ) (cat : C→List O) (next : O→C) (k : ℕ) (r : C) (t : ℝ)
    (hRaw : ¬RawReach x cat next k r t)
    {d : C} {o : O} {pre post : List (Action C O)}
    (hAt : (timed x cat next k r t).1=pre++Action.invoke d o::post)
    (hTime : x o=y o)
    (hPins : ∀ c a,Action.read c a∈pre → x a=y a) :
    (timed y cat next k d (y o)).2=true ∧
    (timed y cat next k d (y o)).1⊆pre ∧
    timed x cat next k d (x o)=timed y cat next k d (y o) := by
  obtain ⟨hPos,hSub⟩ := actual_timed_positional_captured_prefix x cat next k r t hRaw hAt
  have hEq := timed_full_run_congr_on_actual_read_actions x y cat next k d (x o)
    (fun c a ha=>hPins c a (hSub ha))
  rw [hTime] at hEq
  have hR : timed x cat next k d (x o)=timed y cat next k d (y o) := by
    rw [hTime]
    exact hEq
  exact ⟨(congrArg Prod.snd hR).symm.trans hPos,
    congrArg Prod.fst hR ▸ hSub,hR⟩

end JSP960.TrueFourCycle
