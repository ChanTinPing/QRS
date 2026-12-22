module

public import TrueFourCycleNativeOwnedObservable
public import TrueFourCycleSignedMeasurableTransfer
@[expose] public section

/-! Exact product-to-product transfer for the first alias readout,
including its entire prior physical history, using only measured
observability of the full annotated scanner. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q K V E A X : Type*}

def observedQueries (L : List (Observed Q E)) : List Q :=
  L.filterMap (fun e => match e with | .inl _ => none | .inr (q,_) => some q)

theorem projected_observed_queries (get : Q→V) (P : AnnotatedProgram Q V E A) :
    (P.queryProgram.run get).1=observedQueries (P.observedRun get).1 := by
  induction P with
  | stop a => rfl
  | emit e next ih => exact ih
  | ask q e next ih => simp only [queryProgram,Program.run,observedRun,observedQueries,
      List.filterMap_cons,ih]

def clipQueries [DecidableEq Q] [DecidableEq K] (kind : Q→K) :
    SeenMarkers Q K E→List (Observed Q E)→List Q
  | _, [] => []
  | s, .inl _::rest => clipQueries kind s rest
  | s, .inr (q,e)::rest =>
    match s (kind q) with
    | none => q::clipQueries kind (rememberMarker s (kind q) q e) rest
    | some (p,_) => if p=q then q::clipQueries kind s rest else []

theorem stopped_queries_eq_clip [DecidableEq Q] [DecidableEq K] (kind : Q→K)
    (get : Q→V) (s : SeenMarkers Q K E) (P : AnnotatedProgram Q V E A) :
    ((P.stopWithMarkers kind s).queryProgram.run get).1 =
      clipQueries kind s (P.observedRun get).1 := by
  induction P generalizing s with
  | stop a => rfl
  | emit e next ih => exact ih s
  | ask q e next ih =>
    cases hs : s (kind q) with
    | none => simp only [stopWithMarkers,hs,queryProgram,Program.run,observedRun,clipQueries,ih]
    | some z =>
      rcases z with ⟨p,d⟩
      by_cases hP : p=q <;>
        simp only [stopWithMarkers,hs,hP,ite_true,ite_false,queryProgram,Program.run,observedRun,
          clipQueries,ih]

theorem measurableFibers_stopped_readProgram [MeasurableSpace X] [Countable Q] [Countable E]
    [Countable A] [DecidableEq Q] [DecidableEq K] (kind : Q→K) (s : SeenMarkers Q K E)
    (P : AnnotatedProgram Q V E A) (get : X→Q→V)
    (h : MeasurableFibers (fun x => P.observedRun (get x))) :
    MeasurableFibers (fun x => (P.stopWithMarkers kind s).readProgram.run (get x)) := by
  have hh := h.comp (fun z => (clipQueries kind s z.1,clipObserved kind z.2 s z.1))
  have hEq (x : X) : (P.stopWithMarkers kind s).readProgram.run (get x) =
      (clipQueries kind s (P.observedRun (get x)).1,
        clipObserved kind (P.observedRun (get x)).2 s (P.observedRun (get x)).1) := by
    apply Prod.ext
    · rw [projected_readProgram_reads,stopped_queries_eq_clip]
    · rw [readProgram_run,stopped_run_eq_clip]
  simpa only [Function.comp_def,←hEq] using hh

open scoped ENNReal

theorem exact_stopped_signed_of_full_observed_fibers [Fintype Q] [Fintype K]
    [Countable E] [Countable A] [DecidableEq Q] [DecidableEq K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : Q→K) (P : AnnotatedProgram Q ℝ E A)
    (score : List E×(A⊕((Q×E)×(Q×E)))→ℝ)
    (hPhysical : MeasurableFibers (fun x : Tape Q K ℝ =>
      P.observedRun (fun q => x (.inr (kind q)))))
    (hLogical : MeasurableFibers (fun x : Tape Q K ℝ =>
      P.observedRun (fun q => x (.inl q)))) :
    let S := P.stopWithMarkers kind (fun _=>none)
    (∫ x : Tape Q K ℝ,score (S.run (fun q=>x (.inr (kind q)))) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape Q K ℝ,score (S.run (fun q=>x (.inl q))) ∂(PriorityClockLaw.clockMeasure μ) := by
  classical
  intro S
  let U := S.readProgram
  have hP := measurableFibers_stopped_readProgram kind (fun _=>none) P
    (fun (x : Tape Q K ℝ) q=>x (.inr (kind q))) hPhysical
  have hL := measurableFibers_stopped_readProgram kind (fun _=>none) P
    (fun (x : Tape Q K ℝ) q=>x (.inl q)) hLogical
  have h := continuous_signed_exact_of_measurable_fibers μ kind U (fun z=>score z.2)
    (hP.comp Prod.fst) hL
  have hNC (get : Q→ℝ) : NoConflict kind (U.run get).1 := by
    unfold U
    rw [projected_readProgram_reads]
    exact marked_stopped_reads_noConflict kind get (fun _=>none) P
  have hEqP (x : Tape Q K ℝ) :
      physicalSigned kind U (fun z=>score z.2) x=score (S.run (fun q=>x (.inr (kind q)))) := by
    simp only [physicalSigned,hNC,ite_true,U,readProgram_run]
  have hEqL (x : Tape Q K ℝ) :
      logicalSigned kind U (fun z=>score z.2) x=score (S.run (fun q=>x (.inl q))) := by
    simp only [logicalSigned,hNC,ite_true,U,readProgram_run]
  simpa only [hEqP,hEqL] using h

end JSP960.TrueFourCycle.AnnotatedProgram

