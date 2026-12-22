module

public import TrueFourCycleAnnotatedStopExact
public import BookJointSurvivalTranscriptMeasurable
@[expose] public section

/-! The stopped geometric trace is a deterministic truncation of a
fully annotated read/invoke history. This turns measurability of the
ordinary full trace into measurability of the stopped replay, without
adding an order condition on the unseen independent suffix. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q K V E A X : Type*}

abbrev Observed (Q E : Type*) := E ⊕ (Q×E)

def observedRun (get : Q→V) : AnnotatedProgram Q V E A→List (Observed Q E)×A
  | .stop a => ([],a)
  | .emit e next => let r := observedRun get next; (.inl e::r.1,r.2)
  | .ask q e next => let r := observedRun get (next (get q)); (.inr (q,e)::r.1,r.2)

def clipObserved [DecidableEq Q] [DecidableEq K] (kind : Q→K) (a : A) :
    SeenMarkers Q K E→List (Observed Q E)→List E×(A⊕((Q×E)×(Q×E)))
  | _, [] => ([],.inl a)
  | s, .inl e::rest => let r := clipObserved kind a s rest; (e::r.1,r.2)
  | s, .inr (q,e)::rest =>
    match s (kind q) with
    | none => let r := clipObserved kind a (rememberMarker s (kind q) q e) rest; (e::r.1,r.2)
    | some (p,d) => if p=q then
      let r := clipObserved kind a s rest; (e::r.1,r.2)
      else ([],.inr ((p,d),(q,e)))

theorem stopped_run_eq_clip [DecidableEq Q] [DecidableEq K] (kind : Q→K)
    (get : Q→V) (s : SeenMarkers Q K E) (P : AnnotatedProgram Q V E A) :
    (P.stopWithMarkers kind s).run get =
      clipObserved kind (P.observedRun get).2 s (P.observedRun get).1 := by
  induction P generalizing s with
  | stop a => rfl
  | emit e next ih => simp only [stopWithMarkers,run,observedRun,clipObserved,ih]
  | ask q e next ih =>
    cases hS : s (kind q) with
    | none => simp only [stopWithMarkers,hS,run,observedRun,clipObserved,ih]
    | some z =>
      rcases z with ⟨p,d⟩
      by_cases hP : p=q <;>
        simp only [stopWithMarkers,hS,hP,ite_true,ite_false,run,observedRun,clipObserved,ih]

theorem observedRun_bind {B : Type*} (get : Q→V) (P : AnnotatedProgram Q V E A)
    (K : A→AnnotatedProgram Q V E B) :
    (P.bind K).observedRun get =
      ((P.observedRun get).1++((K (P.observedRun get).2).observedRun get).1,
        ((K (P.observedRun get).2).observedRun get).2) := by
  induction P with
  | stop a => rfl
  | emit e p ih => simp [bind,observedRun,ih]
  | ask q e next ih => simp [bind,observedRun,ih]

theorem observedRun_relabel (key : Q→K) (get : K→V) (P : AnnotatedProgram Q V E A) :
    (P.relabel key).observedRun get =
      (((P.observedRun (get∘key)).1.map (Sum.map id (fun p => (key p.1,p.2)))),
        (P.observedRun (get∘key)).2) := by
  induction P with
  | stop a => rfl
  | emit e p ih => simp [relabel,observedRun,ih]
  | ask q e next ih => simp [relabel,observedRun,ih]

theorem observedRun_readRecorded (get : Q→V) (read : Q→E) (qs : List Q) :
    (readRecorded read qs).observedRun get =
      (qs.map (fun q => .inr (q,read q)),qs.map fun q => (q,get q)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [readRecorded,observedRun,observedRun_bind,ih]

theorem measurableFibers_stopped_run [MeasurableSpace X] [Countable Q] [Countable E] [Countable A]
    [DecidableEq Q] [DecidableEq K] (kind : Q→K) (s : SeenMarkers Q K E)
    (P : AnnotatedProgram Q V E A) (get : X→Q→V)
    (h : MeasurableFibers (fun x => P.observedRun (get x))) :
    MeasurableFibers (fun x => (P.stopWithMarkers kind s).run (get x)) := by
  have hh := h.comp (fun z => clipObserved kind z.2 s z.1)
  simpa only [Function.comp_def,stopped_run_eq_clip] using hh

end JSP960.TrueFourCycle.AnnotatedProgram

