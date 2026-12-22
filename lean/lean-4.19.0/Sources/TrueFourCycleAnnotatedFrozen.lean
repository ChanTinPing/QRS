module

public import TrueFourCycleAnnotatedMeasuredTransfer
@[expose] public section

/-! Pinning a charged core coordinate substitutes its fixed value but
does not delete its chronological geometric marker. On either side
of the coupling the untouched clock bank stays an iid product law. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q K V E A X : Type*}

def freezeAnnotated (pins : Q→Option V) : AnnotatedProgram Q V E A→AnnotatedProgram Q V E A
  | .stop a => .stop a
  | .emit e next => .emit e (freezeAnnotated pins next)
  | .ask q e next =>
      match pins q with
      | some v => .emit e (freezeAnnotated pins (next v))
      | none => .ask q e (fun v=>freezeAnnotated pins (next v))

def frozenGet (pins : Q→Option V) (get : Q→V) (q : Q) : V := (pins q).getD (get q)

def freezeObservation (pins : Q→Option V) : Observed Q E→Observed Q E
  | .inl e => .inl e
  | .inr (q,e) => if (pins q).isSome then .inl e else .inr (q,e)

theorem freezeAnnotated_run (pins : Q→Option V) (get : Q→V) (P : AnnotatedProgram Q V E A) :
    (P.freezeAnnotated pins).run get=P.run (frozenGet pins get) := by
  induction P with
  | stop a => rfl
  | emit e next ih => simp only [freezeAnnotated,run,ih]
  | ask q e next ih =>
    cases hp : pins q <;> simp only [freezeAnnotated,hp,frozenGet,Option.getD_some,Option.getD_none,run,ih]

theorem freezeAnnotated_observed (pins : Q→Option V) (get : Q→V) (P : AnnotatedProgram Q V E A) :
    (P.freezeAnnotated pins).observedRun get =
      (((P.observedRun (frozenGet pins get)).1.map (freezeObservation (E:=E) pins)),
        (P.observedRun (frozenGet pins get)).2) := by
  induction P with
  | stop a => rfl
  | emit e next ih => simp only [freezeAnnotated,observedRun,ih,List.map_cons,freezeObservation]
  | ask q e next ih =>
    cases hp : pins q <;>
      simp only [freezeAnnotated,hp,frozenGet,Option.getD_some,Option.getD_none,observedRun,ih,
        List.map_cons,freezeObservation,Option.isSome_none,Option.isSome_some,
        Bool.false_eq_true,ite_false,ite_true]

theorem freezeAnnotated_observed_fibers [MeasurableSpace X] [Countable Q] [Countable E] [Countable A]
    (pins : Q→Option V) (get : X→Q→V) (P : AnnotatedProgram Q V E A)
    (h : MeasurableFibers (fun x => P.observedRun (frozenGet pins (get x)))) :
    MeasurableFibers (fun x => (P.freezeAnnotated pins).observedRun (get x)) := by
  have h₁ := h.comp (fun z => (z.1.map (freezeObservation pins),z.2))
  simpa only [Function.comp_def,freezeAnnotated_observed] using h₁

theorem frozen_exact_stopped_signed_of_full_fibers [Fintype Q] [Fintype K]
    [Countable E] [Countable A] [DecidableEq Q] [DecidableEq K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (kind : Q→K)
    (P : AnnotatedProgram Q ℝ E A) (pins : K→Option ℝ)
    (score : List E×(A⊕((Q×E)×(Q×E)))→ℝ)
    (hPhysical : MeasurableFibers (fun x : Tape Q K ℝ => P.observedRun
      (frozenGet (pins∘kind) (fun q=>x (.inr (kind q))))))
    (hLogical : MeasurableFibers (fun x : Tape Q K ℝ => P.observedRun
      (frozenGet (pins∘kind) (fun q=>x (.inl q))))) :
    let S := (P.freezeAnnotated (pins∘kind)).stopWithMarkers kind (fun _=>none)
    (∫ x : Tape Q K ℝ,score (S.run (fun q=>x (.inr (kind q)))) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape Q K ℝ,score (S.run (fun q=>x (.inl q))) ∂(PriorityClockLaw.clockMeasure μ) :=
  exact_stopped_signed_of_full_observed_fibers μ kind (P.freezeAnnotated (pins∘kind)) score
    (freezeAnnotated_observed_fibers _ _ _ hPhysical)
    (freezeAnnotated_observed_fibers _ _ _ hLogical)

end JSP960.TrueFourCycle.AnnotatedProgram

