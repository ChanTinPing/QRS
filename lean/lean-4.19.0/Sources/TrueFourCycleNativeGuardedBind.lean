module

public import TrueFourCycleNativeScopeExactGeometry
@[expose] public section

/-! Composition of an honestly stopped transcript. The second
phase is entered only on a completed first phase, with the
first phase's emitted log added to its inherited prefix. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open scoped List
variable {Q R E V A B : Type*}

theorem markerGuard_bind_run
    (guard : List E→E→Bool) (get : Q→V) (pre : List E)
    (P : AnnotatedProgram Q V E A) (f : A→AnnotatedProgram Q V E B) :
    ((P.bind f).stopAtMarkerGuard guard pre).run get =
      let h := (P.stopAtMarkerGuard guard pre).run get
      match h.2 with
      | .inr e => (h.1,.inr e)
      | .inl a =>
        let j := ((f a).stopAtMarkerGuard guard (pre++h.1)).run get
        (h.1++j.1,j.2) := by
  induction P generalizing pre with
  | stop a => simp [bind,stopAtMarkerGuard,run]
  | emit e p ih =>
    cases h : guard pre e
    · simp only [bind,stopAtMarkerGuard,h,if_false,Bool.false_eq_true,run,ih]
      cases h2 : ((p.stopAtMarkerGuard guard (pre++[e])).run get).2 <;>
        simp [h2,List.append_assoc]
    · simp [bind,stopAtMarkerGuard,h,run]
  | ask q e p ih =>
    cases h : guard pre e
    · simp only [bind,stopAtMarkerGuard,h,if_false,Bool.false_eq_true,run,ih]
      cases h2 : (((p (get q)).stopAtMarkerGuard guard (pre++[e])).run get).2 <;>
        simp [h2,List.append_assoc]
    · simp [bind,stopAtMarkerGuard,h,run]

theorem markerGuard_relabel_run
    (guard : List E→E→Bool) (get : R→V) (pre : List E)
    (key : Q→R) (P : AnnotatedProgram Q V E A) :
    ((P.relabel key).stopAtMarkerGuard guard pre).run get =
      (P.stopAtMarkerGuard guard pre).run (get∘key) := by
  induction P generalizing pre with
  | stop _ => rfl
  | emit e p ih =>
    cases h : guard pre e <;> simp [relabel,stopAtMarkerGuard,run,h,ih]
  | ask q e p ih =>
    cases h : guard pre e <;> simp [relabel,stopAtMarkerGuard,run,h,ih]

theorem first_stopped_bind_log_subset
    (guard : List E→E→Bool) (get : Q→V) (pre : List E)
    (P : AnnotatedProgram Q V E A) (f : A→AnnotatedProgram Q V E B) :
    ((P.stopAtMarkerGuard guard pre).run get).1⊆
      (((P.bind f).stopAtMarkerGuard guard pre).run get).1 := by
  rw [markerGuard_bind_run]
  cases h : ((P.stopAtMarkerGuard guard pre).run get).2
  · simp only [h]
    exact fun _ h=>List.mem_append_left _ h
  · simp only [h]
    exact fun _ h=>h

end JSP960.TrueFourCycle.AnnotatedProgram

