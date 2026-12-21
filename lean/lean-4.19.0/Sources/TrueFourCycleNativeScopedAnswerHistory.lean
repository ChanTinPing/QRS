module

public import TrueFourCycleNativeGenuineEffectiveStopLaw
@[expose] public section

/-! Keep every actual stage's Boolean answer in the guarded
history. Erasing the answer vector preserves the literal programs,
geometric stop and first alias marker; it is not a comparison of
answer distributions inferred only from the exposed labels. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

variable {Q K V E A B' C' : Type*}

def AnnotatedProgram.mapOutcome (f : A→B') : AnnotatedProgram Q V E A→AnnotatedProgram Q V E B'
  | .stop a => .stop (f a)
  | .emit e P => .emit e (P.mapOutcome f)
  | .ask q e P => .ask q e (fun v=>(P v).mapOutcome f)

theorem AnnotatedProgram.mapOutcome_run
    (f : A→B') (P : AnnotatedProgram Q V E A) (x : Q→V) :
    (P.mapOutcome f).run x=((P.run x).1,f (P.run x).2) := by
  induction P with
  | stop _ => rfl
  | emit e p ih => simp [mapOutcome,run,ih]
  | ask q e p ih => simp [mapOutcome,run,ih]

theorem AnnotatedProgram.mapOutcome_observed_run
    (f : A→B') (P : AnnotatedProgram Q V E A) (x : Q→V) :
    (P.mapOutcome f).observedRun x=((P.observedRun x).1,f (P.observedRun x).2) := by
  induction P with
  | stop _ => rfl
  | emit e p ih => simp [mapOutcome,observedRun,ih]
  | ask q e p ih => simp [mapOutcome,observedRun,ih]

theorem AnnotatedProgram.mapOutcome_bind
    (f : B'→C') (P : AnnotatedProgram Q V E A) (g : A→AnnotatedProgram Q V E B') :
    (P.bind g).mapOutcome f=P.bind (fun a=>(g a).mapOutcome f) := by
  induction P with
  | stop _ => rfl
  | emit e p ih => simp [mapOutcome,bind,ih]
  | ask q e p ih => simp [mapOutcome,bind,ih]

theorem AnnotatedProgram.mapOutcome_mapOutcome
    (f : A→B') (h : B'→C') (P : AnnotatedProgram Q V E A) :
    (P.mapOutcome f).mapOutcome h=P.mapOutcome (h∘f) := by
  induction P with
  | stop _ => rfl
  | emit e p ih => simp [mapOutcome,ih]
  | ask q e p ih => simp [mapOutcome,ih]

theorem AnnotatedProgram.mapOutcome_markerGuard
    (f : A→B') (P : AnnotatedProgram Q V E A) (guard : List E→E→Bool) (pre : List E) :
    (P.mapOutcome f).stopAtMarkerGuard guard pre =
      (P.stopAtMarkerGuard guard pre).mapOutcome (Sum.map f id) := by
  induction P generalizing pre with
  | stop _ => rfl
  | emit e p ih =>
    cases h : guard pre e <;> simp [mapOutcome,stopAtMarkerGuard,h,ih]
  | ask q e p ih =>
    cases h : guard pre e <;> simp [mapOutcome,stopAtMarkerGuard,h,ih]

theorem AnnotatedProgram.mapOutcome_stopWithMarkers [DecidableEq Q] [DecidableEq K]
    (f : A→B') (P : AnnotatedProgram Q V E A) (kind : Q→K) (seen : SeenMarkers Q K E) :
    (P.mapOutcome f).stopWithMarkers kind seen =
      (P.stopWithMarkers kind seen).mapOutcome (Sum.map f id) := by
  induction P generalizing seen with
  | stop _ => rfl
  | emit e p ih => simp [mapOutcome,stopWithMarkers,ih]
  | ask q e p ih =>
    cases h : seen (kind q) with
    | none => simp [mapOutcome,stopWithMarkers,h,ih]
    | some t =>
      obtain ⟨r,u⟩ := t
      by_cases he : r=q <;> simp [mapOutcome,stopWithMarkers,h,he,ih]

variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _
local instance : DecidableEq (RealKeys os Rep) := Classical.decEq _

def scopedCatalogueAnswerHistory
    (cat : Call Root g os B→List (Address Root g os B))
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ) :
    List (PhysicalTimedStage (Call Root g os B) Rep) →
    AnnotatedProgram (ScopeKeys g os B ban Rep) ℝ
      (Action (Call Root g os B) (Address Root g os B)) (List Bool)
  | [] => .stop []
  | J::Js => ((annotatedTimed cat nextCall D J.root J.horizon).relabel
      (scopedStageClock seed ban J)).bind (fun a=>
        (scopedCatalogueAnswerHistory cat seed ban D Js).mapOutcome (List.cons a))

theorem scoped_catalogue_answer_history_erase
    (cat : Call Root g os B→List (Address Root g os B))
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep)) :
    (scopedCatalogueAnswerHistory cat seed ban D Js).mapOutcome (fun _=>())=
      scopedCatalogueHistory cat seed ban D Js := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [scopedCatalogueAnswerHistory,scopedCatalogueHistory,mapOutcome_bind,mapOutcome_mapOutcome]
    simp only [Function.comp_def,ih]

theorem scoped_catalogue_answer_history_observable {X : Type*} [MeasurableSpace X]
    [Fintype Root] [Fintype Rep] (cat : Call Root g os B→List (Address Root g os B))
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (get : X→ScopeKeys g os B ban Rep→ℝ) (hGet : ∀ q,Measurable (fun x=>get x q)) :
    MeasurableFibers (fun x=>(scopedCatalogueAnswerHistory cat seed ban D Js).observedRun (get x)) := by
  induction Js with
  | nil => exact MeasurableFibers.const ([],[])
  | cons J Js ih =>
    let k := scopedStageClock seed ban J
    let u (x : X) (o : Address Root g os B) := get x (k o)
    let head (x : X) := ((annotatedTimed cat nextCall D J.root J.horizon).relabel k).observedRun (get x)
    let tail (x : X) := (scopedCatalogueAnswerHistory cat seed ban D Js).observedRun (get x)
    have hM := timed_fibers u (fun o=>hGet (k o)) cat nextCall D J.root
      (fun _=>J.horizon) measurable_const
    have hHead : MeasurableFibers head := by
      have hh := hM.comp (fun e=>((e.1.map tagTimedAction).map (Sum.map id (fun p=>(k p.1,p.2))),e.2))
      simpa only [head,observedRun_relabel,annotatedTimed_observed,u,Function.comp_def] using hh
    have hBoth := hHead.select (fun a x=>(a.1++(tail x).1,a.2::(tail x).2))
      (fun a=>ih.comp (fun b=>(a.1++b.1,a.2::b.2)))
    simpa only [scopedCatalogueAnswerHistory,observedRun_bind,mapOutcome_observed_run,head,tail,k,
      Function.comp_def] using hBoth

end
end JSP960.TrueFourCycle

