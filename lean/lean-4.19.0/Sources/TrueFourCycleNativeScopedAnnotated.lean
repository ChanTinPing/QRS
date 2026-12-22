module

public import TrueFourCycleNativePredictableCoordInjective
public import TrueFourCycleGeometryAndTypeOwnerStop
public import TrueFourCycleNativeFrozenStages
@[expose] public section

/-! The actual mixed scanner with a fixed, before-read scoped
logical key. On the physical array this is exactly the original
literal scanner; on independent scoped tapes the same geometry
can be stopped and compared by trace permutations. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory JSP960.BookPrivateCavity
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}

abbrev ScopeKeys (g : Graph) (os : List Offer) (B : ℕ) (ban : Finset Offer) (Rep : Type*) :=
  ScopedReplayClock g os B ban Rep
abbrev RealKeys (os : List Offer) (Rep : Type*) := OfferType os×Rep

local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _
local instance : DecidableEq (RealKeys os Rep) := Classical.decEq _

def scopedStageClock (seed : Finset Edge) (ban : Finset Offer)
    (J : PhysicalTimedStage (Call Root g os B) Rep) (o : Address Root g os B) :
    ScopeKeys g os B ban Rep :=
  predictableScopedReplayClock seed ban o (J.select o.2.val)

def scopedTimedHistory (seed : Finset Edge) (ban : Finset Offer) (D : ℕ) :
    List (PhysicalTimedStage (Call Root g os B) Rep) →
    AnnotatedProgram (ScopeKeys g os B ban Rep) ℝ
      (Action (Call Root g os B) (Address Root g os B)) Unit
  | [] => .stop ()
  | J::Js => ((annotatedTimed catalog nextCall D J.root J.horizon).relabel
      (scopedStageClock seed ban J)).bind (fun _=>scopedTimedHistory seed ban D Js)

def fromScopedStage (seed : Finset Edge) (ban : Finset Offer)
    (x : ScopeKeys g os B ban Rep→ℝ) (J : PhysicalTimedStage (Call Root g os B) Rep) :
    MixedJob (Address Root g os B) (Call Root g os B) ℝ :=
  ⟨x∘scopedStageClock seed ban J,J.root,J.horizon⟩

theorem scopedTimedHistory_run_is_actual_mixed
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (x : ScopeKeys g os B ban Rep→ℝ) :
    ((scopedTimedHistory seed ban D Js).run x).1 =
      mixedTrace (actualPresentation Root g os B hinit) D (Js.map (fromScopedStage seed ban x)) := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [scopedTimedHistory,List.map_cons,run_bind,relabel_runs,annotatedTimed_runs,ih,
      mixedTrace,mixedJobTrace,fromScopedStage]
    rfl

theorem scopedTimedHistory_physical_is_original
    (hinit : ∀ T∈os,Eligible g T)
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep)) (x : RealKeys os Rep→ℝ) :
    ((scopedTimedHistory seed ban D Js).run (x∘scopedReplayClockPhysical ban)).1 =
      mixedTrace (actualPresentation Root g os B hinit) D
        (Js.map (fun j=>j.actual (actualPresentation Root g os B hinit) (fun T r=>
          if hT : T∈os.toFinset then x (⟨T,hT⟩,r) else 0))) := by
  classical
  rw [scopedTimedHistory_run_is_actual_mixed hinit]
  congr 1
  apply List.map_congr_left
  intro J _
  unfold fromScopedStage PhysicalTimedStage.actual
  congr 1
  funext o
  simp only [Function.comp_apply,scopedStageClock,predictableScopedReplayClock_physical]
  change x (o.2,J.select o.2.val) =
    if ho : o.2.val∈os.toFinset then x (⟨o.2.val,ho⟩,J.select o.2.val) else 0
  rw [dite_eq_left o.2.property]

def isScopedCatalogRead (seed : Finset Edge) (ban : Finset Offer)
    (q : ScopeKeys g os B ban Rep) (e : Action (Call Root g os B) (Address Root g os B)) : Prop :=
  ∃ c o,o∈catalog c ∧ e=.read c o ∧ q=predictableScopedReplayClock seed ban o q.2

theorem scopedTimedHistory_allAsks
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep)) :
    AllAsks (isScopedCatalogRead seed ban) (scopedTimedHistory seed ban D Js) := by
  induction Js with
  | nil => trivial
  | cons J Js ih =>
    have h := (annotatedTimed_all_catalogReads catalog nextCall D J.root J.horizon).relabel
      (scopedStageClock seed ban J) (ok':=isScopedCatalogRead seed ban)
      (fun o e ⟨c,hc,he⟩ => ⟨c,o,hc,he,rfl⟩)
    exact h.bind (fun _=>ih)

theorem scopedTimedHistory_observable {X : Type*} [MeasurableSpace X]
    [Fintype Root] [Fintype Rep]
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (get : X→ScopeKeys g os B ban Rep→ℝ) (hGet : ∀ q,Measurable (fun x=>get x q)) :
    MeasurableFibers (fun x=>(scopedTimedHistory seed ban D Js).observedRun (get x)) := by
  induction Js with
  | nil => exact MeasurableFibers.const ([],())
  | cons J Js ih =>
    let k := scopedStageClock seed ban J
    let u (x : X) (o : Address Root g os B) := get x (k o)
    let head (x : X) := ((annotatedTimed catalog nextCall D J.root J.horizon).relabel k).observedRun (get x)
    let tail (x : X) := (scopedTimedHistory seed ban D Js).observedRun (get x)
    have hM := timed_fibers u (fun o=>hGet (k o)) catalog nextCall D J.root
      (fun _=>J.horizon) measurable_const
    have hHead : MeasurableFibers head := by
      have h := hM.comp (fun e=>((e.1.map tagTimedAction).map (Sum.map id (fun p=>(k p.1,p.2))),e.2))
      simpa only [head,observedRun_relabel,annotatedTimed_observed,u,Function.comp_def] using h
    have hBoth := hHead.select (fun a x => (a.1++(tail x).1,(tail x).2))
      (fun a=>ih.comp (fun b=>(a.1++b.1,b.2)))
    simpa only [scopedTimedHistory,observedRun_bind,head,tail,k,Function.comp_def] using hBoth

theorem scopedTimedHistory_geometry_signed_transport
    [Fintype Root] [Fintype Rep]
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (guard : List (Action (Call Root g os B) (Address Root g os B)) →
       Action (Call Root g os B) (Address Root g os B)→Bool)
    (score : List (Action (Call Root g os B) (Address Root g os B))×
      ((Unit⊕Action (Call Root g os B) (Address Root g os B))⊕
        ((ScopeKeys g os B ban Rep×Action (Call Root g os B) (Address Root g os B))×
          (ScopeKeys g os B ban Rep×Action (Call Root g os B) (Address Root g os B))))→ℝ) :
    let Q := ScopeKeys g os B ban Rep
    let K := RealKeys os Rep
    let S := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).stopWithMarkers
      (scopedReplayClockPhysical ban) (fun _=>none)
    (∫ x : Tape Q K ℝ,score (S.run (fun q=>x (.inr (scopedReplayClockPhysical ban q))))
      ∂PriorityClockLaw.clockMeasure clockMeasure) =
      ∫ x : Tape Q K ℝ,score (S.run (fun q=>x (.inl q))) ∂PriorityClockLaw.clockMeasure clockMeasure := by
  classical
  intro Q K S
  let : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let P := scopedTimedHistory seed ban D Js
  have hL : MeasurableFibers (fun x : Tape Q K ℝ=>P.observedRun (fun q=>x (.inl q))) :=
    scopedTimedHistory_observable seed ban D Js _ (fun _=>measurable_pi_apply _)
  have hR : MeasurableFibers (fun x : Tape Q K ℝ=>P.observedRun (fun q=>x (.inr (scopedReplayClockPhysical ban q)))) :=
    scopedTimedHistory_observable seed ban D Js _ (fun _=>measurable_pi_apply _)
  exact exact_stopped_signed_of_full_observed_fibers clockMeasure (scopedReplayClockPhysical ban)
    (P.stopAtMarkerGuard guard []) score (marker_guard_preserves_fibers guard _ [] P hR)
    (marker_guard_preserves_fibers guard _ [] P hL)

end
end JSP960.TrueFourCycle

