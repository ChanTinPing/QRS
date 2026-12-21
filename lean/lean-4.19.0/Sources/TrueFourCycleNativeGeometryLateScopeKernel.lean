module

public import TrueFourCycleNativeGenuineEffectiveStopLaw
public import TrueFourCycleStoppedProductKernel
@[expose] public section

/-! Exact product law of the still-unread full private coordinates
in a fixed stopped cell. A selected scope excludes complete tapes,
not just root-level clocks. The restriction is on the old
transcript and its actual read coordinates only. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.Eager JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity MeasureTheory
open AnnotatedProgram
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {Q V E A X : Type*}

theorem AnnotatedProgram.AllAsks.has_event_of_read
    {P : AnnotatedProgram Q V E A} {valid : Q→E→Prop} (h : AllAsks valid P)
    (get : Q→V) {q : Q} (hq : q∈(P.readProgram.run get).1) :
    ∃ e∈(P.run get).1,valid q e := by
  rw [projected_readProgram_reads] at hq
  induction P with
  | stop _ => simp [queryProgram,Program.run] at hq
  | emit e P ih =>
    obtain ⟨v,hv,hv'⟩ := ih h hq
    exact ⟨v,List.mem_cons_of_mem _ hv,hv'⟩
  | ask q' e P ih =>
    simp only [queryProgram,Program.run,List.mem_cons] at hq
    rcases hq with rfl|hM
    · exact ⟨e,List.mem_cons_self,h.1⟩
    · obtain ⟨v,hv,hv'⟩ := ih (get q') (h.2 _) hM
      exact ⟨v,List.mem_cons_of_mem _ hv,hv'⟩

def AnnotatedProgram.observedEvents (xs : List (Observed Q E)) : List E :=
  xs.map (Sum.elim id Prod.snd)

theorem AnnotatedProgram.observedRun_to_run (P : AnnotatedProgram Q V E A) (get : Q→V) :
    (observedEvents (P.observedRun get).1,(P.observedRun get).2)=P.run get := by
  induction P with
  | stop _ => rfl
  | emit e p ih =>
    simpa only [observedEvents,observedRun,run,List.map_cons,Sum.elim_inl,id_eq] using
      congrArg (fun r : List E×A=>(e::r.1,r.2)) ih
  | ask q e p ih =>
    simpa only [observedEvents,observedRun,run,List.map_cons,Sum.elim_inr] using
      congrArg (fun r : List E×A=>(e::r.1,r.2)) (ih (get q))

theorem AnnotatedProgram.readProgram_measurable_from_observed
    [MeasurableSpace X] [Countable Q] [Countable E] [Countable A]
    (P : AnnotatedProgram Q V E A) (get : X→Q→V)
    (h : MeasurableFibers (fun x=>P.observedRun (get x))) :
    MeasurableFibers (fun x=>P.readProgram.run (get x)) := by
  have hEq (x : X) : P.readProgram.run (get x) =
      let out := P.observedRun (get x)
      (observedQueries out.1,(observedEvents out.1,out.2)) := by
    apply Prod.ext
    · rw [projected_readProgram_reads,projected_observed_queries]
    · rw [readProgram_run]
      exact (P.observedRun_to_run (get x)).symm
  simpa only [Function.comp_def,←hEq] using h.comp
    (fun z=>(observedQueries z.1,(observedEvents z.1,z.2)))

variable {Root Rep : Type*} {g : Graph} {os : List Offer} {B : ℕ}
local instance (ban : Finset Offer) : DecidableEq (ScopeKeys g os B ban Rep) := Classical.decEq _

def outsideLateScopes [Fintype Rep] (ban : Finset Offer) (late : Finset (HostEdge g)) :
    Finset (ScopeKeys g os B ban Rep) := by
  classical
  exact Finset.univ.filter (fun q=>match q.1 with
    | .inl _ => True
    | .inr (e,_) => e∉late)

set_option maxHeartbeats 2200000 in
theorem geometry_stop_fixed_late_scope_kernel [Fintype Root] [Fintype Rep]
    (seed : Finset Edge) (ban : Finset Offer) (D : ℕ)
    (Js : List (PhysicalTimedStage (Call Root g os B) Rep))
    (guard : List (Action (Call Root g os B) (Address Root g os B)) →
      Action (Call Root g os B) (Address Root g os B)→Bool)
    (late : Finset (HostEdge g))
    (accept : List (Action (Call Root g os B) (Address Root g os B))×
      (Unit⊕Action (Call Root g os B) (Address Root g os B))→Prop) :
    let P := ((scopedTimedHistory seed ban D Js).stopAtMarkerGuard guard []).readProgram
    let r := outsideLateScopes (os:=os) (B:=B) (Rep:=Rep) ban late
    let read := fun q=>q∈r
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ScopeKeys g os B ban Rep=>ℝ) read
    ((PriorityClockLaw.clockMeasure clockMeasure).restrict (stoppedScopeCell P r (fun z=>accept z.2))).map split =
      ((Measure.pi (fun _ : {o : ScopeKeys g os B ban Rep // read o} => clockMeasure)).restrict
        (stoppedScopeLocal P r (fun z=>accept z.2))).prod
        (Measure.pi (fun _ : {o : ScopeKeys g os B ban Rep // ¬read o} => clockMeasure)) := by
  classical
  intro P r read split
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  let U := scopedTimedHistory seed ban D Js
  have hRead : MeasurableFibers (P.run : (ScopeKeys g os B ban Rep→ℝ)→_) :=
    (U.stopAtMarkerGuard guard []).readProgram_measurable_from_observed (fun x=>x)
      (marker_guard_preserves_fibers guard _ [] U
        (scopedTimedHistory_observable seed ban D Js (fun x=>x) (fun q=>measurable_pi_apply q)))
  exact stopped_program_product_kernel P r (fun z=>accept z.2) hRead clockMeasure

end
end JSP960.TrueFourCycle

