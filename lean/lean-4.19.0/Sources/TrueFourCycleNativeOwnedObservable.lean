module

public import TrueFourCycleAnnotatedObservableStop
@[expose] public section

/-! Measurability of the concrete marked-history kernel. The old
physical record and the proposed but unread address are recovered
from a finite transcript, not a conditioning operation. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival.Actual JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory
open scoped List
noncomputable section

variable {O C V : Type*} [LinearOrder V]

def tagTimedAction : Action C O→Observed O (Action C O)
  | .read c o => .inr (o,.read c o)
  | .invoke c o => .inl (.invoke c o)

theorem annotatedTimedBatch_observed (get : O→V) (child : O→V→EventScanner C O V)
    (c : C) (t : V) (ls : List (O×V))
    (hChild : ∀ o v,(child o v).observedRun get=(((child o v).run get).1.map tagTimedAction,
      ((child o v).run get).2)) :
    (annotatedTimedBatch child c t ls).observedRun get =
      (((annotatedTimedBatch child c t ls).run get).1.map tagTimedAction,
        ((annotatedTimedBatch child c t ls).run get).2) := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    rcases p with ⟨o,v⟩
    by_cases h : v<t
    · cases hb : ((child o v).run get).2 <;>
        simp [annotatedTimedBatch,AnnotatedProgram.run,AnnotatedProgram.run_bind,
          observedRun,observedRun_bind,h,hb,ih,hChild,tagTimedAction,List.map_append]
    · simp [annotatedTimedBatch,h,ih]

theorem annotatedTimed_observed (get : O→V) (catalog : C→List O) (next : O→C)
    (k : ℕ) (c : C) (t : V) :
    (annotatedTimed catalog next k c t).observedRun get =
       ((timed get catalog next k c t).1.map tagTimedAction,(timed get catalog next k c t).2) := by
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    simp only [annotatedTimed,observedRun_bind,observedRun_readRecorded,
      AnnotatedProgram.run_bind,annotatedTimedBatch_observed,
      annotatedTimedBatch_runs,annotatedTimed_runs,timed,InvocationProgram.ordered,
      List.map_append,List.map_map,Function.comp_def,tagTimedAction]
    rw [annotatedTimedBatch_observed]
    · simp only [annotatedTimedBatch_runs,annotatedTimed_runs]
    · intro o v
      rw [ih,annotatedTimed_runs]

variable {g : Graph} {os : List Offer} {Rep X : Type*}
    [Fintype O] [Countable C] [Countable Rep] [MeasurableSpace X]

local instance : Countable Offer :=
  Function.Injective.countable (f:=fun a : Offer => (a.a,a.b,a.c))
    (by intro a b h; cases a; cases b; simp_all)

omit [Countable Rep] in
private theorem ownedTimedJob_observed_fibers (P : Presentation O C g os) (core : Finset Offer)
    (owner : O→Edge) (D : ℕ) (J : OwnedTimedJob O C Rep) (get : X→PhysicalOwnedKey Rep→ℝ)
    (hGet : ∀ u,Measurable (fun x => get x u)) :
    MeasurableFibers (fun x => (ownedTimedJob P core owner D J).observedRun (get x)) := by
  let key := fun o => coreOwnedClockKey core (P.kind o) (owner o) (J.slot o)
  let user := fun x o => get x (key o)
  have hCore := timed_fibers user (fun o => hGet (key o)) P.catalog P.next
    D J.root (fun _=>J.horizon) measurable_const
  have h := hCore.comp (fun e => ((e.1.map tagTimedAction).map (Sum.map id (fun p => (key p.1,p.2))),e.2))
  simpa only [ownedTimedJob,observedRun_relabel,annotatedTimed_observed,key,user,Function.comp_def] using h

theorem ownedTimedHistory_observed_fibers (P : Presentation O C g os) (core : Finset Offer)
    (owner : O→Edge) (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (get : X→PhysicalOwnedKey Rep→ℝ) (hGet : ∀ u,Measurable (fun x => get x u)) :
    MeasurableFibers (fun x => (ownedTimedHistory P core owner D Js).observedRun (get x)) := by
  induction Js with
  | nil => exact MeasurableFibers.const ([],())
  | cons J Js ih =>
    let chunk (x : X) := (ownedTimedJob P core owner D J).observedRun (get x)
    let after (x : X) := (ownedTimedHistory P core owner D Js).observedRun (get x)
    have hJ : MeasurableFibers chunk := ownedTimedJob_observed_fibers P core owner D J get hGet
    have h := hJ.select (fun a x => (a.1++(after x).1,(after x).2))
      (fun a => ih.comp (fun b => (a.1++b.1,b.2)))
    simpa only [ownedTimedHistory,observedRun_bind,chunk,after,Function.comp_def] using h

end
end JSP960.TrueFourCycle

