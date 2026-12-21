module

public import TrueFourCycleAnnotatedFirstAlias
public import TrueFourCyclePreplantedAliasSupport
@[expose] public section

/-! Exact instrumented timed scanners. Unlike a terminal chronology
readout, the instrumented one retains all genuine physical invocations
when the next logical clock is rejected as an alias. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
open scoped List

abbrev EventScanner (C O V : Type*) := AnnotatedProgram O V (Action C O) Bool

variable {O C V : Type*} [LinearOrder V]

def annotatedTimedBatch (child : O→V→EventScanner C O V) (c : C) (t : V) :
    List (O×V)→EventScanner C O V
  | [] => .stop true
  | (o,v)::rest =>
      if v<t then .emit (.invoke c o) ((child o v).bind (fun a =>
        if a then .stop false else annotatedTimedBatch child c t rest))
      else annotatedTimedBatch child c t rest

theorem annotatedTimedBatch_runs (get : O→V) (child : O→V→EventScanner C O V)
    (c : C) (t : V) (ls : List (O×V)) :
    (annotatedTimedBatch child c t ls).run get = timedBatch (fun o v => (child o v).run get) c t ls := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    rcases p with ⟨o,v⟩
    by_cases h : v<t
    · cases hb : ((child o v).run get).2 <;>
        simp [annotatedTimedBatch,AnnotatedProgram.run,AnnotatedProgram.run_bind,timedBatch,h,hb,ih]
    · simp [annotatedTimedBatch,timedBatch,h,ih]

def annotatedTimed (catalog : C→List O) (next : O→C) :
    ℕ→C→V→EventScanner C O V
  | 0,_,_ => .stop true
  | k+1,c,t => (AnnotatedProgram.readRecorded (Action.read c) (catalog c)).bind fun xs =>
      annotatedTimedBatch (fun o v => annotatedTimed catalog next k (next o) v)
        c t (xs.mergeSort (fun a b => decide (a.2≤b.2)))

theorem annotatedTimed_runs (get : O→V) (catalog : C→List O) (next : O→C)
    (k : ℕ) (c : C) (t : V) :
    (annotatedTimed catalog next k c t).run get = timed get catalog next k c t := by
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    simp only [annotatedTimed,AnnotatedProgram.run_bind,AnnotatedProgram.run_readRecorded,
      annotatedTimedBatch_runs,ih,timed,ordered]

def annotatedMixed (catalog : C→List O) (next : O→C) (fuel : ℕ) :
    List (C×V)→AnnotatedProgram O V (Action C O) (List Bool)
  | [] => .stop []
  | J::Js => (annotatedTimed catalog next fuel J.1 J.2).bind fun q =>
      (annotatedMixed catalog next fuel Js).bind (fun qs => .stop (q::qs))

theorem annotatedMixed_runs (get : O→V) (catalog : C→List O) (next : O→C)
    (fuel : ℕ) (Js : List (C×V)) :
    (annotatedMixed catalog next fuel Js).run get =
      (Js.flatMap (fun J => (timed get catalog next fuel J.1 J.2).1),
        Js.map (fun J => (timed get catalog next fuel J.1 J.2).2)) := by
  induction Js with
  | nil => rfl
  | cons J Js ih =>
    simp only [annotatedMixed,AnnotatedProgram.run_bind,annotatedTimed_runs,ih,
      AnnotatedProgram.run,List.flatMap_cons,List.map_cons,List.append_nil]

end JSP960.TrueFourCycle

