module

public import TrueFourCycleStoppedConflict
@[expose] public section

/-! The first-read change of variables can stop between eager reads
while retaining the physical invocation trace already emitted.
In particular the attempted alias contributes no enrollment. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open scoped List

variable {Q K V E A : Type*}

/-- An ask carries its geometric read marker. An emit is a purely
deterministic marker, for example a child invocation or root entry. -/
inductive AnnotatedProgram (Q V E A : Type*) where
  | stop : A → AnnotatedProgram Q V E A
  | emit : E → AnnotatedProgram Q V E A → AnnotatedProgram Q V E A
  | ask : Q → E → (V → AnnotatedProgram Q V E A) → AnnotatedProgram Q V E A

namespace AnnotatedProgram

def run (get : Q→V) : AnnotatedProgram Q V E A → List E×A
  | .stop a => ([],a)
  | .emit e next => let r := run get next; (e::r.1,r.2)
  | .ask q e next => let r := run get (next (get q)); (e::r.1,r.2)

def readProgram : AnnotatedProgram Q V E A → Program Q V (List E×A)
  | .stop a => .stop ([],a)
  | .emit e next => bind (readProgram next) (fun r => .stop (e::r.1,r.2))
  | .ask q e next => .ask q (fun v => bind (readProgram (next v)) (fun r => .stop (e::r.1,r.2)))

theorem readProgram_run (get : Q→V) (P : AnnotatedProgram Q V E A) :
    (P.readProgram.run get).2=P.run get := by
  induction P with
  | stop a => rfl
  | emit e next ih => simp [readProgram,run,run_bind,Program.run,ih]
  | ask q e next ih => simp [readProgram,run,run_bind,Program.run,ih]

abbrev Alias (Q E : Type*) := Q×Q×E

def stopBeforeAlias [DecidableEq Q] [DecidableEq K] (kind : Q→K) :
    Seen Q K → AnnotatedProgram Q V E A → AnnotatedProgram Q V E (A⊕Alias Q E)
  | _, .stop a => .stop (.inl a)
  | s, .emit e next => .emit e (stopBeforeAlias kind s next)
  | s, .ask q e next =>
      match s (kind q) with
      | none => .ask q e (fun v => stopBeforeAlias kind (remember s (kind q) q) (next v))
      | some r => if r=q then .ask q e (fun v => stopBeforeAlias kind s (next v))
        else .stop (.inr (r,q,e))

theorem alias_marker_next [DecidableEq Q] [DecidableEq K] (kind : Q→K)
    (get : Q→V) (s : Seen Q K) (P : AnnotatedProgram Q V E A)
    (r q : Q) (e : E) (h : ((P.stopBeforeAlias kind s).run get).2 = .inr (r,q,e)) :
    ((P.stopBeforeAlias kind s).run get).1++[e] <+: (P.run get).1 := by
  induction P generalizing s with
  | stop a => simp [stopBeforeAlias,run] at h
  | emit e' next ih =>
    simp only [stopBeforeAlias,run] at h ⊢
    exact (List.prefix_cons_inj e').mpr (ih s h)
  | ask q' e' next ih =>
    cases hS : s (kind q') with
    | none =>
      simp only [stopBeforeAlias,hS,run] at h ⊢
      exact (List.prefix_cons_inj e').mpr (ih _ _ h)
    | some r' =>
      by_cases hR : r'=q'
      · simp only [stopBeforeAlias,hS,hR,ite_true,run] at h ⊢
        exact (List.prefix_cons_inj e').mpr (ih _ _ h)
      · simp only [stopBeforeAlias,hS,hR,ite_false,run,Sum.inr.injEq,Prod.mk.injEq] at h ⊢
        rw [←h.2.2]
        exact ⟨(run get (next (get q'))).1,rfl⟩

def bind {B : Type*} : AnnotatedProgram Q V E A → (A→AnnotatedProgram Q V E B) →
    AnnotatedProgram Q V E B
  | .stop a, K => K a
  | .emit e p, K => .emit e (bind p K)
  | .ask q e next, K => .ask q e (fun v => bind (next v) K)

theorem run_bind {B : Type*} (get : Q→V) (P : AnnotatedProgram Q V E A)
    (K : A→AnnotatedProgram Q V E B) :
    (P.bind K).run get =
      ((P.run get).1++((K (P.run get).2).run get).1,((K (P.run get).2).run get).2) := by
  induction P with
  | stop a => rfl
  | emit e p ih => simp [bind,run,ih]
  | ask q e next ih => simp [bind,run,ih]

def readRecorded (read : Q→E) : List Q→AnnotatedProgram Q V E (List (Q×V))
  | [] => .stop []
  | q::qs => .ask q (read q) (fun v => (readRecorded read qs).bind (fun rest => .stop ((q,v)::rest)))

theorem run_readRecorded (get : Q→V) (read : Q→E) (qs : List Q) :
    (readRecorded read qs).run get = (qs.map read,qs.map fun q => (q,get q)) := by
  induction qs with
  | nil => rfl
  | cons q qs ih => simp [readRecorded,run,run_bind,ih]

end AnnotatedProgram
end JSP960.TrueFourCycle

