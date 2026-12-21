module

public import TrueFourCycleNativeOwnedConeStop
public import TrueFourCycleUnreadFirst
@[expose] public section

/-! Erasing physical-only markers sends the stopped reverse replay to
the existing first-read query program without changing a single
queried coordinate. Stop retains a completed action log but leaves
the rejected alias unread. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
variable {Q K V E A : Type*}

def queryProgram : AnnotatedProgram Q V E A→Program Q V A
  | .stop a => .stop a
  | .emit _ p => queryProgram p
  | .ask q _ next => .ask q (fun v => queryProgram (next v))

def eraseMarkers (s : SeenMarkers Q K E) : Seen Q K := fun k => (s k).map Prod.fst

theorem eraseMarkers_remember [DecidableEq K] (s : SeenMarkers Q K E) (k : K) (q : Q) (e : E) :
    eraseMarkers (rememberMarker s k q e) = remember (eraseMarkers s) k q := by
  funext j
  by_cases hj : j=k <;> simp [eraseMarkers,rememberMarker,remember,Function.update_apply,hj]

def stripAlias : (A⊕((Q×E)×(Q×E)))→(A⊕(Q×Q))
  | .inl a => .inl a
  | .inr (r,q) => .inr (r.1,q.1)

theorem stopped_queryProgram_exact [DecidableEq Q] [DecidableEq K] (kind : Q→K)
    (s : SeenMarkers Q K E) (P : AnnotatedProgram Q V E A) :
    Eager.bind (queryProgram (stopWithMarkers kind s P)) (fun a => .stop (stripAlias a)) =
      stopBeforeConflict kind (eraseMarkers s) (queryProgram P) := by
  induction P generalizing s with
  | stop a => rfl
  | emit e next ih => exact ih s
  | ask q e next ih =>
    cases hS : s (kind q) with
    | none =>
      have hOld : eraseMarkers s (kind q)=none := by simp [eraseMarkers,hS]
      simp only [stopWithMarkers,hS,queryProgram,Eager.bind,stopBeforeConflict,hOld]
      congr 1
      funext x
      rw [ih x,eraseMarkers_remember]
    | some z =>
      rcases z with ⟨r,d⟩
      have hOld : eraseMarkers s (kind q)=some r := by simp [eraseMarkers,hS]
      by_cases hR : r=q
      · simp only [stopWithMarkers,hS,hR,if_true,queryProgram,Eager.bind,stopBeforeConflict,
          hOld,ih]
      · simp only [stopWithMarkers,hS,hR,if_false,queryProgram,Eager.bind,stopBeforeConflict,
          hOld,stripAlias]

theorem marked_stopped_reads_noConflict [DecidableEq Q] [DecidableEq K] (kind : Q→K) (get : Q→V)
    (s : SeenMarkers Q K E) (P : AnnotatedProgram Q V E A) :
    NoConflict kind (((P.stopWithMarkers kind s).queryProgram).run get).1 := by
  have h := congrArg (fun R => (Program.run get R).1) (stopped_queryProgram_exact kind s P)
  simp only [Eager.run_bind,Program.run,List.append_nil] at h
  rw [h]
  exact (stopped_read_consistent kind P.queryProgram (eraseMarkers s) get).2

/-- The observed annotations are unchanged if every queried coordinate
of this particular run receives the same value. No assertion is made
about getters on the unread part. -/
theorem annotated_run_of_agree_on_queries (P : AnnotatedProgram Q V E A)
    (x y : Q→V) (h : ∀ q∈(P.queryProgram.run x).1,x q=y q) :
    P.run x=P.run y := by
  induction P with
  | stop a => rfl
  | emit e next ih =>
    have hh := ih (fun q hq => h q hq)
    simp [run,hh]
  | ask q e next ih =>
    have hq : x q=y q := h q (by
      simp only [queryProgram,Program.run]; exact List.mem_cons_self)
    have hh := ih (x q) (fun p hp => h p (by
      simp only [queryProgram,Program.run]; exact List.mem_cons_of_mem _ hp))
    simp [run,←hq,hh]

end JSP960.TrueFourCycle.AnnotatedProgram

