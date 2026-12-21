module

public import TrueFourCycleConcreteAddressOwnership
public import BookJointSurvivalTranscriptMeasurable
@[expose] public section

/-! A full chronology-valued adaptive program. It returns both every
eager read and every genuine child invocation while using the identical
clock-query sequence as the ordinary finite Boolean scanner. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline InvocationProgram
noncomputable section

variable {O C V : Type*} [LinearOrder V]

abbrev FullLedger (C O : Type*) := List (Action C O) × Bool

def ledgerBatch (runChild : O → V → Program O V (FullLedger C O))
    (c : C) (t : V) : List (O × V) → Program O V (FullLedger C O)
  | [] => .stop ([],true)
  | (o,v)::rest =>
    if v < t then
      bind (runChild o v) fun child =>
      if child.2 then .stop (Action.invoke c o :: child.1,false)
      else bind (ledgerBatch runChild c t rest) fun later =>
        .stop (Action.invoke c o :: (child.1 ++ later.1),later.2)
    else ledgerBatch runChild c t rest

theorem ledgerBatch_run (get : O → V)
    (runChild : O → V → Program O V (FullLedger C O))
    (physical : O → V → FullLedger C O)
    (hChild : ∀ o v, (runChild o v).run get = (reads (physical o v).1,physical o v))
    (c : C) (t : V) (ls : List (O × V)) :
    (ledgerBatch runChild c t ls).run get =
      (reads (timedBatch physical c t ls).1,timedBatch physical c t ls) := by
  induction ls with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨o,v⟩
    by_cases hv : v < t
    · cases he : (physical o v).2 <;>
        simp [ledgerBatch,timedBatch,hv,run_bind,hChild,he,Program.run,ih]
    · simp [ledgerBatch,timedBatch,hv,ih]

def ledgerScanner (catalog : C → List O) (next : O → C) :
    ℕ → C → V → Program O V (FullLedger C O)
  | 0,_,_ => .stop ([],true)
  | k+1,c,t =>
    readAll (fun marks =>
      bind (ledgerBatch (fun o v => ledgerScanner catalog next k (next o) v) c t
        (marks.mergeSort (fun a b => decide (a.2 ≤ b.2)))) fun tail =>
          .stop ((catalog c).map (Action.read c) ++ tail.1,tail.2)) (catalog c)

theorem ledgerScanner_run_exact (get : O → V) (catalog : C → List O) (next : O → C)
    (k : ℕ) (c : C) (t : V) :
    (ledgerScanner catalog next k c t).run get =
      (reads (timed get catalog next k c t).1,timed get catalog next k c t) := by
  induction k generalizing c t with
  | zero => rfl
  | succ k ih =>
    rw [ledgerScanner,run_readAll]
    simp only [run_bind,Program.run,List.append_nil]
    change _ = (reads (timed get catalog next (k+1) c t).1,timed get catalog next (k+1) c t)
    rw [ledgerBatch_run get _ (fun o v => timed get catalog next k (next o) v)
      (fun o v => ih (next o) v)]
    simp [timed,ordered]

theorem ledgerScanner_reads_answers_exact (get : O → V) (catalog : C → List O) (next : O → C)
    (k : ℕ) (c : C) (t : V) :
    let result := (ledgerScanner catalog next k c t).run get
    (result.1,result.2.2) = ((scanner (catalog ∘ next) k t (catalog c)).run get) := by
  rw [ledgerScanner_run_exact]
  exact timed_reads get catalog next k c t

end
end JSP960.TrueFourCycle

