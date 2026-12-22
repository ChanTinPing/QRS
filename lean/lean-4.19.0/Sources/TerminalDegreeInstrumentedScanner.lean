module

public import TerminalDegreeCensoredProgram
public import BookSingleSurvivalVisits
@[expose] public section

/-!
# Expose literal entry checkpoints to the censored actual scanner

A `read o` step consults the actual priority. An `enter o` checkpoint
only records that this child is now visited; its answer is discarded.
The checkpoint can therefore use a deterministic artificial key and
perform an old-label / new-visit cap check before any later real read.
-/
namespace JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager JSP960.BookSingleSurvival.Visits
noncomputable section
variable {O V A : Type*} [LinearOrder V]

def degreeInstrumentedRead
    (k : List (O×V)→Program (Event O) V A) : List O→Program (Event O) V A
  | []=>k []
  | o::os=>.ask (.read o) (fun v=>degreeInstrumentedRead (fun vs=>k ((o,v)::vs)) os)

omit [LinearOrder V] in
theorem degree_instrumented_read_run (k : List (O×V)→Program (Event O) V A)
    (xs : List O) (get : Event O→V) :
    (degreeInstrumentedRead k xs).run get =
      (xs.map Event.read ++ ((k (xs.map fun q=>(q,get (.read q)))).run get).1,
        ((k (xs.map fun q=>(q,get (.read q)))).run get).2) := by
  induction xs generalizing k with
  | nil => rfl
  | cons o os ih => simp [degreeInstrumentedRead,Program.run,ih]

def degreeInstrumentedOrdered (call : O→V→Program (Event O) V Bool) (t : V) :
    List (O×V)→Program (Event O) V Bool
  | []=>.stop true
  | (o,v)::xs=>if v<t then .ask (.enter o) (fun _=>
       bind (call o v) (fun b=>if b then .stop false else degreeInstrumentedOrdered call t xs))
     else degreeInstrumentedOrdered call t xs

theorem degree_instrumented_ordered_run (call : O→V→Program (Event O) V Bool)
    (view : O→V→List (Event O)×Bool) (get : Event O→V)
    (h : ∀ o v,(call o v).run get=view o v)
    (t : V) (xs : List (O×V)) :
    (degreeInstrumentedOrdered call t xs).run get=orderedVisits view t xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    obtain ⟨o,v⟩:=z
    by_cases hv : v<t
    · simp only [degreeInstrumentedOrdered,orderedVisits,ite_eq_left hv,Program.run,run_bind,h]
      cases hb : (view o v).2 <;> simp [Program.run,ih]
    · simp [degreeInstrumentedOrdered,orderedVisits,hv,ih]

def degreeInstrumentedScanner (children : O→List O) :
    ℕ→V→List O→Program (Event O) V Bool
  | 0,_,_=>.stop true
  | n+1,t,xs=>degreeInstrumentedRead
    (fun vs=>degreeInstrumentedOrdered (fun o v=>degreeInstrumentedScanner children n v (children o)) t
      (vs.mergeSort (fun a b=>decide (a.2≤b.2)))) xs

theorem degree_instrumented_scanner_run (children : O→List O)
    (fuel : ℕ) (t : V) (roots : List O) (get : Event O→V) :
    (degreeInstrumentedScanner children fuel t roots).run get =
      scannerVisits children (fun o=>get (.read o)) fuel t roots := by
  induction fuel generalizing t roots with
  | zero => rfl
  | succ j ih =>
    simp only [degreeInstrumentedScanner,scannerVisits,degree_instrumented_read_run]
    rw [degree_instrumented_ordered_run _ (fun o v=>scannerVisits children
      (fun a=>get (.read a)) j v (children o)) get (fun o v=>ih v (children o))]

/-- Consequently the artificial checkpoint responses do not affect
anything, including the future read identities and stop result. -/
theorem degree_instrumented_ignores_checkpoints (children : O→List O)
    (fuel : ℕ) (t : V) (roots : List O) (x y : Event O→V)
    (he : ∀ o,x (.read o)=y (.read o)) :
    (degreeInstrumentedScanner children fuel t roots).run x =
      (degreeInstrumentedScanner children fuel t roots).run y := by
  rw [degree_instrumented_scanner_run,degree_instrumented_scanner_run]
  simp only [he]

#print axioms degree_instrumented_scanner_run
end
end JSP960.TerminalDegreeAdaptive
