module

public import TrueFourCycleNativeLateReadableDensity
@[expose] public section

/-! Add a Boolean test of the **values already returned** to the
stopped command without issuing new asks. The final response
alphabet stays countable; no hidden completion is tested for
positivity or raw cutoff by making it an extra read. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open MeasureTheory Set
noncomputable section
variable {Q V A : Type*}

def recordCheckedProgram (ok : List (Q×V)→A→Bool) :
    List (Q×V)→Program Q V A→Program Q V (A×Bool)
  | pre,.stop a => .stop (a,ok pre a)
  | pre,.ask q P => .ask q (fun v=>recordCheckedProgram ok (pre++[(q,v)]) (P v))

theorem recordCheckedProgram_run (ok : List (Q×V)→A→Bool) (get : Q→V)
    (P : Program Q V A) (pre : List (Q×V)) :
    (recordCheckedProgram ok pre P).run get =
      let r := P.run get
      (r.1,(r.2,ok (pre++r.1.map (fun q=>(q,get q))) r.2)) := by
  induction P generalizing pre with
  | stop a => simp [recordCheckedProgram,Program.run]
  | ask q P ih =>
    simp only [recordCheckedProgram,Program.run,ih,List.map_cons,List.append_assoc,List.singleton_append]

theorem recordCheckedProgram_same_reads (ok : List (Q×V)→A→Bool) (get : Q→V)
    (P : Program Q V A) :
    ((recordCheckedProgram ok [] P).run get).1=(P.run get).1 := by
  rw [recordCheckedProgram_run]

theorem recordCheckedProgram_measurable_fibers
    {X : Type*} [MeasurableSpace X] [Countable Q] [Countable A]
    (ok : List (Q×V)→A→Bool) (get : X→Q→V) (P : Program Q V A)
    (hRun : MeasurableFibers (fun x=>P.run (get x)))
    (hOk : ∀ (L : List Q) (a : A),MeasurableSet {x | ok (L.map (fun q=>(q,get x q))) a=true}) :
    MeasurableFibers (fun x=>(recordCheckedProgram ok [] P).run (get x)) := by
  have h := hRun.select
    (fun z x=>(z.1,(z.2,ok (z.1.map (fun q=>(q,get x q))) z.2)))
    (fun z y=>by
      by_cases hData : (z.1,z.2)=(y.1,y.2.1)
      · have hVal : {x | (z.1,(z.2,ok (List.map (fun q=>(q,get x q)) z.1) z.2))=y} =
            {x | ok (z.1.map (fun q=>(q,get x q))) z.2=y.2.2} := by
          ext x
          obtain ⟨ha,hb⟩ := Prod.mk.inj hData
          simp [Prod.ext_iff,ha,hb]
        rw [hVal]
        cases hB : y.2.2 with
        | true => exact hOk z.1 z.2
        | false =>
          have he : {x | ok (List.map (fun q=>(q,get x q)) z.1) z.2=false} =
            {x | ok (List.map (fun q=>(q,get x q)) z.1) z.2=true}ᶜ := by
            ext x
            simp
          rw [he]
          exact (hOk z.1 z.2).compl
      · have he : {x | (z.1,(z.2,ok (List.map (fun q=>(q,get x q)) z.1) z.2))=y}=∅ := by
          ext x
          simp only [Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
          intro hx
          apply hData
          exact congrArg (fun w : List Q×(A×Bool)=>(w.1,w.2.1)) hx
        rw [he]
        exact MeasurableSet.empty)
  simpa only [recordCheckedProgram_run,List.nil_append] using h

theorem checked_read_scope_accept_iff {Q A : Type*} (P : Program Q ℝ A)
    (ok : List (Q×ℝ)→A→Bool) (read : Finset Q) (accept : List Q×A→Prop) (get : Q→ℝ) :
    get∈stoppedScopeCell (recordCheckedProgram ok [] P) read
      (fun z=>accept (z.1,z.2.1) ∧ z.2.2=true) ↔
      get∈stoppedScopeCell P read accept ∧
      ok ((P.run get).1.map (fun a=>(a,get a))) (P.run get).2=true := by
  simp only [stoppedScopeCell,Set.mem_ofPred_eq,recordCheckedProgram_run,List.nil_append,and_assoc]

end
end JSP960.TrueFourCycle
