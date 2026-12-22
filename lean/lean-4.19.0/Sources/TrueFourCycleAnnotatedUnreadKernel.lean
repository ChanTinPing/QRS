module

public import TrueFourCycleAnnotatedMeasuredTransfer
public import TrueFourCycleStoppedProductKernel
@[expose] public section

/-! Assign genuinely unread coordinates after the first marker-bearing
stop by a product kernel. Only the selected read set is exposed; the
rejected physical alias is not a read. -/
namespace JSP960.TrueFourCycle.AnnotatedProgram
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
variable {Q K E A : Type*} [Fintype Q] [Countable E] [Countable A]
variable [DecidableEq Q] [DecidableEq K]

def stoppedMarkedScopeCell (kind : Q→K) (P : AnnotatedProgram Q ℝ E A) (r : Finset Q)
    (accept : List E×(A⊕((Q×E)×(Q×E)))→Prop) : Set (Q→ℝ) :=
  stoppedScopeCell (P.stopWithMarkers kind (fun _=>none)).readProgram r (fun z => accept z.2)

omit [Fintype Q] [Countable E] [Countable A] in
theorem mem_stoppedMarkedScopeCell_iff (kind : Q→K) (P : AnnotatedProgram Q ℝ E A)
    (r : Finset Q) (accept : List E×(A⊕((Q×E)×(Q×E)))→Prop) (x : Q→ℝ) :
    let S := P.stopWithMarkers kind (fun _=>none)
    x∈stoppedMarkedScopeCell kind P r accept ↔
      (∀ q∈(S.queryProgram.run x).1,q∈r) ∧ accept (S.run x) := by
  intro S
  unfold stoppedMarkedScopeCell stoppedScopeCell
  simp only [Set.mem_ofPred_eq,projected_readProgram_reads,readProgram_run,S]

theorem stopped_marked_exact_unread_kernel (kind : Q→K) (P : AnnotatedProgram Q ℝ E A)
    (r : Finset Q) (accept : List E×(A⊕((Q×E)×(Q×E)))→Prop)
    (h : MeasurableFibers (fun x : Q→ℝ => P.observedRun x))
    (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    let read := fun o : Q => o∈r
    let split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Q=>ℝ) read
    ((PriorityClockLaw.clockMeasure μ).restrict (stoppedMarkedScopeCell kind P r accept)).map split =
      ((Measure.pi (fun _ : {o : Q // read o} => μ)).restrict
        (stoppedScopeFill r ⁻¹' stoppedMarkedScopeCell kind P r accept)).prod
        (Measure.pi (fun _ : {o : Q // ¬read o} => μ)) := by
  exact stopped_program_product_kernel _ r (fun z=>accept z.2)
    (measurableFibers_stopped_readProgram kind (fun _=>none) P (fun x=>x) h) μ

end JSP960.TrueFourCycle.AnnotatedProgram

