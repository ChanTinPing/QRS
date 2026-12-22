module

public import TrueFourCycleAnnotatedEncodeUntouched
@[expose] public section

/-! Exact stop transport with a measurable reward of the future
effective lanes. The no-read constraint is checked on the stopped
history, not assumed after conditioning on a future path event. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead MeasureTheory
open AnnotatedProgram
noncomputable section

variable {Q K A E : Type*} [DecidableEq Q] [DecidableEq K]
variable [Fintype Q] [Fintype K] [Countable A] [Countable E]

theorem stopped_marked_signed_reward_on_unread
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : Q→K) (P : AnnotatedProgram Q ℝ E A) (R : Finset Q)
    (score : List E×(A⊕((Q×E)×(Q×E)))→ℝ)
    (reward : (R→ℝ)→ℝ) (hReward : Measurable reward)
    (hPhys : MeasurableFibers (fun x : Tape Q K ℝ =>P.observedRun (fun q=>x (.inr (kind q)))))
    (hLog : MeasurableFibers (fun x : Tape Q K ℝ =>P.observedRun (fun q=>x (.inl q)))) :
    let U := (P.stopWithMarkers kind (fun _=>none)).readProgram
    let value (readout : List Q × (List E×(A⊕((Q×E)×(Q×E))))) (x : Tape Q K ℝ) :=
      (if ∀ q∈R,q∉readout.1 then score readout.2 else 0) * reward (fun q=>x (.inl q.val))
    (∫ x : Tape Q K ℝ,value (U.run (fun q=>x (.inr (kind q)))) x ∂PriorityClockLaw.clockMeasure μ) =
      ∫ x : Tape Q K ℝ,value (U.run (fun q=>x (.inl q))) x ∂PriorityClockLaw.clockMeasure μ := by
  classical
  intro U value
  let ν : Measure (Tape Q K ℝ) := PriorityClockLaw.clockMeasure μ
  let dec := decode kind U (fun _=>none)
  let enc := encode kind U (fun _=>none)
  have hP := measurableFibers_stopped_readProgram kind (fun _=>none) P
    (fun (x : Tape Q K ℝ) q=>x (.inr (kind q))) hPhys
  have hL := measurableFibers_stopped_readProgram kind (fun _=>none) P
    (fun (x : Tape Q K ℝ) q=>x (.inl q)) hLog
  have hDecM : Measurable dec := decode_measurable_of_trace kind U (fun _=>none) (hP.comp Prod.fst)
  have hDec : MeasurePreserving dec ν ν :=
    coordinate_equiv_preserves μ (tapeEquiv kind U (fun _=>none)).symm hDecM
      (fun x=>⟨traceInversePerm kind (fun _=>none) (U.run (fun q=>x (.inr (kind q)))).1,
        decode_as_trace_permutation kind U _ x⟩)
  let F (x : Tape Q K ℝ) := value (U.run (fun q=>x (.inl q))) x
  have hScore : Measurable (fun x : Tape Q K ℝ =>
      if ∀ q∈R,q∉(U.run (fun q=>x (.inl q))).1 then score (U.run (fun q=>x (.inl q))).2 else 0) := by
    intro s _
    exact hL.event (fun z=>(if ∀ q∈R,q∉z.1 then score z.2 else 0)∈s)
  have hMeasF : Measurable F := hScore.mul (hReward.comp
    (Measurable.of_eval (fun q : R => measurable_pi_apply (.inl q.val : Q⊕K))))
  have hMap : AEStronglyMeasurable F (Measure.map dec ν) := by
    rw [hDec.map_eq]
    exact hMeasF.aestronglyMeasurable
  have he := integral_map hDecM.aemeasurable hMap
  rw [hDec.map_eq] at he
  refine (integral_congr_ae (Filter.Eventually.of_forall (fun y=>?_))).trans he.symm
  let x := dec y
  have hX : enc x=y := encode_decode kind U (fun _=>none) y
  have hEncoder : enc=encode kind P.queryProgram (fun _=>none) := by
    funext x
    exact encode_stopped_markers_same kind P (fun _=>none) x
  have hEq : U.run (fun q=>y (.inr (kind q)))=U.run (fun q=>x (.inl q)) := by
    rw [←hX,hEncoder]
    exact annotated_stopped_full_encode_exact kind P x
  change value (U.run (fun q=>y (.inr (kind q)))) y=value (U.run (fun q=>x (.inl q))) x
  rw [hEq]
  by_cases h : ∀ q∈R,q∉(U.run (fun q=>x (.inl q))).1
  · have hTape : (fun q : R=>y (.inl q.val))=(fun q : R=>x (.inl q.val)) := by
      funext q
      rw [←hX,hEncoder]
      exact annotated_encode_fixes_unread kind P x q.val (h q.val q.property)
    simp only [value,ite_eq_left h,hTape]
  · simp only [value,ite_eq_right h,zero_mul]

end
end JSP960.TrueFourCycle

