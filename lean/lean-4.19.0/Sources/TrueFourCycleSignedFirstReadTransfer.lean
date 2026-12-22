module

public import BookJointSurvivalContinuous
public import TrueFourCycleOrdinaryColourPaths
@[expose] public section

/-! The continuous first-read encoder gives exact transfer of
**signed** readouts on the matched sector, not just an absolute upper
bound. Pinned core values are passed as constants; one never
conditions on the realized conforming transcript. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open MeasureTheory
noncomputable section

variable {O K A : Type*} [DecidableEq O] [DecidableEq K]

theorem encoded_physical_noConflict_iff (kind : O → K) (P : Program O ℝ A)
    (x : Tape O K ℝ) :
    NoConflict kind
        (P.run (fun o => encode kind P (fun _ => none) x (.inr (kind o)))).1 ↔
      NoConflict kind (P.run (fun o => x (.inl o))).1 := by
  constructor
  · intro h
    have hEq := decode_run_eq_of_noConflict kind P (encode kind P (fun _ => none) x) h
    rw [decode_encode] at hEq
    exact hEq.symm ▸ h
  · intro h
    rw [encode_run_eq_of_noConflict kind P x h]
    exact h

def physicalSigned (kind : O → K) (P : Program O ℝ A)
    (score : List O × A → ℝ) (x : Tape O K ℝ) : ℝ := by
  classical
  let r := P.run (fun o => x (.inr (kind o)))
  exact if NoConflict kind r.1 then score r else 0

def logicalSigned (kind : O → K) (P : Program O ℝ A)
    (score : List O × A → ℝ) (x : Tape O K ℝ) : ℝ := by
  classical
  let r := P.run (fun o => x (.inl o))
  exact if NoConflict kind r.1 then score r else 0

theorem encoded_physical_signed_eq_logical (kind : O → K) (P : Program O ℝ A)
    (score : List O × A → ℝ) (x : Tape O K ℝ) :
    physicalSigned kind P score (encode kind P (fun _ => none) x) = logicalSigned kind P score x := by
  classical
  by_cases h : NoConflict kind (P.run (fun o => x (.inl o))).1
  · unfold physicalSigned logicalSigned
    dsimp only
    rw [encode_run_eq_of_noConflict kind P x h]
  · have h' := mt (encoded_physical_noConflict_iff kind P x).mp h
    simp only [physicalSigned,logicalSigned,h',h,ite_false]

variable [Fintype O] [Fintype K]

/-- Exact signed expectation transfer on the matched sector of an
adaptive continuous scan. The score may have either sign and may
inspect the transcript as well as the final answer, e.g. a difference
of two raw arrays times one passive indicator. Distinct array slots
must be treated as distinct members of K. -/
theorem continuous_signed_shared_exact (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O → K) (P : Program O ℝ A) (score : List O × A → ℝ)
    (hEncoder : Measurable (encode kind P (fun _ => none)))
    (hScore : AEStronglyMeasurable (physicalSigned kind P score)
      (PriorityClockLaw.clockMeasure μ)) :
    (∫ x, physicalSigned kind P score x ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x, logicalSigned kind P score x ∂(PriorityClockLaw.clockMeasure μ) := by
  have hPres := encode_preserves_continuous_clock_law
    μ kind P (fun _ => none) hEncoder
  have hM : AEStronglyMeasurable (physicalSigned kind P score)
      ((PriorityClockLaw.clockMeasure μ).map (encode kind P (fun _ => none))) := by
    rw [hPres.map_eq]
    exact hScore
  have h := integral_map hEncoder.aemeasurable hM
  rw [hPres.map_eq] at h
  exact h.trans (integral_congr_ae (Filter.Eventually.of_forall
    (encoded_physical_signed_eq_logical kind P score)))

/-- The exact reusable in/out statement when a fixed marked core is
held common across the sampled worlds. The underlying tape measure
is still the genuine iid product; only the pinned queries are
substituted out of the program. -/
theorem continuous_signedShared_exact_frozen (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O → K) (P : Program O ℝ A) (pins : O → Option ℝ)
    (score : List O × A → ℝ)
    (hEncoder : Measurable (encode kind (freeze pins P) (fun _ => none)))
    (hScore : AEStronglyMeasurable (physicalSigned kind (freeze pins P) score)
      (PriorityClockLaw.clockMeasure μ)) :
    (∫ x, physicalSigned kind (freeze pins P) score x ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x, logicalSigned kind (freeze pins P) score x ∂(PriorityClockLaw.clockMeasure μ) :=
  continuous_signed_shared_exact μ kind (freeze pins P) score hEncoder hScore

end
end JSP960.TrueFourCycle
