module

public import TrueFourCycleNativeNamedFreshCompetitors
public import TrueFourCycleNativeExactOldSlices
@[expose] public section

/-! A freshly opened side cone may use an actual previously
measured named clock as its horizon. A fixed old pin section and
a fresh probability kernel can therefore split by physical read
time, rather than assuming all sides of a priced gate were read
(or unread) together. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PreparedCalibration
open JSP960.BookSingleSurvival.CompetitionCones JSP960.BookSingleSurvival.CompetitionConditioning
open JSP960.BookJointSurvival.FirstRead JSP960.BookPrivateCavity
open Set MeasureTheory
open scoped ENNReal BigOperators
noncomputable section
variable {R I P Q : Type*} [Fintype R] [Fintype I] [Fintype P] [Fintype Q]
variable {g : Graph} {os : List Offer} {B : ℕ}
local instance : DecidableEq Offer := Classical.decEq _
local instance (a : Address R g os B) : DecidablePred (fun q=>q∈Cone a) := Classical.decPred _

set_option maxHeartbeats 2000000 in
theorem named_and_private_fresh_competitors_with_measurable_horizons
    (a : I→Address R g os B) (fuel : I→ℕ)
    (hCap : ∀ i,(a i).1.history.back.length+fuel i≤B)
    (horizon : (P→ℝ)→I→ℝ) (hHor : ∀ i,Measurable (fun t=>horizon t i))
    (F : Set (P→ℝ)) (hF : MeasurableSet F) :
    let W := fun i=>{q // q∈Cone (a i)}
    ∀ key : P⊕(Σ i,W i)↪Q,
    PriorityClockLaw.clockMeasure clockMeasure
      {x : Q→ℝ | (fun p=>x (key (.inl p)))∈F ∧
        ∀ i, x (key (.inr ⟨i,⟨a i,self_cone _⟩⟩)) < horizon (fun p=>x (key (.inl p))) i →
          rawFailed (a i) (fuel i) (fillUnread (fun q=>q∈Cone (a i))
            (fun w : W i=>x (key (.inr ⟨i,w⟩))))} =
    ∫⁻ t in F,∏ i,failMass (a i) (fuel i) (horizon t i)
       ∂(PriorityClockLaw.clockMeasure clockMeasure) := by
  classical
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  intro W key
  have h := actual_unequal_bank_gate_sections clockMeasure key F hF
    (fun i (t : P→ℝ)=>freshCandidateConeMass (a i) (fuel i) (horizon t i))
    (fun i=>measurable_fresh_candidate_cone_mass (a i) (fuel i) (fun t : P→ℝ=>horizon t i) (hHor i))
  refine h.trans (lintegral_congr (fun t=>?_))
  exact Finset.prod_congr rfl (fun i _=>exact_fresh_candidate_cone_mass (a i) (fuel i) (hCap i) _)

end
end JSP960.TrueFourCycle

