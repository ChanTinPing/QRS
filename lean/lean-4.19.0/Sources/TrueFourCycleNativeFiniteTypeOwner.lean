module

public import TrueFourCycleAnnotatedTypeOwnerMeasure
public import TrueFourCycleNativeFiniteOwnedStop
@[expose] public section

/-! Apply the stronger ownership transducer to the actual finite
mixed jobs. The physical product tape is still indexed by triangle
and replica; the first owner is chosen once per triangle. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open AnnotatedProgram MeasureTheory
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _
variable {O C Rep : Type*} {g : Graph} {os : List Offer}

theorem finite_owned_type_stopped_exact_signed
    [Fintype O] [Countable C] [Fintype Rep] [DecidableEq Rep]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (P : Presentation O C g os) (core : Finset Offer) (kind : O→OfferType os) (owner : O→HostEdge g)
    (D : ℕ) (Js : List (OwnedTimedJob O C Rep))
    (score : List (Action C O)×(Unit⊕((FiniteOwnedKey g os Rep×Action C O)×
      (FiniteOwnedKey g os Rep×Action C O)))→ℝ) :
    let U := finiteTimedHistory P core kind owner D Js
    let S := U.stopWithGroupOwner Prod.fst Prod.fst (fun _=>none)
    (∫ x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ,
      score (S.run (fun q=>x (.inr (finitePhysicalKey q)))) ∂(PriorityClockLaw.clockMeasure μ)) =
      ∫ x : Tape (FiniteOwnedKey g os Rep) (FinitePhysicalKey os Rep) ℝ,
        score (S.run (fun q=>x (.inl q))) ∂(PriorityClockLaw.clockMeasure μ) := by
  classical
  intro U S
  exact exact_group_owner_stopped_signed μ Prod.fst Prod.fst finitePhysicalKey
    (fun a b h=>show a.1.1=b.1.1 from congrArg (fun x : FinitePhysicalKey os Rep=>x.1) h)
    (fun a b h h' =>Prod.ext h (show a.2=b.2 from congrArg (fun x : FinitePhysicalKey os Rep=>x.2) h')) U score
    (finiteTimedHistory_observed_fibers P core kind owner D Js _ (fun _=>measurable_pi_apply _))
    (finiteTimedHistory_observed_fibers P core kind owner D Js _ (fun _=>measurable_pi_apply _))

end
end JSP960.TrueFourCycle

