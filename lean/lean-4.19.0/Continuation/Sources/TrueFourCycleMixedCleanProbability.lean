module

public import TrueFourCycleMixedCleanWords
public import TrueFourCycleMixedPhysicalMass
public import BookSingleSurvivalPreparedCalibration
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.Eager
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.Replay
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookJointSurvival.FirstRead
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

/-- The physical tape marginal is embedded as the shared `inr` part of
the augmented tape. Private occurrence clocks are introduced only in
the bound, not in the actual mixed-horizon event. -/
theorem actual_gate_clean_mass_at_most_private
    {g : Graph} {os : List Offer} {L : ℕ}
    (root : Fin 3 → Call (Fin 3) g os L)
    (fuel : ℕ) (time : Fin 3 → ℝ) (A : Set (OfferType os → ℝ))
    (hMeasPrivate : ∀ j,MeasurableFibers (fun x : Address (Fin 3) g os L→ℝ =>
      (callScan (root j) fuel (time j)).run x))
    (hMeasPhys : ∀ j,MeasurableFibers (fun x : OfferType os→ℝ =>
      (callScan (root j) fuel (time j)).run (fun c=>x c.2)))
    (hCertified : ∀ x∈A, certifiedFiber (fun j (y : OfferType os→ℝ) =>
      (callScan (root j) fuel (time j)).run (fun c=>y c.2))
      (fun p=>p.2.2) x) :
    PriorityClockLaw.clockMeasure clockMeasure A ≤
      ∏ j,callMass (root j) fuel (time j) := by
  classical
  let O := Address (Fin 3) g os L
  let K := OfferType os
  let P (j : Fin 3) := callScan (root j) fuel (time j)
  let key : (Σ _ : Fin 3,O) → K := fun p=>p.2.2
  let run (j : Fin 3) (z : K→ℝ) := (P j).run (fun c=>z c.2)
  let M : Set (K→ℝ) := {z | certifiedFiber run key z}
  have hM : MeasurableSet M := measurable_certifiedFiber run key hMeasPhys
  let hide : Tape (Σ _ : Fin 3,O) K ℝ→K→ℝ := fun x a=>x (.inr a)
  have hh : MeasurePreserving hide (PriorityClockLaw.clockMeasure clockMeasure)
      (PriorityClockLaw.clockMeasure clockMeasure) :=
    clock_marginal_embedding clockMeasure ⟨Sum.inr,Sum.inr_injective⟩
  calc
    _ ≤ PriorityClockLaw.clockMeasure clockMeasure M := measure_mono hCertified
    _ = PriorityClockLaw.clockMeasure clockMeasure (hide ⁻¹' M) :=
      (hh.measure_preimage hM.nullMeasurableSet).symm
    _ ≤ _ := by
      change _ ≤ ∏ j, PriorityClockLaw.clockMeasure clockMeasure {x : O→ℝ | ((P j).run x).2=true}
      refine fixed_assay_certificate_clock_bound clockMeasure P Finset.univ.toList (by simp)
        key (hide ⁻¹' M) (fun j z=>(hMeasPhys j z).preimage hh.measurable) hMeasPrivate
        (fun x hx=>hx.1) (fun x hx=>hx.2)

end
end JSP960.TrueFourCycle
