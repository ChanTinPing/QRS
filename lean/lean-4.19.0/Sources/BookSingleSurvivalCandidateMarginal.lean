module

public import BookSingleSurvivalCandidateIntegral
@[expose] public section

/-!
# A fixed-threshold child law equals the whole private tape marginal
-/
namespace JSP960.BookSingleSurvival.CandidateMarginal
open MeasureTheory
open TerminalInvariants RemovalProcess Catalog Eager Replay CandidateIntegral
open scoped ENNReal
noncomputable section

variable {Root : Type*} [Fintype Root] {g : Graph} {os : List Offer} {L : Nat}
local instance : DecidableEq (Address Root g os L) := Classical.decEq _

private theorem fixed_scan_measurable (c : Call Root g os L) (fuel : Nat) (t : ℝ) :
    MeasurableSet {get : Address Root g os L → ℝ | ((callScan c fuel t).run get).2 = true} := by
  open Observable in
  have h := book_run_event_measurable (fun o => catalog (nextCall o)) fuel [(t,catalog c)]
    (fun get : Address Root g os L → ℝ => get) measurable_pi_apply (fun p => p.2 = true)
  have hc (get : Address Root g os L → ℝ) :
      (book (fun o => catalog (nextCall o)) fuel [(t,catalog c)]).run get =
        (callScan c fuel t).run get := by
    simp only [book,run_bind]
    generalize h : (scanner (fun o => catalog (nextCall o)) fuel t (catalog c)).run get = p
    rcases p with ⟨log,ans⟩
    cases ans <;> simp [Program.run,callScan,h]
  simpa only [hc] using h

theorem child_full_tape_marginal (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (o : Address Root g os L) (fuel : Nat)
    (hCap : o.1.history.back.length + fuel ≤ L) (t : ℝ) :
    (Measure.pi (fun _ : {q : Address Root g os L // q ≠ o} => μ))
      {rest | childPass o fuel t rest} =
    (Measure.pi (fun _ : Address Root g os L => μ))
      {get | ((callScan (nextCall o) fuel t).run get).2 = true} := by
  let E : Set (Address Root g os L → ℝ) :=
    {get | ((callScan (nextCall o) fuel t).run get).2 = true}
  have hE : MeasurableSet E := fixed_scan_measurable _ _ _
  change _ = (Measure.pi fun _ : Address Root g os L => μ) E
  rw [← (withClock_preserves μ o).measure_preimage hE.nullMeasurableSet,
    Measure.prod_apply (hE.preimage (withClock_measurable o))]
  have hSlice (x : ℝ) : Prod.mk x ⁻¹' (withClock o ⁻¹' E) = {rest | childPass o fuel t rest} := by
    ext rest
    simp only [E,Set.mem_preimage,Set.mem_ofPred_eq,childPass]
    rw [child_ignores_parent_clock o fuel hCap t x 0 rest]
  simp [hSlice]

end
end JSP960.BookSingleSurvival.CandidateMarginal
