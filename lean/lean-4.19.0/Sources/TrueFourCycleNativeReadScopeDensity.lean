module

public import TrueFourCycleNativeVariableOldCalls
public import TrueFourCycleNativeReadScopeMarginal
@[expose] public section

/-! Obtain the physical-density bound on the *same restricted
read-scope marginal* used by the actual continuation integral.
The augmented first-read tape is removed by a measure-preserving
coordinate projection, not by conditioning on which labels won. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open Set MeasureTheory
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 2500000 in
theorem actual_stopped_read_pin_density_from_physical_sections
    {O K A J : Type*}
    [Fintype O] [Fintype K] [Fintype J] [DecidableEq O] [DecidableEq K] [Countable A]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O→K) (P : Program O ℝ A)
    (hRun : MeasurableFibers (P.run : (O→ℝ)→List O×A))
    (hTrace : MeasurableFibers (fun x : Tape O K ℝ=>
      (P.run (fun o=>x (.inr (kind o)))).1))
    (hFree : ∀ x : Tape O K ℝ,NoConflict kind (P.run (fun o=>x (.inr (kind o)))).1)
    (read : Finset O) (accept : List O×A→Prop)
    (pin : J→O) (hPin : ∀ j,pin j∈read) (key : J↪K) (hKey : ∀ j,kind (pin j)=key j)
    (L : Set (Tape O K ℝ)) (hL : MeasurableSet L)
    (hLeft : ∀ x,x∈L↔ ((∀ o∈(P.run (fun q=>x (.inr (kind q)))).1,o∈read) ∧ accept (P.run (fun q=>x (.inr (kind q))))))
    (hRead : ∀ x∈L,∀ j,pin j∈(P.run (fun o=>x (.inr (kind o)))).1)
    (E : Set ((J→ℝ)×(freeIndices key→ℝ))) (hE : MeasurableSet E)
    (hContain : ∀ x∈L,splitClocks key (fun k=>x (.inr k))∈E)
    (w : (J→ℝ)→ℝ≥0∞)
    (hSection : ∀ u,PriorityClockLaw.clockMeasure μ (Prod.mk u⁻¹' E)≤w u) :
    Measure.map (fun x : ({o : O // o∈read}→ℝ)=>fun j=>x ⟨pin j,hPin j⟩)
      ((Measure.pi (fun _ : {o : O // o∈read}=>μ)).restrict (stoppedScopeLocal P read accept))≤
      (PriorityClockLaw.clockMeasure μ).withDensity w := by
  classical
  let readout := fun z : List O×A=> (∀ o∈z.1,o∈read) ∧ accept z
  let π : Tape O K ℝ→(O→ℝ) := fun x o=>x (.inl o)
  let ρ : Measure (Tape O K ℝ) := PriorityClockLaw.clockMeasure μ
  let σ : Measure (O→ℝ) := PriorityClockLaw.clockMeasure μ
  let H := stoppedScopeCell P read accept
  let R : Set (Tape O K ℝ) := π⁻¹'H
  have hH : MeasurableSet H := hRun.event readout
  have hπ : MeasurePreserving π ρ σ := clock_marginal_embedding μ ⟨Sum.inl,Sum.inl_injective⟩
  have hR : MeasurableSet R := hπ.measurable hH
  have hRight (x : Tape O K ℝ) : x∈R↔readout (P.run (fun o=>x (.inl o))) := by rfl
  have hBound := scoped_old_pin_density_of_actual_physical_sections μ kind P hTrace hFree readout
    pin key hKey L R hL hR hLeft hRight hRead E hE hContain w hSection
  have hProj : Measure.map π (ρ.restrict R)=σ.restrict H := by
    apply Measure.ext
    intro S hS
    rw [Measure.map_apply hπ.measurable hS,Measure.restrict_apply (hπ.measurable hS),Measure.restrict_apply hS]
    change ρ (π⁻¹'(S∩H))=_
    exact hπ.measure_preimage (hS.inter hH).nullMeasurableSet
  let q : (O→ℝ)→(J→ℝ) := fun x j=>x (pin j)
  have hq : Measurable q := measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
  change Measure.map (q∘π) (ρ.restrict R)≤_ at hBound
  rw [←Measure.map_map hq hπ.measurable,hProj] at hBound
  have hEq := stopped_read_scope_pin_marginal_eq P read accept hRun μ pin hPin
  exact hEq ▸ hBound

end
end JSP960.TrueFourCycle

