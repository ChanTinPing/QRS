module

public import TrueFourCycleNativeReadScopeDensity
public import TrueFourCycleNativePriorDisableCalibration
@[expose] public section

/-! Slice the genuine old event itself. The fixed-code containment
does not introduce a separate arbitrary measurable proxy or
divide by the probability of the geometric stop. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open Set MeasureTheory
open scoped ENNReal
noncomputable section

variable {K J : Type*} [Fintype J]

theorem overwrite_pins_after_split_eq (key : J↪K) (v : K→ℝ) :
    overwritePinned key (splitClocks key v).1 (splitClocks key v).2=v := by
  classical
  funext k
  by_cases h : k∈range key
  · obtain ⟨j,rfl⟩ := h
    exact overwritePinned_at_pinned_coordinate key _ _ j
  · simp [overwritePinned, splitClocks,h]

theorem measurable_overwrite_split_pair (key : J↪K) :
    Measurable (fun x : (J→ℝ)×(freeIndices key→ℝ)=>overwritePinned key x.1 x.2) := by
  classical
  apply Measurable.of_eval
  intro k
  by_cases h : k∈range key
  · simpa only [overwritePinned,dite_eq_left h,Function.comp_def] using
      (measurable_pi_apply (Classical.choose h)).comp measurable_fst
  · simpa only [overwritePinned,dite_eq_right h,Function.comp_def] using!
      (measurable_pi_apply (⟨k,h⟩ : freeIndices key)).comp measurable_snd

set_option maxHeartbeats 3300000 in
theorem actual_stopped_read_pin_density_of_exact_slices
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
    (hRead : ∀ x : K→ℝ,(fun o=>x (kind o))∈stoppedScopeCell P read accept→
      ∀ j,pin j∈(P.run (fun o=>x (kind o))).1)
    (w : (J→ℝ)→ℝ≥0∞)
    (hSection : ∀ u,PriorityClockLaw.clockMeasure μ
      {z : freeIndices key→ℝ | (fun o=>overwritePinned key u z (kind o))∈stoppedScopeCell P read accept}≤w u) :
    Measure.map (fun x : ({o : O // o∈read}→ℝ)=>fun j=>x ⟨pin j,hPin j⟩)
      ((Measure.pi (fun _ : {o : O // o∈read}=>μ)).restrict (stoppedScopeLocal P read accept))≤
      (PriorityClockLaw.clockMeasure μ).withDensity w := by
  classical
  let readout := fun z : List O×A=> (∀ o∈z.1,o∈read) ∧ accept z
  let H := stoppedScopeCell P read accept
  let ψ (x : Tape O K ℝ) (o : O) := x (.inr (kind o))
  let L : Set (Tape O K ℝ) := ψ⁻¹'H
  let join (z : (J→ℝ)×(freeIndices key→ℝ)) (o : O) := overwritePinned key z.1 z.2 (kind o)
  let E : Set ((J→ℝ)×(freeIndices key→ℝ)) := join⁻¹'H
  have hH : MeasurableSet H := hRun.event readout
  have hL : MeasurableSet L := hH.preimage (Measurable.of_eval (fun _=>measurable_pi_apply _))
  have hJoin : Measurable join := by
    apply Measurable.of_eval
    intro o
    change Measurable (fun z : (J→ℝ)×(freeIndices key→ℝ)=>overwritePinned key z.1 z.2 (kind o))
    exact (measurable_pi_apply (kind o)).comp (measurable_overwrite_split_pair key)
  have hE : MeasurableSet E := hH.preimage hJoin
  apply actual_stopped_read_pin_density_from_physical_sections μ kind P hRun hTrace hFree read accept
    pin hPin key hKey L hL (fun _=>Iff.rfl) (fun x hx=>hRead (fun k=>x (.inr k)) hx) E hE _ w hSection
  intro x hx
  change (fun o=>overwritePinned key (splitClocks key (fun k=>x (.inr k))).1
    (splitClocks key (fun k=>x (.inr k))).2 (kind o))∈H
  exact (funext (fun o=>congrFun (overwrite_pins_after_split_eq key (fun k=>x (.inr k))) (kind o))).symm ▸ hx

end
end JSP960.TrueFourCycle

