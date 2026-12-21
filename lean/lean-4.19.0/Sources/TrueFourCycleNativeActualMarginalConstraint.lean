module

public import TrueFourCycleNativeWeightedPinBridge
public import BookJointSurvivalCoreSplit
@[expose] public section

/-! Apply a genuinely physical fixed-pin section estimate to the
scoped old-cell marginal that is used during later effective replay.
The physical and abstract arrays need not be identified for any
unread coordinate, and the old cell need only be contained in its
measurable physical certificate cover. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival JSP960.BookJointSurvival.FirstRead
open Set MeasureTheory
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 3000000 in
theorem scoped_old_pin_density_of_actual_physical_sections
    {O K A J : Type*}
    [Fintype O] [Fintype K] [Fintype J] [DecidableEq O] [DecidableEq K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (kind : O→K) (P : Program O ℝ A)
    (hTrace : MeasurableFibers (fun x : Tape O K ℝ=>
      (P.run (fun o=>x (.inr (kind o)))).1))
    (hFree : ∀ x : Tape O K ℝ,NoConflict kind (P.run (fun o=>x (.inr (kind o)))).1)
    (score : List O×A→Prop)
    (pin : J→O) (key : J↪K) (hKey : ∀ j,kind (pin j)=key j)
    (L : Set (Tape O K ℝ)) (R : Set (Tape O K ℝ))
    (hL : MeasurableSet L) (hR : MeasurableSet R)
    (hLeft : ∀ x,x∈L↔score (P.run (fun o=>x (.inr (kind o)))))
    (hRight : ∀ x,x∈R↔score (P.run (fun o=>x (.inl o))))
    (hRead : ∀ x∈L,∀ j,pin j∈(P.run (fun o=>x (.inr (kind o)))).1)
    (E : Set ((J→ℝ)×(freeIndices key→ℝ))) (hE : MeasurableSet E)
    (hContain : ∀ x∈L,splitClocks key (fun k=>x (.inr k))∈E)
    (w : (J→ℝ)→ℝ≥0∞)
    (hSection : ∀ u,PriorityClockLaw.clockMeasure μ (Prod.mk u⁻¹' E)≤w u) :
    Measure.map (fun x : Tape O K ℝ=>fun j=>x (.inl (pin j)))
      ((PriorityClockLaw.clockMeasure μ).restrict R)≤
      (PriorityClockLaw.clockMeasure μ).withDensity w := by
  classical
  let ρ : Measure (Tape O K ℝ) := PriorityClockLaw.clockMeasure μ
  let q : Tape O K ℝ→(J→ℝ) := fun x j=>x (.inr (kind (pin j)))
  let ζ : Measure (J→ℝ) := PriorityClockLaw.clockMeasure μ
  let ν : Measure (freeIndices key→ℝ) := PriorityClockLaw.clockMeasure μ
  letI : IsProbabilityMeasure ν := by
    unfold ν PriorityClockLaw.clockMeasure
    infer_instance
  have hEq := first_read_cell_pin_marginals_exact μ kind P hTrace hFree score pin L R hL hR
    hLeft hRight hRead
  rw [←hEq]
  have hBound : Measure.map q (ρ.restrict L)≤
      Measure.map Prod.fst ((ζ.prod ν).restrict E) := by
    apply Measure.le_iff.mpr
    intro S hS
    let g : Tape O K ℝ→((J→ℝ)×(freeIndices key→ℝ)) := fun x=>splitClocks key (fun k=>x (.inr k))
    have hG : MeasurePreserving g ρ (ζ.prod ν) := (split_independent_core_clocks μ key).comp
      (clock_marginal_embedding μ ⟨Sum.inr,Sum.inr_injective⟩)
    have hQ : Measurable q := measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
    have hM : MeasurableSet (Prod.fst⁻¹' S∩E) := (measurable_fst hS).inter hE
    rw [Measure.map_apply hQ hS,Measure.restrict_apply (hQ hS),Measure.map_apply measurable_fst hS,
      Measure.restrict_apply (measurable_fst hS),←hG.measure_preimage hM.nullMeasurableSet]
    apply measure_mono
    intro x hx
    refine ⟨?_,hContain x hx.2⟩
    have hPins : (g x).1=q x := by
      funext j
      change x (.inr (key j))=x (.inr (kind (pin j)))
      rw [hKey]
    change (g x).1∈S
    exact hPins.symm ▸ hx.1
  exact hBound.trans (fixed_pin_sections_dominate_pinned_marginal ζ ν E hE w hSection)

end
end JSP960.TrueFourCycle

