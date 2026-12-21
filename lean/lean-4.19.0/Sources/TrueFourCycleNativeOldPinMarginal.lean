module

public import TrueFourCycleNativeActualPinCoupling
public import Mathlib.MeasureTheory.Measure.WithDensity
@[expose] public section

/-! Transfer a fixed decoded stopped cell jointly with all of its
actually read old pins. An upper bound for each physical fixed-pin
section then becomes domination of the scoped old-clock marginal.
This does not require pointwise comparison of *conditional*
probabilities after an additional future clock restriction. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open Set MeasureTheory
open scoped ENNReal
noncomputable section

theorem map_restrict_eq_of_cell_and_coordinates_conjugate
    {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure X} {ν : Measure Y} {F : X→Y}
    (hF : MeasurePreserving F μ ν)
    (L : Set X) (R : Set Y) (_hL : MeasurableSet L) (hR : MeasurableSet R)
    (hCell : ∀ x,x∈L↔F x∈R)
    (u : X→Z) (v : Y→Z) (hu : Measurable u) (hv : Measurable v)
    (hUV : ∀ x∈L,u x=v (F x)) :
    Measure.map u (μ.restrict L)=Measure.map v (ν.restrict R) := by
  ext S hS
  rw [Measure.map_apply hu hS,Measure.map_apply hv hS,Measure.restrict_apply (hu hS),
    Measure.restrict_apply (hv hS)]
  have hEq : u⁻¹' S∩L = F⁻¹'(v⁻¹' S∩R) := by
    ext x
    constructor
    · rintro ⟨huS,hLx⟩
      change u x∈S at huS
      exact ⟨show v (F x)∈S from hUV x hLx ▸ huS,(hCell x).mp hLx⟩
    · rintro ⟨hvS,hRx⟩
      have hLx := (hCell x).mpr hRx
      change v (F x)∈S at hvS
      exact ⟨show u x∈S from (hUV x hLx).symm ▸ hvS,hLx⟩
  rw [hEq]
  exact hF.measure_preimage ((hv hS).inter hR).nullMeasurableSet

theorem first_read_cell_pin_marginals_exact
    {O K A J : Type*} [Fintype O] [Fintype K] [DecidableEq O] [DecidableEq K]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (kind : O→K) (P : Program O ℝ A)
    (hTrace : MeasurableFibers (fun x : Tape O K ℝ=>
      (P.run (fun o=>x (.inr (kind o)))).1))
    (hFree : ∀ x : Tape O K ℝ,NoConflict kind (P.run (fun o=>x (.inr (kind o)))).1)
    (score : List O×A→Prop) (p : J→O)
    (L : Set (Tape O K ℝ)) (R : Set (Tape O K ℝ))
    (hL : MeasurableSet L) (hR : MeasurableSet R)
    (hLeft : ∀ x,x∈L↔score (P.run (fun o=>x (.inr (kind o)))))
    (hRight : ∀ x,x∈R↔score (P.run (fun o=>x (.inl o))))
    (hRead : ∀ x∈L,∀ j,p j∈(P.run (fun o=>x (.inr (kind o)))).1) :
    Measure.map (fun x : Tape O K ℝ=>fun j=>x (.inr (kind (p j))))
      ((JSP960.PriorityClockLaw.clockMeasure μ).restrict L) =
    Measure.map (fun x : Tape O K ℝ=>fun j=>x (.inl (p j)))
      ((JSP960.PriorityClockLaw.clockMeasure μ).restrict R) := by
  obtain ⟨F,hF,hMatch⟩ := first_read_exact_tape_coupling_with_all_measured_pins μ kind P hTrace hFree
  apply map_restrict_eq_of_cell_and_coordinates_conjugate hF L R hL hR
  · intro x
    rw [hLeft,hRight,(hMatch x).1]
  · exact measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
  · exact measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
  · intro x hx
    funext j
    exact (hMatch x).2 (p j) (hRead x hx j)

theorem fixed_pin_sections_dominate_pinned_marginal
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (E : Set (X×Y)) (hE : MeasurableSet E) (w : X→ℝ≥0∞)
    (h : ∀ x,ν (Prod.mk x⁻¹' E)≤w x) :
    Measure.map Prod.fst ((μ.prod ν).restrict E)≤μ.withDensity w := by
  classical
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.map_apply measurable_fst hS,Measure.restrict_apply (measurable_fst hS),
    Measure.prod_apply ((measurable_fst hS).inter hE),withDensity_apply _ hS]
  have hSect (x : X) : Prod.mk x⁻¹'(Prod.fst⁻¹' S∩E)=if x∈S then Prod.mk x⁻¹' E else ∅ := by
    by_cases hx : x∈S <;> ext y <;> simp [hx]
  simp_rw [hSect,apply_ite ν,measure_empty]
  change (∫⁻ x, S.indicator (fun t=>ν (Prod.mk t ⁻¹' E)) x ∂μ)≤_
  rw [lintegral_indicator hS]
  exact lintegral_mono (fun x=>h x)

end
end JSP960.TrueFourCycle

