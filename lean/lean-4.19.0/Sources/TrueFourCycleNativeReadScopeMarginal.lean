module

public import TrueFourCycleNativeActualMarginalConstraint
@[expose] public section

/-! The old-pin marginal used in the mixed time integral is precisely
the marginal of the real stopped cell after excluding all unread
attachment cones. Projecting to the measured old scope does not alter
the accepted-cell weight. -/
namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival JSP960.BookJointSurvival.FirstRead
open Set MeasureTheory
open scoped ENNReal
noncomputable section

set_option maxHeartbeats 1500000 in
theorem stopped_read_scope_pin_marginal_eq
    {O A J : Type*} [Fintype O] [DecidableEq O] [Countable A]
    (P : Program O ℝ A) (read : Finset O) (accept : List O×A→Prop)
    (hRun : MeasurableFibers (P.run : (O→ℝ)→List O×A))
    (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (pin : J→O) (hPin : ∀ j,pin j∈read) :
    Measure.map (fun x : O→ℝ=>fun j=>x (pin j))
      ((JSP960.PriorityClockLaw.clockMeasure μ).restrict (stoppedScopeCell P read accept)) =
    Measure.map (fun x : ({o : O // o∈read}→ℝ)=>fun j=>x ⟨pin j,hPin j⟩)
      ((Measure.pi (fun _ : {o : O // o∈read}=>μ)).restrict (stoppedScopeLocal P read accept)) := by
  classical
  let S := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : O=>ℝ) (fun o=>o∈read)
  let θ := (Measure.pi (fun _ : {o : O // o∈read}=>μ)).restrict (stoppedScopeLocal P read accept)
  let ν := Measure.pi (fun _ : {o : O // o∉read}=>μ)
  let ρ := (JSP960.PriorityClockLaw.clockMeasure μ).restrict (stoppedScopeCell P read accept)
  let p : ({o : O // o∈read}→ℝ)→(J→ℝ) := fun x j=>x ⟨pin j,hPin j⟩
  have hp : Measurable p := measurable_pi_lambda _ (fun _=>measurable_pi_apply _)
  have hK : Measure.map S ρ=θ.prod ν := stopped_program_product_kernel P read accept hRun μ
  letI : IsProbabilityMeasure ν := by unfold ν; infer_instance
  change Measure.map ((p∘Prod.fst)∘S) ρ=Measure.map p θ
  rw [←Measure.map_map (hp.comp measurable_fst) S.measurable,hK,
    ←Measure.map_map hp measurable_fst,Measure.map_fst_prod,measure_univ,one_smul]

end
end JSP960.TrueFourCycle

