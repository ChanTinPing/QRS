module

public import SATReverseSpineGeometric
public import SATEnergyLiteralSpineReverse
@[expose] public section

/-! Plug the arbitrary frozen starting value into the actual finite
Poisson tree after peeling the physical labels, never conditioning
the Palm space on the leaf taking that value. -/
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory Filter Response.ER Response.SAT
open Response.SATModel Response.SATModel.EnergyBridge
namespace Response.SATModel.ReverseReport

def toConditionalSpine : (n : ℕ) → LiteralOuterSpine n → Spine n
  | 0,x => x
  | n+1,(u,v) => (u,toConditionalSpine n v)

theorem toConditionalSpine_preserving (n : ℕ) :
    MeasurePreserving (toConditionalSpine n) (literalOuterSpineLaw n) (spineLaw n) := by
  induction n with
  | zero => exact MeasurePreserving.id _
  | succ n ih =>
      have h : MeasurePreserving (id : SignedSlotEnvironment→SpineSlot)
          (physicalSignedEnvironmentLaw Boundary.prior Boundary.rate) spineSlotLaw :=
        MeasurePreserving.id _
      exact h.prod ih

theorem lemma_actualCondSpine_hist (n : ℕ) {G : UnitInterval × Spine n → ℝ≥0∞}
    (hG : Measurable G) :
    (∫⁻ w,literalSpineRead n (fun z => G (z.1,toConditionalSpine n (literalSpineReverse n z.2))) w
      ∂(bareWindowLaw n).toMeasure) =
      ∫⁻ z,G z ∂Boundary.prior.toMeasure.prod (spineLaw n) := by
  have he := (MeasurePreserving.id Boundary.prior.toMeasure).prod (toConditionalSpine_preserving n)
  let F := fun z : UnitInterval×LiteralOuterSpine n => G (z.1,toConditionalSpine n z.2)
  have hf : Measurable F := hG.comp he.measurable
  rw [show (fun w => literalSpineRead n
      (fun z => G (z.1,toConditionalSpine n (literalSpineReverse n z.2))) w) =
      fun w => literalSpineRead n (fun z => F (z.1,literalSpineReverse n z.2)) w by rfl]
  rw [actual_full_spine_read_reversed n hf]
  exact he.lintegral_comp hG

theorem actual_fixedLeaf_slope_charge :
    ∃ η : ℝ,0<η ∧ ∀ (n : ℕ) (x : UnitInterval),x.val∈Ioo (0:ℝ) 1 →
      (∫⁻ w,literalSpineRead n (fun z =>
        let p := toConditionalSpine n (literalSpineReverse n z.2)
        spineSquare n x p*ennEndWeight η (spineOut n x p)) w
        ∂(bareWindowLaw n).toMeasure) ≤
        (999/1000:ℝ≥0∞)^n*ennEndWeight η x := by
  obtain ⟨η,hη,h⟩ := conditionalSpine_geometric
  refine ⟨η,hη,fun n x hx => ?_⟩
  let G := fun z : UnitInterval×Spine n =>
    spineSquare n x z.2*ennEndWeight η (spineOut n x z.2)
  have hp : Measurable (fun z : UnitInterval × Spine n => (x,z.2)) :=
    measurable_const.prodMk measurable_snd
  have hG : Measurable G := ((spineSquare_measurable n).comp hp).mul
    ((ennEndWeight_measurable η).comp ((spineOut_measurable n).comp hp))
  change (∫⁻ w,literalSpineRead n (fun z => G (z.1,toConditionalSpine n
    (literalSpineReverse n z.2))) w ∂(bareWindowLaw n).toMeasure) ≤ _
  rw [lemma_actualCondSpine_hist n hG,lintegral_prod _ hG.aemeasurable]
  change (∫⁻ _u, (∫⁻ t,spineSquare n x t*ennEndWeight η (spineOut n x t) ∂spineLaw n)
    ∂Boundary.prior.toMeasure)≤_
  simpa only [lintegral_const,measure_univ,mul_one] using h n x hx

#print axioms lemma_actualCondSpine_hist
#print axioms actual_fixedLeaf_slope_charge
end Response.SATModel.ReverseReport

