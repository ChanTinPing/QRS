module

public import SATEnergyWeightedArmMark
@[expose] public section

/-! The literal finite bare tree obeys an exact one-layer integral
identity before applying any derivative bound or finite approximation. -/
noncomputable section
open scoped Classical ENNReal
open MeasureTheory Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def bothSignedMarkedRead {X : Type} (f : X→UnitInterval) (B : X→ℝ≥0∞)
    (H : UnitInterval→ℝ≥0∞) (p : PhysicalArmPacket X×PhysicalArmPacket X) : ℝ≥0∞ :=
  sideMarkedRead (weightedSlotBoth f B false H) p + sideMarkedRead (weightedSlotBoth f B true H) p.swap

theorem bothSignedMarkedRead_measurable {X : Type} [MeasurableSpace X]
    {f : X→UnitInterval} (hf : Measurable f) {B : X→ℝ≥0∞} (hB : Measurable B)
    {H : UnitInterval→ℝ≥0∞} (hH : Measurable H) :
    Measurable (bothSignedMarkedRead f B H) :=
  (sideMarkedRead_measurable _ (weightedSlotBoth_measurable hf hB false hH)).add
    ((sideMarkedRead_measurable _ (weightedSlotBoth_measurable hf hB true hH)).comp measurable_swap)

theorem bothSignedMarked_integral {X : Type} [MeasurableSpace X]
    (P : ProbabilityMeasure X) {f : X→UnitInterval} (hf : Measurable f) (ρ : Law)
    (hμ : Measure.map f P.toMeasure=ρ.toMeasure) {d : ℝ} (hd : 0≤d)
    {B : X→ℝ≥0∞} (hB : Measurable B) {H : UnitInterval→ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p,bothSignedMarkedRead f B H p ∂(physicalChildArmPrior P d).toMeasure.prod
      (physicalChildArmPrior P d).toMeasure) =
    ∫⁻ w,B w * ennActualSquaredStep ρ d H (f w) ∂P.toMeasure := by
  unfold bothSignedMarkedRead
  rw [lintegral_add_left (sideMarkedRead_measurable _ (weightedSlotBoth_measurable hf hB false hH)),
    (Measure.measurePreserving_swap (μ:=(physicalChildArmPrior P d).toMeasure)
      (ν:=(physicalChildArmPrior P d).toMeasure)).lintegral_comp
      (sideMarkedRead_measurable _ (weightedSlotBoth_measurable hf hB true hH))]
  rw [weighted_side_mark_budget P hf ρ hμ hd hB false hH,weighted_side_mark_budget P hf ρ hμ hd hB true hH]
  let z := 2*ENNReal.ofReal d
  unfold ennActualSquaredStep
  have he (w : X) : B w*(z*(ennActualSignedStep ρ d false H (f w)+ennActualSignedStep ρ d true H (f w))) =
      z*(B w*ennActualSignedStep ρ d false H (f w))+z*(B w*ennActualSignedStep ρ d true H (f w)) := by
    rw [mul_left_comm (B w) z,mul_add,mul_add]
  change _ = ∫⁻ w,B w*(z*(ennActualSignedStep ρ d false H (f w)+
    ennActualSignedStep ρ d true H (f w))) ∂P.toMeasure
  rw [show (∫⁻ w,B w*(z*(ennActualSignedStep ρ d false H (f w)+
    ennActualSignedStep ρ d true H (f w))) ∂P.toMeasure)=
    ∫⁻ w,z*(B w*ennActualSignedStep ρ d false H (f w))+z*(B w*ennActualSignedStep ρ d true H (f w))
      ∂P.toMeasure from lintegral_congr he]
  let g := fun (b : Bool) (w : X) => B w*ennActualSignedStep ρ d b H (f w)
  have hg (b : Bool) : Measurable (g b) := hB.mul ((ennActualSignedStep_measurable ρ d b H hH).comp hf)
  have hzg : Measurable (fun w : X => z*g false w) := measurable_const.mul (hg false)
  change z*(∫⁻ w,g false w ∂P.toMeasure)+z*(∫⁻ w,g true w ∂P.toMeasure)=
    ∫⁻ w,z*g false w+z*g true w ∂P.toMeasure
  calc
    _ = (∫⁻ w,z*g false w ∂P.toMeasure)+(∫⁻ w,z*g true w ∂P.toMeasure) :=
      congrArg₂ (·+·) (lintegral_const_mul z (hg false)).symm (lintegral_const_mul z (hg true)).symm
    _ = _ := (lintegral_add_left hzg _).symm


def trueLeafSlopeMass : (n : ℕ) → FieldWindow n → ℝ≥0∞
  | 0,_ => 1
  | n+1,p => bothSignedMarkedRead (windowField n) (trueLeafSlopeMass n) (fun _ => 1) p

theorem trueLeafSlopeMass_measurable (n : ℕ) : Measurable (trueLeafSlopeMass n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact bothSignedMarkedRead_measurable (windowField_meas n) ih measurable_const

theorem true_window_marked_step {n : ℕ} {H : UnitInterval→ℝ≥0∞} (hH : Measurable H) :
    (∫⁻ p,bothSignedMarkedRead (windowField n) (trueLeafSlopeMass n) H p
      ∂(bareWindowLaw (n+1)).toMeasure) =
    ∫⁻ w,trueLeafSlopeMass n w * ennActualSquaredStep Response.SATModel.Boundary.prior
      Response.SATModel.Boundary.rate H (windowField n w) ∂(bareWindowLaw n).toMeasure := by
  have hd := Response.SATModel.Boundary.rate_mem
  unfold Response.SATModel.Field.Rates Response.SATModel.Field.lo Response.SATModel.Field.lower at hd
  exact bothSignedMarked_integral (bareWindowLaw n) (windowField_meas n) Response.SATModel.Boundary.prior
    (stationary_windowField_law n) (by linarith only [hd.1]) (trueLeafSlopeMass_measurable n) hH

#print axioms bothSignedMarked_integral
#print axioms true_window_marked_step
end Response.SATModel.EnergyBridge
