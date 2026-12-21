module

public import SATEnergyFixedWindowMountR
public import SATEnergyFixedWindowPaidR
@[expose] public section

/-! The actual variable entrance inequality closes the second transfer.
Window approximation and repair use exactly the same sampler as the price. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest


theorem restored_charge {k : ℕ} (P : RootGate) {G : Fin k → UnitProbe}
    (hG : ∀ j, Measurable (G j)) (s : Bool)
    {S : Set SignedLiteralStream} (hS : MeasurableSet S) :
    (∫ v in actualVariableNamedStream ⁻¹' testedEvent s S,
       varGate k P G v ∂actualVariableNamedWorldLaw) = Boundary.rate *
      ∫ w in view s ⁻¹' S, restoredFee k P G s w ∂rootedClauseWarningLaw := by
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun w => (var_b P G w).1))
      (var_m P hG).aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun w => (restoredFee_b P G s w).1))
      (restoredFee_m P hG s).aestronglyMeasurable,
    mounted_integral P hG s hS, ENNReal.toReal_mul, ENNReal.toReal_ofReal Boundary.rate_pos.le]

theorem variable_transfer : VariableTransfer := by
  intro k P T G g hG h p s S hS
  have fi := bounded (ν:=actualVariableNamedWorldLaw) (var_m P hG) (var_b P G)
  have hp := projected_integral actualVariableNamedStream_measurable fi p (testedEvent_m s hS)
  rw [restored_charge P hG s hS,paidR g p.1 s hS] at hp
  exact (lifted_fee P hG h s hS).trans (mul_left_cancel₀ Boundary.rate_pos.ne' hp).le

theorem realization_of_price (p : Redraw.PriceOffer newDraw) : Boundary.Realization 0 :=
  realize_two_steps variable_transfer clause_transfer p

#print axioms variable_transfer
#print axioms realization_of_price
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

