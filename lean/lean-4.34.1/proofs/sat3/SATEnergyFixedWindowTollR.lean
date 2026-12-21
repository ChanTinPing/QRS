module

public import SATEnergyFixedWindowSheet
public import SATEnergyFixedWindowLiftR
@[expose] public section

/-! Transport all billed children, not only a marginal, to the true
variable gate. The random address is independent of the real input. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport
variable {k : ℕ}

theorem chargeProduct {p : WholeHalf} (s : Bool) (i : Slot p) (d : ℕ)
    (hd : d = sizes p false + sizes p true + 1)
    (j : ℕ) (hj : j=(Order.palm (N:=sizes p) (!s) i none).val) (g : ℕ → ℝ) :
    (∏ x : Fin d, if x.val=j then (1:ℝ) else g x.val) =
      ∏ c : PhysicalClauseIndex p,g (slotV s p i c) := by
  let E := Order.palm (N:=sizes p) (!s) i
  let J : Option (PhysicalClauseIndex p) ≃ Fin d := E.trans (finCongr hd.symm)
  rw [← J.prod_comp, Fintype.prod_option]
  have ha : (J none).val=j := hj.symm
  rw [ite_eq_left ha,one_mul]
  apply Finset.prod_congr rfl
  intro c _
  have he : (J (some c)).val ≠ j := fun h =>
    Option.some_ne_none c (J.injective (Fin.ext (h.trans ha.symm)))
  rw [ite_eq_right he]
  exact congrArg g (slot_order s p i c).symm

def restoredFee (k : ℕ) (P : RootGate) (G : Fin k → UnitProbe) (s : Bool) (w : LiteralEdgeWorld) :=
  rankMean (palmDegree w) fun j => gateR k P G s j.val (rein j.val w)

theorem variable_charge {T : Fin k → Cyl} {G : Fin k → UnitProbe}
    (P : RootGate) (hG : ∀ j, Measurable (G j)) (h : ∀ j, Billed (askC (T j)) (G j)) (s : Bool) :
    ∀ᵐ w ∂rootedClauseWarningLaw,
      tollV P T s (R w.2).2 w.1.1 w.2.1 ≤ restoredFee k P G s w := by
  filter_upwards [actualRootedClause_matches,entrance_bare,fan_paid hG h s] with w hw he hp
  unfold tollV restoredFee rankMean
  apply integral_mono Integrable.of_finite Integrable.of_finite
  intro i
  change (if rootAccept k P (wordV s (R w.2).2 w.1.1 w.2.1 i) then _ else 0) ≤
    gateR k P G s i.val (rein i.val w)
  rw [rein_grow w i,gateR,sheet hw he]
  split
  · rw [chargeProduct s i _ (length_grow s w i) _ (point_order s w i)
      (fun j => (extendProbe G j (streamR s (grow w i) j)).val)]
    refine Finset.prod_le_prod₀ ?_ (fun c _ => hp i c)
    intro c _
    exact integral_nonneg fun u => (childValue_b (queryV T s w.1.1 i c) (shade s c.1)
      (issue (R w.2).2 w.1.1 w.2.1 c.1) w.1.1 c u).1
  · exact le_rfl

#print axioms variable_charge
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
