module

public import SATEnergyFixedWindowTollR
public import SATEnergyFixedWindowPayloadTest
@[expose] public section

/-! Rank averaging converted to the actual physical address measure. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport

variable {k : ℕ}

theorem uniform_address (P : RootGate) (G : Fin k → UnitProbe) (s : Bool) (w : LiteralEdgeWorld) :
    ENNReal.ofReal (restoredFee k P G s w) =
      addressAverage (fun i z=>ENNReal.ofReal (gateR k P G s i (rein i z))) w := by
  unfold restoredFee rankMean addressAverage
  rw [integral_fintype Integrable.of_finite,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => smul_nonneg measureReal_nonneg (gateR_b _ _ _ _ _).1),Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [smul_eq_mul,ENNReal.ofReal_mul measureReal_nonneg,measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _),probeMeasure_singleton_weight]
  simp only [Probe.uniform,Fintype.card_fin]
  rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_natCast]

theorem restoredFee_b (P : RootGate) (G : Fin k → UnitProbe) (s : Bool) (w : LiteralEdgeWorld) :
    restoredFee k P G s w ∈ Icc (0:ℝ) 1 := by
  unfold restoredFee rankMean
  refine ⟨integral_nonneg fun _ => (gateR_b _ _ _ _ _).1,?_⟩
  refine le_trans (integral_mono Integrable.of_finite (integrable_const (1:ℝ))
    (fun i => (gateR_b _ _ _ _ _).2)) ?_
  simp

theorem restoredFee_m (P : RootGate) {G : Fin k → UnitProbe} (hG : ∀ j, Measurable (G j))
    (s : Bool) : Measurable (restoredFee k P G s) := by
  have he : restoredFee k P G s = fun w=>
      (addressAverage (fun i z=>ENNReal.ofReal (gateR k P G s i (rein i z))) w).toReal := by
    ext w
    rw [←uniform_address,ENNReal.toReal_ofReal (restoredFee_b _ _ _ _).1]
  rw [he]
  exact (addressAverage_measurable (fun i =>
    ((gateR_m P hG s i).comp (rein_m i)).ennreal_ofReal)).ennreal_toReal

theorem lifted_fee {T : Fin k → Cyl} {G : Fin k → UnitProbe}
    (P : RootGate) (hG : ∀ j, Measurable (G j)) (h : ∀ j, Billed (askC (T j)) (G j))
    (s : Bool) {S : Set SignedLiteralStream} (hS : MeasurableSet S) :
    (∫ w in view s ⁻¹' S,askV (.openWord k P T) s w ∂rootedClauseWarningLaw) ≤
    ∫ w in view s ⁻¹' S,restoredFee k P G s w ∂rootedClauseWarningLaw := by
  have hm := hS.preimage (view_m s)
  rw [←integral_indicator hm,←integral_indicator hm]
  refine compare_payload (f:=vRestricted s S (askV (.openWord k P T) s))
    (g:=vRestricted s S (restoredFee k P G s))
    ((bounded (ν:=rootedClauseWarningLaw) (askV_m _ s) (askV_b _ s)).indicator hm)
    (vRestricted_nonnegative fun w => (askV_b _ _ w).1)
    ((bounded (ν:=rootedClauseWarningLaw) (restoredFee_m P hG s) (restoredFee_b P G s)).indicator hm)
    (vRestricted_nonnegative fun w => (restoredFee_b _ _ _ w).1) ?_
  filter_upwards [payload_test P T s S,Measure.ae_ae_of_ae_compProd (variable_charge P hG h s)]
    with p h1 h2
  filter_upwards [h1,h2] with r hr hg
  refine hr.trans ?_
  by_cases hx : view s (p,r) ∈ S
  · simp only [vRestricted,Set.indicator,mem_preimage,hx,↓reduceIte]
    exact hg
  · simp only [vRestricted,Set.indicator,mem_preimage,hx,↓reduceIte,le_rfl]

#print axioms lifted_fee
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

