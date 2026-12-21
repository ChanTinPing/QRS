module

public import SATEnergyFixedWindowArmsR
public import SATEnergyFixedWindowAverageR
@[expose] public section

/-! Recover the actual fee by Palm re-rooting, testing on the same stream
both before and after the random insertion. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport

variable {k : ℕ}

theorem var_m (P : RootGate) {G : Fin k → UnitProbe} (h : ∀ j, Measurable (G j)) :
    Measurable (varGate k P G) := by
  have hm : Measurable (variableGate k P) :=
    (measurable_of_countable _).comp (actualVariableNamedRead_measurable 0)
  exact Measurable.ite (hm.eq measurable_const).setOf
    (trueVariableVector_measurable (extendProbe_measurable h)) measurable_const

theorem var_b (P : RootGate) (G : Fin k → UnitProbe) (w) :
    varGate k P G w ∈ Set.Icc (0:ℝ) 1 := by
  unfold varGate retain
  split
  · exact trueVariableVector_unit _ w
  · exact ⟨le_rfl,zero_le_one⟩

theorem mount_fee (P : RootGate) (G : Fin k → UnitProbe) (s : Bool) (S : Set SignedLiteralStream) :
    ∀ᵐ w ∂rootedClauseWarningLaw,
    addressAverage (fun i z=>mounted k P G s S i (rein i z)) w =
      (view s ⁻¹' S).indicator (fun z=>ENNReal.ofReal (restoredFee k P G s z)) w := by
  filter_upwards [actualRootedClause_matches,entrance_bare] with w hw he
  have hx (i : Fin (palmDegree w+1)) :
      streamR s (rein i.val w) (addrR s (rein i.val w) i.val) = view s w := by
    rw [rein_grow w i]
    exact observe_entry s hw he i
  rw [Set.indicator_apply,mem_preimage,uniform_address]
  by_cases h : view s w ∈ S
  · rw [ite_eq_left h]
    unfold addressAverage
    congr 1
    refine Finset.sum_congr rfl ?_
    intro i _
    simp only [mounted,hx i,ite_eq_left h]
  · rw [ite_eq_right h]
    unfold addressAverage
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero ?_)
    intro i _
    simp only [mounted,hx i,ite_eq_right h]

theorem mounted_integral (P : RootGate) {G : Fin k → UnitProbe} (hG : ∀ j, Measurable (G j))
    (s : Bool) {S : Set SignedLiteralStream} (hS : MeasurableSet S) :
    (∫⁻ v in actualVariableNamedStream ⁻¹' testedEvent s S,
       ENNReal.ofReal (varGate k P G v) ∂actualVariableNamedWorldLaw) = ENNReal.ofReal Boundary.rate *
      ∫⁻ w in view s ⁻¹' S, ENNReal.ofReal (restoredFee k P G s w) ∂rootedClauseWarningLaw := by
  have hf : Measurable (ENNReal.ofReal ∘ varGate k P G) := (var_m P hG).ennreal_ofReal
  refine (signed_named s hS hf).trans ?_
  refine Eq.trans ?_ ((rein_palm _ (mounted_m P hG s hS)).trans ?_)
  · cases s
    · exact armSum_reflect (sideCost_m false hS hf) (mounted_m P hG false hS) (mounted_swap P G S)
    · rw [mounted_pos]
      exact armSum_int true (mounted_m P hG true hS)
  · rw [←lintegral_indicator (hS.preimage (view_m s))]
    exact congrArg (fun z=>ENNReal.ofReal Boundary.rate * z) (lintegral_congr_ae (mount_fee P G s S))

#print axioms mounted_integral
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end

