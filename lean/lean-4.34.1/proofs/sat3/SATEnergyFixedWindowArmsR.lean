module

public import SATEnergyFixedWindowDual
public import SATEnergyFixedWindowScoreR
public import SATEnergyFixedWindowClauseBridge
@[expose] public section

/-! Before projecting, the signed-entrance restriction of the named
measure is a single arm sum. No independence of the address and labels
is assumed. -/
noncomputable section
open scoped Classical ENNReal ProbabilityTheory
open MeasureTheory Filter Set Response.ER
set_option Elab.async false
set_option maxHeartbeats 530000
namespace Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
open RepairClockInput StreamTest

open ReverseReport

def sideCost (s : Bool) (S : Set SignedLiteralStream) (f : RootVariableWorld × ℕ → ℝ≥0∞)
    (i : ℕ) (v : RootVariableWorld) :=
  (actualVariableNamedStream ⁻¹' S).indicator f (v,addrR s v i)

theorem sideCost_m (s : Bool) {S : Set SignedLiteralStream} (hS : MeasurableSet S)
    {f : RootVariableWorld × ℕ → ℝ≥0∞} (hf : Measurable f) (i : ℕ) :
    Measurable (sideCost s S f i) :=
  (hf.indicator (hS.preimage actualVariableNamedStream_measurable)).comp
    (measurable_id.prodMk (addrR_m s i))

theorem label_at (s : Bool) (v : RootVariableWorld) (i : Fin (originalSignArm v.1 s).1) :
    ((actualVariableNamedStream (v,addrR s v i.val)).val 0).1 = s := by
  cases s
  · exact congrArg Prod.fst (namedR_l true 0 v i)
  · exact congrArg Prod.fst (namedR_r true 0 v i)

theorem signed_named (s : Bool) {S : Set SignedLiteralStream} (hS : MeasurableSet S)
    {f : RootVariableWorld × ℕ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z in actualVariableNamedStream ⁻¹' testedEvent s S, f z ∂actualVariableNamedWorldLaw) =
      ∫⁻ v,armSum s (sideCost s S f) v ∂rootedVariableMarkedLaw := by
  let U := actualVariableNamedStream ⁻¹' testedEvent s S
  have hu : MeasurableSet U := (testedEvent_m s hS).preimage actualVariableNamedStream_measurable
  rw [←lintegral_indicator hu,actualVariableNamedWorldLaw,
    lintegral_namedPhysicalPorts _ actualVariableDegree_measurable (hf.indicator hu)]
  apply lintegral_congr
  intro v
  have H (a : Bool) (i : Fin (originalSignArm v.1 a).1) :
      U.indicator f (v,addrR a v i.val) = if a=s then sideCost a S f i.val v else 0 := by
    have he : (v,addrR a v i.val) ∈ U ↔ a=s ∧ actualVariableNamedStream (v,addrR a v i.val) ∈ S := by
      change (_ ∧ _) ↔ _
      rw [label_at a v i]
    simp only [sideCost,Set.indicator,he,mem_preimage]
    by_cases ha : a=s <;> simp [ha]
  unfold actualVariableDegree
  rw [Fin.sum_univ_add]
  change (∑ i : Fin (originalSignArm v.1 false).1,U.indicator f (v,addrR false v i.val)) +
    (∑ i : Fin (originalSignArm v.1 true).1,U.indicator f (v,addrR true v i.val)) = _
  cases s <;> simp [H,armSum]

variable {k : ℕ}

def mounted (k : ℕ) (P : RootGate) (G : Fin k → UnitProbe) (s : Bool)
    (S : Set SignedLiteralStream) (i : ℕ) (v : RootVariableWorld) :=
  if streamR s v (addrR s v i) ∈ S then ENNReal.ofReal (gateR k P G s i v) else 0

theorem mounted_m {G : Fin k → UnitProbe} (P : RootGate) (h : ∀ j, Measurable (G j))
    (s : Bool) {S : Set SignedLiteralStream} (hS : MeasurableSet S) (i : ℕ) :
    Measurable (mounted k P G s S i) := by
  have hh : Measurable (fun z : RootVariableWorld × ℕ => streamR s z.1 z.2) :=
    measurable_from_prod_countable_left (streamR_m s)
  exact Measurable.ite (hS.preimage (hh.comp (measurable_id.prodMk (addrR_m s i))))
    (gateR_m P h s i).ennreal_ofReal measurable_const

theorem mounted_swap (P : RootGate) (G : Fin k → UnitProbe) (S : Set SignedLiteralStream) :
    Flips (sideCost false S (ENNReal.ofReal ∘ varGate k P G)) (mounted k P G false S) := by
  intro p r i
  have he : streamR false (p.swap,assembledHalf _ (swapStarChildReports p r)) i.val =
      actualVariableNamedStream ((p,assembledHalf _ r),i.val) :=
    Subtype.ext (funext fun d => congrArg atPortLabel (namedR_swap d p r i.val))
  simp only [sideCost,mounted,addrR,Bool.false_eq_true,↓reduceIte,Set.indicator,
    mem_preimage,Function.comp_apply,he,gateR_neg]

theorem mounted_pos (P : RootGate) (G : Fin k → UnitProbe) (S : Set SignedLiteralStream) :
    sideCost true S (ENNReal.ofReal ∘ varGate k P G) = mounted k P G true S := by
  funext i v
  unfold sideCost mounted
  rw [gateR_pos]
  rfl

#print axioms signed_named
#print axioms mounted_swap
end Response.SATModel.EnergyBridge.WindowTrace.FixedBank.Palm
end
