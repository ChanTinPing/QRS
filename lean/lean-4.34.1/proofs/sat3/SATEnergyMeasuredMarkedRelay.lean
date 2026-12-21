module

public import SATEnergyMeasuredRelayRequest
@[expose] public section

/-!
# One physical marked clause, before and after the same compatibility test

Three bare histories are independent before the new clause is exposed.
With a relay child soft, the marked relay cannot violate the original
compatibility test. The direct physical posterior is exactly the
normalized term used by the measured operator.
-/
noncomputable section
open scoped Classical
namespace Response.SATModel.EnergyBridge
open Response.ER Response.ER.Pins MeasureTheory

namespace NorthRoundState
variable {Ω : Type*} [MeasurableSpace Ω] (T : NorthRoundState Ω)

theorem insertedA_range {x z : ℝ} (s : Ω) (hx : x ∈ Set.Ico 0 1) (hz : z ∈ Set.Ico 0 1) :
    T.A s*(1-x*z) ∈ Set.Ioc 0 1 := by
  have hp : 0 ≤ x*z := mul_nonneg hx.1 hz.1
  have hq : x*z < 1 := (mul_le_of_le_one_right hx.1 hz.2.le).trans_lt hx.2
  exact ⟨mul_pos (T.armA s).1 (sub_pos.mpr hq),
    (mul_le_of_le_one_right (T.armA s).1.le (sub_le_self _ hp)).trans (T.armA s).2⟩

theorem insertionNormalizer_pos {x z : ℝ} (s : Ω) (hx : x ∈ Set.Ico 0 1) (hz : z ∈ Set.Ico 0 1) :
    0 < 1-x*z*T.V s := by
  have hW := physical_fieldW_pos (T.armA s) (T.armD s)
  have hp := physical_fieldW_pos (T.insertedA_range s hx hz) (T.armD s)
  rw [fieldW_insert _ _ _ hW.ne'] at hp
  exact pos_of_mul_pos_right hp hW.le

theorem insertionField_C {x z : ℝ} (s : Ω) (hx : x ∈ Set.Ico 0 1) (hz : z ∈ Set.Ico 0 1) :
    fieldC (T.A s*(1-x*z)) (T.D s) = T.C s*(1-x*z)/(1-x*z*T.V s) := by
  unfold C fieldC
  rw [fieldW_insert _ _ _ (physical_fieldW_pos (T.armA s) (T.armD s)).ne']
  change T.A s*(1-x*z)*T.D s/(fieldW (T.A s) (T.D s)*(1-x*z*T.V s)) = _
  field_simp [(T.insertionNormalizer_pos s hx hz).ne', (physical_fieldW_pos (T.armA s) (T.armD s)).ne']

theorem insertionField_U {x z : ℝ} (s : Ω) (hx : x ∈ Set.Ico 0 1) (hz : z ∈ Set.Ico 0 1) :
    fieldU (T.A s*(1-x*z)) (T.D s) = (T.U s+x*z*T.C s)/(1-x*z*T.V s) :=
  fieldU_insert _ _ _ (physical_fieldW_pos (T.armA s) (T.armD s)).ne'
    (T.insertionNormalizer_pos s hx hz).ne'

/-- Uniform domination on the original three independent branches,
including branches whose field is arbitrarily close to one. -/
theorem markedResponse_unit (G : Ω → ℝ) (hg : ∀ s, G s ∈ Set.Icc 0 (T.C s))
    (x s z : Ω) : G x*T.pointwiseResponse (T.U x) s z ∈ Set.Icc 0 1 := by
  let a := T.A s*(1-T.U x*T.U z)
  let d := T.D s
  let N := 1-T.U x*T.U z*T.V s
  have hA : a ∈ Set.Ioc 0 1 := T.insertedA_range s (T.U_range x) (T.U_range z)
  have hD : d ∈ Set.Ioc 0 1 := T.armD s
  have hN : 0 < N := T.insertionNormalizer_pos s (T.U_range x) (T.U_range z)
  have hH : 0 ≤ northWitnessEval (fieldU a d) :=
    (by norm_num : (0:ℝ) ≤ 1).trans (northWitnessEval_range (physical_fieldU_range hA hD)).1
  have hq : T.U z+T.oldFalse z ∈ Set.Icc 0 1 := ⟨
    add_nonneg (T.U_range z).1 (T.falseRange z).1,
    (add_le_add le_rfl ((T.falseRange z).2.trans (sub_le_self _ (T.softRange z).1))).trans (T.UplusC z)⟩
  have hx : G x ≤ 1-T.U x*T.U z := by
    have hmul := mul_le_of_le_one_right (T.U_range x).1 (T.U_range z).2.le
    linarith only [hmul,(hg x).2,T.UplusC x]
  have hprod : 0 ≤ G x*T.soft s*(T.U z+T.oldFalse z) :=
    mul_nonneg (mul_nonneg (hg x).1 (T.softRange s).1) hq.1
  have hbound : G x*T.soft s*(T.U z+T.oldFalse z)/N ≤ fieldC a d := by
    rw [T.insertionField_C s (T.U_range x) (T.U_range z)]
    apply div_le_div_of_nonneg_right _ hN.le
    exact (mul_le_of_le_one_right (mul_nonneg (hg x).1 (T.softRange s).1) hq.2).trans
      ((mul_le_mul hx (T.softRange s).2 (T.softRange s).1
          (sub_nonneg.mpr ((mul_le_of_le_one_right (T.U_range x).1 (T.U_range z).2.le).trans (T.U_range x).2.le))).trans_eq
        (mul_comm _ _))
  unfold pointwiseResponse
  change G x*(T.soft s*(T.U z+T.oldFalse z)/N *
    northWitnessEval ((T.U s+T.U x*T.U z*T.C s)/N)) ∈ Set.Icc 0 1
  rw [← T.insertionField_U s (T.U_range x) (T.U_range z)]
  rw [show G x*(T.soft s*(T.U z+T.oldFalse z)/N*northWitnessEval (fieldU a d)) =
    (G x*T.soft s*(T.U z+T.oldFalse z)/N)*northWitnessEval (fieldU a d) by ring]
  exact ⟨mul_nonneg (div_nonneg hprod hN.le) hH,
    (mul_le_mul_of_nonneg_right hbound hH).trans ((mul_comm _ _).trans_le (northWitness_times_C hA hD))⟩

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- No graph law is needed here: conditional on the three bare branches,
only their finite event reports are used. The equality here is about the
actual successful relay atom, rather than re-sampling the branches after
the compatibility condition. A prior unset/no-earlier-relay requirement
may further reduce the probability. -/
theorem markedResponse_actual_atom (G : Ω → ℝ) (x s z : Ω)
    (μ : Probe.Law X) (ν : Probe.Law Y) (ξ : Probe.Law Z)
    (oldTrue : X → Prop) (leftFalse : Y → Prop) (rightFalse : Z → Prop)
    (ready : X → Prop) (sends : Y → Prop) (oldFalseOrHard : Z → Prop)
    (hsoft : ∀ y, sends y → ¬leftFalse y)
    (h₁ : eventMass μ oldTrue = T.V s) (h₂ : eventMass ν leftFalse = T.U x)
    (h₃ : eventMass ξ rightFalse = T.U z)
    (he₁ : eventMass μ ready = T.soft s) (he₂ : eventMass ν sends = G x)
    (he₃ : eventMass ξ oldFalseOrHard = T.U z+T.oldFalse z) :
    eventMass (selectedRelay μ ν ξ oldTrue leftFalse rightFalse) (tripleEvent ready sends oldFalseOrHard) *
      northWitnessEval (fieldU (T.A s*(1-T.U x*T.U z)) (T.D s)) =
      G x*T.pointwiseResponse (T.U x) s z := by
  have hN : relayNormalizer μ ν ξ oldTrue leftFalse rightFalse = 1-T.U x*T.U z*T.V s := by
    unfold relayNormalizer
    rw [h₁,h₂,h₃]
    ring
  have hp := T.insertionNormalizer_pos s (T.U_range x) (T.U_range z)
  rw [selectedRelay_atom μ ν ξ oldTrue leftFalse rightFalse ready sends oldFalseOrHard hsoft
    (hN.symm ▸ hp),hN,he₁,he₂,he₃,T.insertionField_U s (T.U_range x) (T.U_range z)]
  unfold pointwiseResponse
  ring

end NorthRoundState
#print axioms NorthRoundState.insertionField_C
#print axioms NorthRoundState.markedResponse_unit
#print axioms NorthRoundState.markedResponse_actual_atom
end Response.SATModel.EnergyBridge
