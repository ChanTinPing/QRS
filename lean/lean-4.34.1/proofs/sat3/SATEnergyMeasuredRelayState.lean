module

public import SATEnergyMeasuredClockWitness
public import SATEnergyRelayRealLoss
public import SATEnergyIndependentSeries
public import SATEnergyRelayMean
@[expose] public section

/-!
# An exact measured North-II relay response

A measured variable-cavity state carries its two bare survival
probabilities, its true unassigned soft mass, and its assigned false
soft mass. The second state is the fresh sibling, not a resampled past
of the first state. The real denominator and its power-series readout
are now provably the same expression. Construction of these states
from the global microbatch process is kept separate.
-/
noncomputable section
open scoped Classical BigOperators
namespace Response.SATModel.EnergyBridge
open Finset Filter MeasureTheory Response.SATSign.Schur

structure NorthRoundState (Ω : Type*) [MeasurableSpace Ω] where
  A : Ω → ℝ
  D : Ω → ℝ
  soft : Ω → ℝ
  oldFalse : Ω → ℝ
  measA : Measurable A
  measD : Measurable D
  measSoft : Measurable soft
  measOldFalse : Measurable oldFalse
  armA : ∀ ω, A ω ∈ Set.Ioc 0 1
  armD : ∀ ω, D ω ∈ Set.Ioc 0 1
  softRange : ∀ ω, soft ω ∈ Set.Icc 0 (fieldC (A ω) (D ω))
  falseRange : ∀ ω, oldFalse ω ∈ Set.Icc 0 (fieldC (A ω) (D ω)-soft ω)

namespace NorthRoundState
variable {Ω : Type*} [MeasurableSpace Ω] (T : NorthRoundState Ω)

def U (s : Ω) := fieldU (T.A s) (T.D s)
def V (s : Ω) := fieldV (T.A s) (T.D s)
def C (s : Ω) := fieldC (T.A s) (T.D s)
def row (n : ℕ) (s : Ω) := localRelayRow (T.A s) (T.D s) schurWitness n

def softCoeff (n : ℕ) (s : Ω) := T.soft s / T.C s * T.row n s
def lossCoeff (n : ℕ) (s : Ω) := (1-T.soft s / T.C s) * T.row n s
def siblingCoeff (n : ℕ) (s : Ω) := (T.U s + T.oldFalse s) * (T.U s)^n

theorem U_range (s : Ω) : T.U s ∈ Set.Ico 0 1 := physical_fieldU_range (T.armA s) (T.armD s)
theorem C_pos (s : Ω) : 0 < T.C s := fieldC_pos_of_arms (T.armA s) (T.armD s)
theorem row_range (n : ℕ) (s : Ω) : T.row n s ∈ Set.Icc 0 1 :=
  localRelayRow_unit (T.armA s) (T.armD s) schurWitness schurWitness_unit n

theorem softFrac_range (s : Ω) : T.soft s/T.C s ∈ Set.Icc 0 1 :=
  ⟨div_nonneg (T.softRange s).1 (T.C_pos s).le, (div_le_one (T.C_pos s)).mpr (T.softRange s).2⟩

theorem softCoeff_range (n : ℕ) (s : Ω) : T.softCoeff n s ∈ Set.Icc 0 1 := by
  unfold softCoeff
  exact ⟨mul_nonneg (T.softFrac_range s).1 (T.row_range n s).1,
    (mul_le_of_le_one_right (T.softFrac_range s).1 (T.row_range n s).2).trans (T.softFrac_range s).2⟩

theorem lossCoeff_range (n : ℕ) (s : Ω) : T.lossCoeff n s ∈ Set.Icc 0 1 := by
  unfold lossCoeff
  exact ⟨mul_nonneg (sub_nonneg.mpr (T.softFrac_range s).2) (T.row_range n s).1,
    (mul_le_of_le_one_right (sub_nonneg.mpr (T.softFrac_range s).2) (T.row_range n s).2).trans
      (sub_le_self _ (T.softFrac_range s).1)⟩

theorem siblingCoeff_range (n : ℕ) (s : Ω) : T.siblingCoeff n s ∈ Set.Icc 0 1 := by
  have hx : T.U s+T.oldFalse s ≤ 1 := by
    calc
      _ ≤ T.U s + T.C s :=
        add_le_add le_rfl ((T.falseRange s).2.trans (sub_le_self _ (T.softRange s).1))
      _ ≤ _ := physical_fieldU_plus_C (T.armA s) (T.armD s)
  have hp : (T.U s)^n ≤ 1 := pow_le_one₀ (T.U_range s).1 (T.U_range s).2.le
  have hn : 0 ≤ T.U s+T.oldFalse s := add_nonneg (T.U_range s).1 (T.falseRange s).1
  unfold siblingCoeff
  exact ⟨mul_nonneg hn (pow_nonneg (T.U_range s).1 _), (mul_le_of_le_one_right hn hp).trans hx⟩

theorem measU : Measurable T.U := by
  unfold U fieldU fieldW
  have hA := T.measA
  have hD := T.measD
  fun_prop

theorem measC : Measurable T.C := by
  unfold C fieldC fieldW
  have hA := T.measA
  have hD := T.measD
  fun_prop

theorem measRow (n : ℕ) : Measurable (T.row n) := by
  unfold row localRelayRow
  apply Measurable.tsum
  intro a
  have hA := T.measA
  have hD := T.measD
  have hL : Measurable (fun s => localArmWeight (T.D s) schurWitness a) := by
    unfold localArmWeight
    apply Finset.measurable_sum
    intro j _
    unfold waitMass binMass
    fun_prop
  have hW : Measurable (fun s : Ω => waitMass (T.A s) n a) := by
    unfold waitMass binMass
    fun_prop
  exact hW.mul hL

theorem measSoftCoeff (n : ℕ) : Measurable (T.softCoeff n) :=
  (T.measSoft.div T.measC).mul (T.measRow n)

theorem measLossCoeff (n : ℕ) : Measurable (T.lossCoeff n) :=
  (measurable_const.sub (T.measSoft.div T.measC)).mul (T.measRow n)

theorem measSiblingCoeff (n : ℕ) : Measurable (T.siblingCoeff n) :=
  (T.measU.add T.measOldFalse).mul (T.measU.pow_const _)

def pointwiseResponse (x : ℝ) (s z : Ω) : ℝ :=
  let w := x*T.U z
  T.soft s * (T.U z+T.oldFalse z)/(1-w*T.V s) *
    northWitnessEval ((T.U s+w*T.C s)/(1-w*T.V s))

theorem pointwiseResponse_eq (x : ℝ) (hx : x ∈ Set.Ico 0 1) (s z : Ω) :
    T.pointwiseResponse x s z = ∑' n, T.softCoeff n s*T.siblingCoeff n z*x^n := by
  let w := x*T.U z
  have hw : w ∈ Set.Ico 0 1 :=
    ⟨mul_nonneg hx.1 (T.U_range z).1,
      (mul_le_of_le_one_right hx.1 (T.U_range z).2.le).trans_lt hx.2⟩
  unfold pointwiseResponse northWitnessEval
  change T.soft s * (T.U z+T.oldFalse z)/(1-w*T.V s) *
    (∑' j, schurWitness j*((T.U s+w*T.C s)/(1-w*T.V s))^j) = _
  rw [show T.soft s*(T.U z+T.oldFalse z)/(1-w*T.V s) =
    (T.U z+T.oldFalse z)*(T.soft s/(1-w*T.V s)) by ring, mul_assoc]
  have he := physical_softRelay_full_response (S := T.soft s)
    (T.armA s) (T.armD s) hw schurWitness schurWitness_unit
  have he' : (∑' n, T.softCoeff n s*w^n) =
      T.soft s/(1-w*T.V s) * (∑' j,schurWitness j*((T.U s+w*T.C s)/(1-w*T.V s))^j) := he
  rw [← he',← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold w siblingCoeff
  rw [mul_pow]
  ring

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

def response (d x : ℝ) :=
  d*(∫ s, ∫ z,T.pointwiseResponse x s z ∂μ ∂μ)

theorem response_coefficients (d x : ℝ) (hx : x ∈ Set.Ico 0 1) :
    T.response μ d x =
      ∑' n, (d*(∫ s,T.softCoeff n s ∂μ)*(∫ z,T.siblingCoeff n z ∂μ))*x^n := by
  unfold response
  simp_rw [T.pointwiseResponse_eq x hx]
  rw [integrate_independent_series μ μ _ _ hx T.measSoftCoeff T.measSiblingCoeff T.softCoeff_range T.siblingCoeff_range,
    ← tsum_mul_left]
  exact tsum_congr (fun _ => by ring)

end NorthRoundState

#print axioms NorthRoundState.response_coefficients
end Response.SATModel.EnergyBridge
