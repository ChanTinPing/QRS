module

public import SATReverseWeightedSwap
@[expose] public section

/-! Exact one-round contraction with the physical degree law and the
unordered pair retained as two orientations of the very same product.
No soft-only bound is required of the incoming discrepancy. -/
noncomputable section
open scoped Classical ENNReal Topology
open MeasureTheory Response.ER Response.SATModel.EnergyBridge Filter Set
namespace Response.SATModel.ReverseReport

variable {Ω : Type} [MeasurableSpace Ω]

open NorthRoundState

variable (T : NorthRoundState Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem paid_variable_unit (D : Ω → ℝ) (h : ∀ x,D x ∈ Icc 0 1) (x : Ω) :
    zeroWeight T x * D x ∈ Icc 0 1 := by
  have hw := zeroWeight_range T x
  have hp := (sub_nonneg.mpr (T.U_range x).2.le).trans hw.1
  exact ⟨mul_nonneg hp (h x).1,(mul_le_of_le_one_right hp (h x).2).trans hw.2⟩

theorem paid_variable_integrable (D : Ω → ℝ) (hm : Measurable D) (h : ∀ x,D x ∈ Icc 0 1) :
    Integrable (fun x=>zeroWeight T x * D x) μ :=
  integrable_unit_variable μ ((T.measWitness.mul (measurable_const.sub T.measU)).mul hm)
    (paid_variable_unit T D h)

theorem weighted_drop (D : WholeHalf → ℝ) (hm : Measurable D) (h : ∀ x,D x ∈ Icc 0 1) :
    clausePayment bareRound wholeBareLaw (clauseStep bareRound D) ≤
      (97/100:ℝ)*variablePayment bareRound wholeBareLaw D := by
  let T := bareRound
  let μ := wholeBareLaw
  have hB (s : WholeHalf) : T.roundOperator μ s ≤ (97/100:ℝ)*T.witness s :=
    T.actual_AV_response_le μ bareRound_calibrated (T.U_range s)
  have hB0 (s : WholeHalf) : 0 ≤ T.roundOperator μ s :=
    T.response_nonneg μ _ _ (mul_nonneg (by norm_num) Boundary.density_pos.le) (T.U_range s)
  have hs (x : WholeHalf) : 0 ≤ sideMass T D x :=
    mul_nonneg (sub_nonneg.mpr (T.U_range x).2.le) (h x).1
  have hp (x : WholeHalf) :
      sideMass T D x * T.roundOperator μ x ≤ 97/100 * (zeroWeight T x * D x) := by
    refine (mul_le_mul_of_nonneg_left (hB x) (hs x)).trans_eq ?_
    unfold sideMass zeroWeight
    ring
  have hint : Integrable (fun x=>sideMass T D x * T.roundOperator μ x) μ :=
    integrable_unit_variable μ (((measurable_const.sub T.measU).mul hm).mul
      (T.measRoundOperator μ)) (fun x=>⟨mul_nonneg (hs x) (hB0 x),
      (hp x).trans ((mul_le_of_le_one_left (paid_variable_unit T D h x).1 (by norm_num)).trans
        (paid_variable_unit T D h x).2)⟩)
  rw [paid_swap _ _ D hm h,variablePayment,← integral_const_mul]
  exact integral_mono hint ((paid_variable_integrable T μ D hm h).const_mul _) hp

theorem weighted_eliminate (D : WholeHalf → ℝ) (C : WholeHalf × WholeHalf → ℝ)
    (hm : Measurable D) (h : ∀ x,D x ∈ Icc 0 1) (eV eC : ℝ)
    (hV : variablePayment bareRound wholeBareLaw D ≤ clausePayment bareRound wholeBareLaw C + eV)
    (hC : clausePayment bareRound wholeBareLaw C ≤
      clausePayment bareRound wholeBareLaw (clauseStep bareRound D) + eC) :
    variablePayment bareRound wholeBareLaw D ≤ (100/3)*(eV+eC) := by
  linarith only [hV,hC,weighted_drop D hm h]

#print axioms weighted_drop
#print axioms weighted_eliminate
end Response.SATModel.ReverseReport
