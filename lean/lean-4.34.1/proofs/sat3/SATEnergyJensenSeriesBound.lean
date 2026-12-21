module

public import SATEnergyJensenReadBounds
public import SATEnergyWeightedMomentSeries
@[expose] public section

/-! Sum the certified first 27 moment coefficients and their positive
geometric tail. The fixed polynomial endpoint is the actual inequality
for the scalar/sibling-integrated diluted witness. -/
noncomputable section
open scoped BigOperators
open MeasureTheory Finset Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

def witnessTail : ℝ := 183674915469/2500000000000

set_option maxHeartbeats 2400000 in
theorem jensenEnvelope_rows (x : ℝ) :
    jensenEnvelope x=(12801/1000:ℝ)*((1-x)*(∑ i∈range 27,(jensenRowR i:ℝ)*x^i)+
      witnessTail*x^27) := by
  norm_num [jensenEnvelope,jensenRowR,jensenRowsNano,witnessTail,sum_range_succ]

theorem witnessCoeff_summable (ρ : Law) {x : ℝ} (hx : x∈Set.Ico 0 1) :
    Summable (fun j => x^j*witnessCoeff ρ j) := by
  have hnorm : ‖x‖<1 := by rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2
  have hs := ((hasSum_choose_mul_geometric_of_norm_lt_one 1 hnorm).mul_left 2).summable
  have hs' : Summable (fun j : ℕ => 2*(((j:ℝ)+1)*x^j)) := by
    simpa only [Nat.choose_one_right,Nat.cast_succ] using hs
  refine hs'.of_nonneg_of_le ?_ ?_
  · intro j
    exact mul_nonneg (pow_nonneg hx.1 _) (mul_nonneg (Response.SATModel.moment_mem _ _).1
      (integral_nonneg (fun z => (witnessCoeff_bounds j z).1)))
  · intro j
    have h : (∫ z,witnessReadCoeff j z ∂ρ.toMeasure) ≤ 2*((j:ℝ)+1) :=
      (integral_mono ((Response.SAT.compact_int (witnessReadCoeff_continuous j))) (integrable_const _)
        (fun z => (witnessCoeff_bounds j z).2)).trans_eq (by simp)
    have h' : witnessCoeff ρ j ≤ 2*((j:ℝ)+1) :=
      (mul_le_of_le_one_left (integral_nonneg (fun z => (witnessCoeff_bounds j z).1))
        (Response.SATModel.moment_mem _ _).2).trans h
    exact (mul_le_mul_of_nonneg_left h' (pow_nonneg hx.1 _)).trans_eq (by ring)

set_option maxHeartbeats 600000 in
theorem witness_series_bound (ρ : Law) (hp : ρ ∈ Response.SATModel.Field.Box)
    (hBudget : Regular ρ ∧ Response.SATModel.invMoment ρ≤5) {x : ℝ} (hx : x∈Set.Ico 0 1) :
    (12801/1000:ℝ)*(1-x)*(∑' j,x^j*witnessCoeff ρ j) ≤ 996/1000 := by
  have hs := witnessCoeff_summable ρ hx
  have hG := hasSum_geometric_of_norm_lt_one (show ‖x‖<1 by
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2)
  have hsT : Summable (fun j => x^(j+27)*witnessCoeff ρ (j+27)) := (summable_nat_add_iff 27).2 hs
  have hTail : (∑' j,x^(j+27)*witnessCoeff ρ (j+27)) ≤
      witnessTail*x^27/(1-x) := by
    have hS := hG.mul_left (witnessTail*x^27)
    have hC : ∀ j : ℕ,x^(j+27)*witnessCoeff ρ (j+27)≤(witnessTail*x^27)*x^j := by
      intro j
      exact (mul_le_mul_of_nonneg_left (witnessCoeff_tail_bound ρ hp hBudget _ (by omega))
        (pow_nonneg hx.1 _)).trans_eq (by rw [pow_add]; unfold witnessTail; ring)
    exact (hsT.tsum_le_tsum hC hS.summable).trans_eq (by rw [hS.tsum_eq,div_eq_mul_inv])
  have hHead : ∑ i∈range 27,x^i*witnessCoeff ρ i ≤ ∑ i∈range 27,(jensenRowR i:ℝ)*x^i := by
    apply sum_le_sum
    intro i hi
    exact (mul_le_mul_of_nonneg_left (witnessCoeff_finite_bound ρ hp i (mem_range.mp hi))
      (pow_nonneg hx.1 _)).trans_eq (mul_comm _ _)
  have he : (12801/1000:ℝ)*(1-x)*
      ((∑ i∈range 27,(jensenRowR i:ℝ)*x^i)+witnessTail*x^27/(1-x)) =
      jensenEnvelope x := by
    rw [jensenEnvelope_rows]
    field_simp [sub_ne_zero.mpr hx.2.ne']
  calc
    _ = (12801/1000:ℝ)*(1-x)*
      ((∑ i∈range 27,x^i*witnessCoeff ρ i)+(∑' j,x^(j+27)*witnessCoeff ρ (j+27))) := by
        rw [hs.sum_add_tsum_nat_add 27]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add hHead hTail)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hx.2.le))
    _ = jensenEnvelope x := he
    _ ≤ _ := jensenEnvelope_checked x hx.1 hx.2.le

#print axioms jensenEnvelope_rows
#print axioms witness_series_bound
end Response.SATModel.EnergyBridge