module

public import SATEnergyPolynomialDilation
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
@[expose] public section

/-!
# The independent sibling moment is recovered only after the positive expansion

For a fixed interpolation coordinate below one, a linearly bounded
coefficient family has uniformly summable weighted integrals. A
coefficient may depend on the full actual field law; the only product
factorization here is between that field and its true independent
sibling. This is the analytic wrapper for the two cumulative series.
-/
noncomputable section
open scoped BigOperators
open MeasureTheory Set Response.ER Response.SAT
namespace Response.SATModel.EnergyBridge

theorem weightedMomentSeries (P : Law) {x C : ℝ} (hx : x∈Ico 0 1) (f : ℕ → UnitInterval → ℝ) (hf : ∀ j,Continuous (f j))
    (h₀ : ∀ j z,0≤f j z) (hB : ∀ j z,f j z≤C*((j:ℝ)+1)) :
    (∫ (z : UnitInterval×UnitInterval),
      ∑' j, x^j*(z.1.val^(j+2)*f j z.2) ∂independent P P) =
      ∑' j, x^j*(moment P (j+2)*(∫ z,f j z ∂P.toMeasure)) := by
  let μ := independent P P
  let T (j : ℕ) (z : UnitInterval×UnitInterval) := x^j*(z.1.val^(j+2)*f j z.2)
  have hInt (j : ℕ) : Integrable (T j) μ := by
    have hpow : Continuous (fun z : UnitInterval × UnitInterval => z.1.val^(j+2)) :=
      (continuous_subtypeVal.comp continuous_fst).pow (j+2)
    exact Response.SAT.compact_int (continuous_const.mul (hpow.mul ((hf j).comp continuous_snd)))
  have hBx : ‖x‖<1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact hx.2
  have hSum : Summable (fun j : ℕ => C*(((j:ℝ)+1)*x^j)) := by
    simpa only [Nat.choose_one_right,Nat.cast_succ] using
      ((hasSum_choose_mul_geometric_of_norm_lt_one 1 hBx).mul_left C).summable
  have hS : Summable (fun j => ∫ z, ‖T j z‖ ∂μ) := by
    apply hSum.of_nonneg_of_le
    · exact fun i => integral_nonneg (fun z => norm_nonneg _)
    · intro j
      have h (z : UnitInterval×UnitInterval) : ‖T j z‖≤C*(((j:ℝ)+1)*x^j) := by
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hx.1 _) (mul_nonneg (pow_nonneg z.1.property.1 _) (h₀ j z.2)))]
        change x^j*(z.1.val^(j+2)*f j z.2)≤_
        have hpow : z.1.val^(j+2)≤1 := pow_le_one₀ z.1.property.1 z.1.property.2
        have hpart : z.1.val^(j+2)*f j z.2≤C*((j:ℝ)+1) :=
          (mul_le_of_le_one_left (h₀ j z.2) hpow).trans (hB j z.2)
        exact (mul_le_mul_of_nonneg_left hpart (pow_nonneg hx.1 _)).trans_eq (by ring)
      calc
        _ ≤ ∫ _,C*(((j:ℝ)+1)*x^j) ∂μ := integral_mono (hInt j).norm (integrable_const _) h
        _ = _ := by simp
  change (∫ z,∑' j,T j z ∂μ)=_
  rw [← integral_tsum_of_summable_integral_norm hInt hS]
  apply tsum_congr
  intro j
  unfold T μ independent
  rw [integral_const_mul,integral_prod_mul (fun z : UnitInterval => z.val^(j+2)) (f j)]
  rfl

#print axioms weightedMomentSeries
end Response.SATModel.EnergyBridge
