module

public import SATEnergyDilutedCumulative
public import Response.SATModel.Moments
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

/-!
# The diluted cumulative witness is a finite linear moment bound

This is the exact polynomial before any moment interval is chosen.
The Taylor truncation remains nonnegative under the original scalar
law. All coefficients of a given moment can therefore be combined
before paying its interval.
-/
noncomputable section
open scoped BigOperators
open Finset MeasureTheory intervalIntegral Response.ER Response.SAT Response.SATModel
namespace Response.SATModel.EnergyBridge

theorem integral_port_binomial (j r : ℕ) (V : ℝ) :
    (∫ x in 0..V,x^j*(1-x)^r) =
      ∑ k ∈ range (r+1), (-1:ℝ)^k * (r.choose k:ℝ) * (V^(j+k+1)/(j+k+1:ℕ)) := by
  have h (x : ℝ) : x^j*(1-x)^r =
      ∑ k ∈ range (r+1),(-1:ℝ)^k*(r.choose k:ℝ)*x^(j+k) := by
    rw [show 1-x=(-x)+1 by ring,add_pow,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    rw [one_pow,mul_one,neg_pow,pow_add]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,integral_pow]
    simp [zero_pow (show j+k+1≠0 by omega)]
  · intro k _
    exact ((continuous_const.mul (continuous_id.pow (j+k))).intervalIntegrable 0 V)

def dilutedMomentPolynomial (j m : ℕ) (q : ℝ) (V : ℝ) : ℝ :=
  ∑ k ∈ range (m+1), cumulativeCoeff j*q^3*((j+3+k).choose k:ℝ)*(1-q)^k *
    (∑ r ∈ range (k+3),(-1:ℝ)^r*((k+2).choose r:ℝ)*(V^(j+r+1)/(j+r+1:ℕ)))

theorem dilutedMomentPolynomial_le (j m : ℕ) {q V : ℝ} (hq : 0<q) (hq₁ : q≤1)
    (hV : V∈Set.Icc 0 1) :
    dilutedMomentPolynomial j m q V ≤ cumulativeCompl j (warp q V) := by
  have h (x : ℝ) : cumulativeCoeff j*q^3*x^j*(1-x)^2*
      negBinPrefix (j+3) m ((1-q)*(1-x)) = ∑ k ∈ range (m+1),
      (cumulativeCoeff j*q^3*((j+3+k).choose k:ℝ)*(1-q)^k)*(x^j*(1-x)^(k+2)) := by
    unfold negBinPrefix
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    simp only [mul_pow,pow_add]
    ring
  refine le_trans (le_of_eq ?_) (dilutedCumulative_lower j m hq hq₁ hV)
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum]
  · unfold dilutedMomentPolynomial
    apply sum_congr rfl
    intro k _
    rw [intervalIntegral.integral_const_mul,integral_port_binomial]
  · intro k _
    have hc : Continuous (fun x : ℝ =>
      (cumulativeCoeff j*q^3*((j+3+k).choose k:ℝ)*(1-q)^k)*(x^j*(1-x)^(k+2))) := by
      fun_prop
    exact hc.intervalIntegrable 0 V

private theorem continuous_diluted_term (j k r : ℕ) :
    Continuous (fun v : UnitInterval =>
      (-1:ℝ)^r*((k+2).choose r:ℝ)*(v.val^(j+r+1)/(j+r+1:ℕ))) := by
  fun_prop

private theorem continuous_diluted_sum (j k : ℕ) :
    Continuous (fun v : UnitInterval =>
      ∑ r ∈ range (k+3),(-1:ℝ)^r*((k+2).choose r:ℝ)*(v.val^(j+r+1)/(j+r+1:ℕ))) :=
  continuous_finsetSum (range (k+3)) (fun r _ => continuous_diluted_term j k r)

theorem dilutedMomentPolynomial_integral (ρ : Law) (j m : ℕ) (q : ℝ) :
    (∫ v : UnitInterval,dilutedMomentPolynomial j m q v.val ∂ρ.toMeasure) =
      ∑ k ∈ range (m+1), cumulativeCoeff j*q^3*((j+3+k).choose k:ℝ)*(1-q)^k *
        (∑ r ∈ range (k+3),(-1:ℝ)^r*((k+2).choose r:ℝ)*(moment ρ (j+r+1)/(j+r+1:ℕ))) := by
  unfold dilutedMomentPolynomial
  rw [MeasureTheory.integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_finsetSum]
    · apply congrArg (fun x : ℝ => (cumulativeCoeff j*q^3*((j+3+k).choose k:ℝ)*(1-q)^k)*x)
      apply sum_congr rfl
      intro r _
      rw [MeasureTheory.integral_const_mul,MeasureTheory.integral_div]
      rfl
    · intro r _
      exact Response.SAT.compact_int (continuous_diluted_term j k r)
  · intro k _
    exact Response.SAT.compact_int (continuous_const.mul (continuous_diluted_sum j k))

theorem dilutedCumulative_expectation (ρ : Law) (j m : ℕ) {q : ℝ} (hq : 0<q) (hq₁ : q≤1) :
    ∑ k ∈ range (m+1), cumulativeCoeff j*q^3*((j+3+k).choose k:ℝ)*(1-q)^k *
      (∑ r ∈ range (k+3),(-1:ℝ)^r*((k+2).choose r:ℝ)*(moment ρ (j+r+1)/(j+r+1:ℕ))) ≤
      ∫ v : UnitInterval,cumulativeCompl j (warp q v.val) ∂ρ.toMeasure := by
  rw [← dilutedMomentPolynomial_integral]
  have hP : Continuous (fun v : UnitInterval => dilutedMomentPolynomial j m q v.val) := by
    unfold dilutedMomentPolynomial
    exact continuous_finsetSum (range (m+1)) (fun k _ =>
      continuous_const.mul (continuous_diluted_sum j k))
  have hw : Continuous (fun v : UnitInterval => warp q v.val) := by
    have hD : Continuous (fun v : UnitInterval => warpDenom q v.val) := by
      unfold warpDenom
      fun_prop
    exact continuous_subtypeVal.div hD (fun x => (warpDenom_pos hq x.property.1 x.property.2).ne')
  have hc : Continuous (cumulativeCompl j) := by unfold cumulativeCompl; fun_prop
  exact integral_mono (Response.SAT.compact_int hP) (Response.SAT.compact_int (hc.comp hw))
    (fun v => dilutedMomentPolynomial_le j m hq hq₁ v.property)

#print axioms dilutedCumulative_expectation
end Response.SATModel.EnergyBridge
