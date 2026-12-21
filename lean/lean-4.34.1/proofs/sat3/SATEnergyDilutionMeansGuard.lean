module

public import SATEnergyActualDilutionMeans
@[expose] public section

/-!
# Strict rational exponential checks for the actual dilution means

Positive Taylor prefixes of lengths seven and five suffice to bound
the two means. There is no arithmetic task on the operator spectrum
here, and no appeal to a floating-point exponential.
-/
noncomputable section
open scoped BigOperators
open Finset Response.ER Response.SAT Response.SATModel
namespace Response.SATModel.EnergyBridge

theorem expNeg_le_of_taylor {r c : ℝ} (hr : 0≤r) {n : ℕ}
    (hc : 0≤c) (hp : 1≤c*(∑ i ∈ range n,r^i/(i.factorial : ℝ))) :
    Real.exp (-r) ≤ c := by
  rw [Real.exp_neg,inv_eq_one_div]
  exact (div_le_iff₀ (Real.exp_pos r)).mpr
    (hp.trans (mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hr n) hc))

theorem arm_mean_rational_guard :
    Real.exp (-((640017/100000:ℝ)*(4291990799/10000000000:ℝ)^2)) ≤ (308/1000:ℝ) := by
  apply expNeg_le_of_taylor (n:=7) <;> norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem complement_mean_rational_guard :
    Real.exp (-((640017/100000:ℝ)*(2672612650/10000000000:ℝ)^2)) ≤ (6332/10000:ℝ) := by
  apply expNeg_le_of_taylor (n:=5) <;> norm_num [Finset.sum_range_succ,Nat.factorial_succ]

theorem trueArm_mean_bound {d : ℝ} (hd : (640017/100000:ℝ)≤d) (ρ : Law)
    (h1 : (4291990799/10000000000:ℝ)≤moment ρ 1) :
    moment (armPrior d ρ) 1 ≤ (308/1000:ℝ) := by
  have hd₀ : (0:ℝ)≤d := (by norm_num : (0:ℝ)≤640017/100000).trans hd
  rw [actualArmMoment_one hd₀]
  rw [neg_mul]
  refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans arm_mean_rational_guard
  exact mul_le_mul hd (pow_le_pow_left₀ (by norm_num) h1 2) (by positivity) hd₀

theorem trueComplement_mean_bound {d : ℝ} (hd : (640017/100000:ℝ)≤d) (ρ : Law)
    (h2 : (2672612650/10000000000:ℝ)≤moment ρ 2) (hp' : moment (pushScalar avoid_cont ρ ρ) 1<1) :
    moment (compoundFactorLaw (d*(1-moment (pushScalar avoid_cont ρ ρ) 1))
      (scalarComplementBias (pushScalar avoid_cont ρ ρ) hp')) 1 ≤ (6332/10000:ℝ) := by
  have hd₀ : (0:ℝ)≤d := (by norm_num : (0:ℝ)≤640017/100000).trans hd
  rw [actualComplementMoment_one hd₀ ρ hp']
  rw [neg_mul]
  refine (Real.exp_le_exp.mpr (neg_le_neg ?_)).trans complement_mean_rational_guard
  exact mul_le_mul hd (pow_le_pow_left₀ (by norm_num) h2 2) (by positivity) hd₀

#print axioms arm_mean_rational_guard
#print axioms complement_mean_rational_guard
#print axioms trueArm_mean_bound
#print axioms trueComplement_mean_bound
end Response.SATModel.EnergyBridge
