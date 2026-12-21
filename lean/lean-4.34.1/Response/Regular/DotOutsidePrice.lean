module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.Deriv.Slope
@[expose] public section

/-! Small positive fractional powers recover the hard occupancy rate with the
correct one-half edge price for a conditioned sequence of queries. -/

open Filter Real
open scoped Topology
noncomputable section
namespace Response.Regular.DotOuter

theorem dummy_deriv {q : ℝ} (hq : 0 < q) :
    HasDerivAt (fun x : ℝ => log ((1+q^x)/2)) (log q/2) 0 := by
  have g : HasDerivAt (fun x : ℝ => log q*x) (log q) 0 := by
    simpa using (hasDerivAt_id (0:ℝ)).const_mul (log q)
  have u : HasDerivAt (fun x : ℝ => (1+exp (log q*x))/2) (log q/2) 0 := by
    simpa using (g.exp.const_add 1).div_const 2
  have l := u.log (by norm_num : (1+exp (log q*0))/2 ≠ 0)
  simpa [rpow_def_of_pos hq] using l

theorem dummy_price_tendsto {q : ℝ} (hq : 0 < q) :
    Tendsto (fun x : ℝ => log ((1+q^x)/2)/x) (𝓝[≠] 0) (𝓝 (log q/2)) := by
  have g := (dummy_deriv hq).tendsto_slope_zero
  simpa [div_eq_inv_mul, show (2:ℝ)⁻¹*(1+1)=1 by norm_num] using g

#print axioms dummy_price_tendsto
end Response.Regular.DotOuter
