module

public import SATEnergyPositiveBinomial
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section

/-!
# Change of variables for the Jensen-expanded cumulative coefficient

The complement of the negative-binomial cumulative law has a
one-line derivative. Its derivative after the actual dilution map
reveals a nonnegative expansion in the complementary mark. No
independent moment replacement occurs in this pointwise result.
-/
noncomputable section
open MeasureTheory Set intervalIntegral
namespace Response.SATModel.EnergyBridge

def cumulativeCompl (j : ℕ) (x : ℝ) :=
  x^(j+1)*(1+((j:ℝ)+1)*(1-x)+((j:ℝ)+1)*((j:ℝ)+2)/2*(1-x)^2)

def cumulativeCoeff (j : ℕ) : ℝ := ((j:ℝ)+1)*((j:ℝ)+2)*((j:ℝ)+3)/2

theorem cumulativeCompl_derivative (j : ℕ) (x : ℝ) :
    HasDerivAt (cumulativeCompl j) (cumulativeCoeff j*x^j*(1-x)^2) x := by
  have h₀ : HasDerivAt (fun y : ℝ => 1-y) (-1) x := by
    convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1
    · rfl
    · norm_num
  have h₁ := (hasDerivAt_const x (1:ℝ)).add (h₀.const_mul ((j:ℝ)+1))
  have h₂ := (h₀.pow 2).const_mul (((j:ℝ)+1)*((j:ℝ)+2)/2)
  have h := (hasDerivAt_pow (j+1) x).mul (h₁.add h₂)
  convert h using 1
  · rfl
  · unfold cumulativeCoeff
    change ((j:ℝ)+1)*((j:ℝ)+2)*((j:ℝ)+3)/2*x^j*(1-x)^2 =
      ((j+1:ℕ):ℝ)*x^(j+1-1)*(1+((j:ℝ)+1)*(1-x)+((j:ℝ)+1)*((j:ℝ)+2)/2*(1-x)^2) +
      x^(j+1)*(0+((j:ℝ)+1)*(-1)+((j:ℝ)+1)*((j:ℝ)+2)/2*(2*(1-x)^1*(-1)))
    rw [show j+1-1=j by omega,pow_succ x j,Nat.cast_succ,pow_one]
    ring

def warpDenom (q x : ℝ) := 1-(1-q)*(1-x)
def warp (q x : ℝ) := x/warpDenom q x

theorem warpDenom_pos {q x : ℝ} (hq : 0<q) (hx0 : 0≤x) (hx1 : x≤1) :
    0 < warpDenom q x := by
  unfold warpDenom
  have he : 1-(1-q)*(1-x)=q*(1-x)+x := by ring
  rw [he]
  by_cases h : x=0
  · simpa [h] using hq
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hq.le (sub_nonneg.mpr hx1)) (lt_of_le_of_ne hx0 (Ne.symm h))

theorem warp_derivative {q x : ℝ} (h : warpDenom q x≠0) :
    HasDerivAt (warp q) (q/warpDenom q x^2) x := by
  have hden : HasDerivAt (warpDenom q) (1-q) x := by
    have hC := ((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).const_mul (1-q)
    convert (hasDerivAt_const x (1:ℝ)).sub hC using 1
    · rfl
    · ring
  convert (hasDerivAt_id x).div hden h using 1
  · rfl
  · change q/warpDenom q x^2 = (1*warpDenom q x-x*(1-q))/warpDenom q x^2
    congr 1
    unfold warpDenom
    ring

theorem dilutedCumulative_derivative (j : ℕ) {q x : ℝ} (h : warpDenom q x≠0) :
    HasDerivAt (fun v : ℝ => cumulativeCompl j (warp q v))
      (cumulativeCoeff j*q^3*x^j*(1-x)^2/(warpDenom q x)^(j+4)) x := by
  have hD := (cumulativeCompl_derivative j (warp q x)).comp x (warp_derivative h)
  have he : 1-warp q x = q*(1-x)/warpDenom q x := by
    unfold warp
    field_simp [h]
    unfold warpDenom
    ring
  convert hD using 1
  · rfl
  · rw [he,warp,div_pow,div_pow,pow_add]
    field_simp [h]

theorem dilutedCumulative_integral (j : ℕ) {q V : ℝ} (hq : 0<q) (hV : V∈Icc 0 1) :
    cumulativeCompl j (warp q V) =
      ∫ x in 0..V,cumulativeCoeff j*q^3*x^j*(1-x)^2/(warpDenom q x)^(j+4) := by
  have hp (x : ℝ) (hx : x∈uIcc (0:ℝ) V) : 0 < warpDenom q x := by
    rw [uIcc_of_le hV.1] at hx
    exact warpDenom_pos hq hx.1 (hx.2.trans hV.2)
  have hN : Continuous (fun x : ℝ => cumulativeCoeff j*q^3*x^j*(1-x)^2) := by
    fun_prop
  have hD : Continuous (fun x : ℝ => (warpDenom q x)^(j+4)) := by
    unfold warpDenom
    fun_prop
  have hC : ContinuousOn (fun x : ℝ => cumulativeCoeff j*q^3*x^j*(1-x)^2/(warpDenom q x)^(j+4))
      (uIcc (0:ℝ) V) :=
    hN.continuousOn.div hD.continuousOn (fun x hx => pow_ne_zero _ (hp x hx).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx => dilutedCumulative_derivative j (hp x hx).ne')
    hC.intervalIntegrable]
  simp [cumulativeCompl,warp]

theorem dilutedCumulative_lower (j m : ℕ) {q V : ℝ} (hq : 0<q) (hq1 : q≤1) (hV : V∈Icc 0 1) :
    (∫ x in 0..V,cumulativeCoeff j*q^3*x^j*(1-x)^2*
      negBinPrefix (j+3) m ((1-q)*(1-x))) ≤ cumulativeCompl j (warp q V) := by
  rw [dilutedCumulative_integral j hq hV]
  let L := fun x : ℝ => cumulativeCoeff j*q^3*x^j*(1-x)^2*negBinPrefix (j+3) m ((1-q)*(1-x))
  let U := fun x : ℝ => cumulativeCoeff j*q^3*x^j*(1-x)^2/(warpDenom q x)^(j+4)
  have hL : Continuous L := by
    unfold L negBinPrefix
    fun_prop
  have hU : ContinuousOn U (uIcc (0:ℝ) V) := by
    have hD : ∀ x ∈ uIcc (0:ℝ) V,(warpDenom q x)^(j+4) ≠0 := by
      intro x hx
      rw [uIcc_of_le hV.1] at hx
      exact pow_ne_zero _ (warpDenom_pos hq hx.1 (hx.2.trans hV.2)).ne'
    apply ContinuousOn.div _ _ hD
    · fun_prop
    · unfold warpDenom
      fun_prop
  apply intervalIntegral.integral_mono_on hV.1 (hL.intervalIntegrable 0 V) hU.intervalIntegrable
  intro x hx
  have hx1 := hx.2.trans hV.2
  have hy0 : 0≤(1-q)*(1-x) := mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr hx1)
  have hy1 : (1-q)*(1-x)<1 := by
    have h := warpDenom_pos hq hx.1 hx1
    unfold warpDenom at h
    linarith
  have h0 : 0≤cumulativeCoeff j*q^3*x^j*(1-x)^2 := by
    unfold cumulativeCoeff
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hq.le _)) (pow_nonneg hx.1 _)) (sq_nonneg _)
  have h := mul_le_mul_of_nonneg_left (negBinPrefix_guard (j+3) m hy0 hy1) h0
  change L x ≤ U x
  unfold L U warpDenom
  convert h using 1
  ring

#print axioms dilutedCumulative_integral
#print axioms dilutedCumulative_lower
end Response.SATModel.EnergyBridge
