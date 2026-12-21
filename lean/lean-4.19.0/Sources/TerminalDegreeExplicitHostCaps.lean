module

public import TerminalDegreeTailPower
@[expose] public section

/-! Concrete two-sided host caps from the same ratio gate. The upper
target 0.715 sqrt n leaves strict slack; the lower target is stronger
than required for the residual-host random-walk conversion. -/
namespace JSP960.TerminalDegreeAdaptive
noncomputable section

def degreePrivateBenchmark (D : ℝ) : ℝ := (Real.sqrt (1+2*D))⁻¹

theorem degree_benchmark_square
    {n p D : ℝ} (hn : 0<n) (hp : 0<p) (hD : D=n*p^2) :
    (n*p*degreePrivateBenchmark D)^2=n*D/(1+2*D) := by
  have hpos : 0<1+2*D := by rw [hD]; positivity
  unfold degreePrivateBenchmark
  rw [mul_pow,inv_pow,Real.sq_sqrt hpos.le]
  rw [hD]
  ring

theorem degree_benchmark_explicit_band
    {n p D : ℝ} (hn : 0<n) (hp : 0<p) (hD : D=n*p^2) (hD0 : 100≤D) :
    (0.705:ℝ)*Real.sqrt n ≤ n*p*degreePrivateBenchmark D ∧
      n*p*degreePrivateBenchmark D ≤ (0.71:ℝ)*Real.sqrt n := by
  let z := n*p*degreePrivateBenchmark D
  have hz : 0≤z := by
    have h1 : 0≤1+2*D := by linarith
    exact mul_nonneg (mul_nonneg hn.le hp.le) (inv_nonneg.mpr (Real.sqrt_nonneg _))
  have hq := degree_benchmark_square hn hp hD
  change z^2=_ at hq
  have hDen : 0<1+2*D := by linarith
  have hlo : (100/201:ℝ)*n≤z^2 := by
    rw [hq,le_div_iff₀ hDen]
    nlinarith [mul_nonneg hn.le (sub_nonneg.mpr hD0)]
  have hhi : z^2≤n/2 := by
    rw [hq,div_le_iff₀ hDen]
    nlinarith
  have hS := Real.sq_sqrt hn.le
  have hZ : 0≤Real.sqrt n := Real.sqrt_nonneg _
  constructor
  · apply (sq_le_sq₀ (mul_nonneg (by norm_num : 0≤(0.705:ℝ)) hZ) hz).mp
    rw [mul_pow,hS]
    nlinarith [hlo]
  · change z≤(0.71:ℝ)*Real.sqrt n
    apply (sq_le_sq₀ hz (mul_nonneg (by norm_num : 0≤(0.71:ℝ)) hZ)).mp
    rw [show ((0.71:ℝ)*Real.sqrt n)^2=(0.71:ℝ)^2*n by rw [mul_pow,hS]]
    nlinarith [hhi]

theorem degree_host_caps_from_true_ratio
    {n p D d0 d1 : ℝ} (hn : 0<n) (hp : 0<p) (hD : D=n*p^2) (hD0 : 100≤D)
    (hPreL : (0.999:ℝ)*n*p≤d0) (hPreU : d0≤(1.001:ℝ)*n*p)
    (hTermL : (0.997:ℝ)*degreePrivateBenchmark D*d0≤d1)
    (hTermU : d1≤(1.003:ℝ)*degreePrivateBenchmark D*d0) :
    (0.70:ℝ)*Real.sqrt n≤d1 ∧ d1≤(0.715:ℝ)*Real.sqrt n := by
  have hq : 0≤degreePrivateBenchmark D := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hS := Real.sqrt_nonneg n
  obtain ⟨hbL,hbU⟩:=degree_benchmark_explicit_band hn hp hD hD0
  constructor
  · have h := mul_le_mul_of_nonneg_left hPreL (mul_nonneg (by norm_num : 0≤(0.997:ℝ)) hq)
    nlinarith [h,hTermL,mul_le_mul_of_nonneg_left hbL (by norm_num : 0≤(0.997:ℝ)*(0.999:ℝ))]
  · have h := mul_le_mul_of_nonneg_left hPreU (mul_nonneg (by norm_num : 0≤(1.003:ℝ)) hq)
    nlinarith [h,hTermU,mul_le_mul_of_nonneg_left hbU (by norm_num : 0≤(1.003:ℝ)*(1.001:ℝ))]

#print axioms degree_host_caps_from_true_ratio
end
end JSP960.TerminalDegreeAdaptive
