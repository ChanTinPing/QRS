module

public import TrueFourCycleEffectiveEligibility
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
@[expose] public section

/-! Scalar budgets for shared outside spokes in a finite effective
tetrahedron. A shared lifetime at thresholds s,t pays Q(max s t),
not Q(s)Q(t). Both the paired and triangular products are bounded
by separable integrable benchmarks without any spurious independence. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity
open MeasureTheory Set
noncomputable section

theorem shared_spoke_pair_product_le {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    x*y*min x y ≤ x^(3/2:ℝ)*y^(3/2:ℝ) := by
  have hm : 0 ≤ min x y := le_min hx hy
  have hsq : (min x y)^2 ≤ x*y := by
    rw [sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) hm hx
  have hS : min x y ≤ Real.sqrt (x*y) := by
    have h0 : 0 ≤ Real.sqrt (x*y) := Real.sqrt_nonneg _
    have hX := Real.sq_sqrt (mul_nonneg hx hy)
    nlinarith only [h0,hm,hsq,hX]
  calc
    _ ≤ x*y*Real.sqrt (x*y) := mul_le_mul_of_nonneg_left hS (mul_nonneg hx hy)
    _ = _ := by
      rw [Real.sqrt_mul hx,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
      have hx' : x*x^(1/2:ℝ) = x^(3/2:ℝ) := by
        calc
          _ = x^(1:ℝ)*x^(1/2:ℝ) := by rw [Real.rpow_one]
          _ = x^(1+1/2:ℝ) := (Real.rpow_add_of_nonneg hx (by norm_num) (by norm_num)).symm
          _ = _ := by norm_num
      have hy' : y*y^(1/2:ℝ) = y^(3/2:ℝ) := by
        calc
          _ = y^(1:ℝ)*y^(1/2:ℝ) := by rw [Real.rpow_one]
          _ = y^(1+1/2:ℝ) := (Real.rpow_add_of_nonneg hy (by norm_num) (by norm_num)).symm
          _ = _ := by norm_num
      rw [← hx',← hy']
      ring

theorem shared_spoke_triangle_product_le {x y z : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    min x y * min y z * min z x ≤ x*y*z :=
  mul_le_mul (mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min hy hz) hx)
    (min_le_left _ _) (le_min hz hx) (mul_nonneg hx hy)

theorem benchmark_power_envelope {d t a : ℝ} (hd : 0 < d) (ht : 0 < t) (ha : 0 ≤ a) :
    (benchmark d t)^a ≤ (2*d)^(-a/2) * t^(-a/2) := by
  unfold benchmark
  rw [Real.sqrt_eq_rpow,← Real.rpow_neg (show 0 ≤ 1+2*d*t by positivity),
    ← Real.rpow_mul (show 0 ≤ 1+2*d*t by positivity)]
  rw [show (-(1/2:ℝ))*a = -a/2 by ring,← Real.mul_rpow (show 0 ≤ 2*d by positivity) ht.le]
  exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

set_option maxHeartbeats 1400000 in
theorem benchmark_power_integral_budget {d t a : ℝ} (hd : 0 < d) (ht : 0 ≤ t)
    (ha : 0 ≤ a) (ha2 : a < 2) :
    ∫ s in (0:ℝ)..t, (benchmark d s)^a ≤ (2*d)^(-a/2)*t^(1-a/2)/(1-a/2) := by
  have hB : ContinuousOn (benchmark d) (Icc (0:ℝ) t) := by
    unfold benchmark
    apply ContinuousOn.inv₀
    · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun s : ℝ => 1+2*d*s))).continuousOn
    · intro s hs
      exact (Real.sqrt_pos.mpr (by have := hs.1; positivity)).ne'
  have hA := hB.rpow_const (fun _ _ => Or.inr ha)
  have hI : IntegrableOn (fun s : ℝ => (benchmark d s)^a) (Ioc (0:ℝ) t) volume :=
    hA.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hr : -1 < -a/2 := by linarith
  have hRI : IntervalIntegrable (fun s : ℝ => s^(-a/2)) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' hr
  have hJ : IntegrableOn (fun s : ℝ => (2*d)^(-a/2)*s^(-a/2)) (Ioc (0:ℝ) t) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp hRI).const_mul _
  have hMono := integral_mono_ae hI hJ ((ae_restrict_mem (μ:=volume) measurableSet_Ioc).mono
    (fun s hs => benchmark_power_envelope hd hs.1 ha))
  rw [intervalIntegral.integral_of_le ht]
  apply hMono.trans_eq
  rw [← intervalIntegral.integral_of_le ht,intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl hr)]
  rw [Real.zero_rpow (show -a/2+1 ≠ 0 by linarith),sub_zero,
    show -a/2+1=1-a/2 by ring]
  ring

end
end JSP960.TrueFourCycle

