module

public import TrueFourCycleEffectiveSpokeBudget
public import Mathlib.MeasureTheory.Integral.Prod
@[expose] public section

/-! Full product-domain integrals of the paired and triangular shared
spoke kernels. The bounds have the h^(-3/2) order used in the finite
tetrahedral-core estimate. -/
namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity MeasureTheory Set
noncomputable section

theorem benchmark_rpow_integrableOn_window {d t a : ℝ} (hd : 0 ≤ d) (ha : 0 ≤ a) :
    IntegrableOn (fun s : ℝ => (benchmark d s)^a) (Ioc (0:ℝ) t) volume := by
  have hB : ContinuousOn (benchmark d) (Icc (0:ℝ) t) := by
    unfold benchmark
    apply ContinuousOn.inv₀
    · exact (Real.continuous_sqrt.comp (by fun_prop : Continuous (fun s : ℝ => 1+2*d*s))).continuousOn
    · intro s hs
      exact (Real.sqrt_pos.mpr (by have := hs.1; positivity)).ne'
  exact (hB.rpow_const (fun _ _ => Or.inr ha)).integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem integrated_shared_spoke_pair {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    let ν := volume.restrict (Ioc (0:ℝ) t)
    (∫ x : ℝ × ℝ, benchmark d x.1 * benchmark d x.2 *
      min (benchmark d x.1) (benchmark d x.2) ∂ν.prod ν) ≤
      (4*(2*d)^(-3/4:ℝ)*t^(1/4:ℝ))^2 := by
  intro ν
  let q (s : ℝ) := benchmark d s
  let q' (s : ℝ) := (q s)^(3/2:ℝ)
  let A := ∫ s, q' s ∂ν
  have hQ (s : ℝ) : 0 ≤ q s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hInt : Integrable q' ν := benchmark_rpow_integrableOn_window hd.le (by norm_num)
  have hMono : (∫ x : ℝ × ℝ, q x.1*q x.2*min (q x.1) (q x.2) ∂ν.prod ν)
      ≤ ∫ x : ℝ × ℝ, q' x.1*q' x.2 ∂ν.prod ν := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun x => mul_nonneg (mul_nonneg (hQ x.1) (hQ x.2)) (le_min (hQ x.1) (hQ x.2)))
    · exact hInt.mul_prod hInt
    · exact Filter.Eventually.of_forall (fun x => shared_spoke_pair_product_le (hQ x.1) (hQ x.2))
  have hA : A ≤ 4*(2*d)^(-3/4:ℝ)*t^(1/4:ℝ) := by
    change (∫ s in Ioc (0:ℝ) t, (benchmark d s)^(3/2:ℝ)) ≤ _
    rw [← intervalIntegral.integral_of_le ht]
    have hh := benchmark_power_integral_budget (a := (3/2:ℝ)) hd ht (by norm_num) (by norm_num)
    norm_num at hh
    linarith only [hh]
  have hA0 : 0 ≤ A := integral_nonneg (fun s => Real.rpow_nonneg (hQ s) _)
  change (∫ x : ℝ × ℝ, q x.1*q x.2*min (q x.1) (q x.2) ∂ν.prod ν) ≤ _
  refine hMono.trans ?_
  rw [integral_prod_mul]
  change A*A ≤ _
  simpa [sq] using pow_le_pow_left₀ hA0 hA 2

theorem integrated_shared_spoke_triangle {d t : ℝ} (hd : 0 < d) (ht : 0 ≤ t) :
    let ν := volume.restrict (Ioc (0:ℝ) t)
    (∫ x : ℝ × (ℝ × ℝ), min (benchmark d x.1) (benchmark d x.2.1) *
      min (benchmark d x.2.1) (benchmark d x.2.2) *
      min (benchmark d x.2.2) (benchmark d x.1) ∂ν.prod (ν.prod ν)) ≤
      (2*(2*d)^(-1/2:ℝ)*t^(1/2:ℝ))^3 := by
  intro ν
  let q (s : ℝ) := benchmark d s
  let A := ∫ s, q s ∂ν
  have hQ (s : ℝ) : 0 ≤ q s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hInt : Integrable q ν := by
    change IntegrableOn (fun s => benchmark d s) (Ioc 0 t) volume
    simpa only [Real.rpow_one] using benchmark_rpow_integrableOn_window (t := t) (a := 1) hd.le zero_le_one
  have hMono : (∫ x : ℝ × (ℝ × ℝ), min (q x.1) (q x.2.1) *
      min (q x.2.1) (q x.2.2) * min (q x.2.2) (q x.1) ∂ν.prod (ν.prod ν)) ≤
      ∫ x : ℝ × (ℝ × ℝ), q x.1*(q x.2.1*q x.2.2) ∂ν.prod (ν.prod ν) := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun x => mul_nonneg
        (mul_nonneg (le_min (hQ x.1) (hQ x.2.1)) (le_min (hQ x.2.1) (hQ x.2.2)))
        (le_min (hQ x.2.2) (hQ x.1)))
    · exact hInt.mul_prod (hInt.mul_prod hInt)
    · exact Filter.Eventually.of_forall (fun x => by
        change min (q x.1) (q x.2.1) * min (q x.2.1) (q x.2.2) *
          min (q x.2.2) (q x.1) ≤ q x.1 * (q x.2.1*q x.2.2)
        rw [← mul_assoc]
        exact shared_spoke_triangle_product_le (hQ x.1) (hQ x.2.1) (hQ x.2.2))
  have hA : A ≤ 2*(2*d)^(-1/2:ℝ)*t^(1/2:ℝ) := by
    change (∫ s in Ioc (0:ℝ) t, benchmark d s) ≤ _
    rw [← intervalIntegral.integral_of_le ht]
    have hh := benchmark_power_integral_budget (a := (1:ℝ)) hd ht zero_le_one (by norm_num)
    simp only [Real.rpow_one] at hh
    norm_num at hh
    linarith only [hh]
  have hA0 : 0 ≤ A := integral_nonneg hQ
  change (∫ x : ℝ × (ℝ × ℝ), min (q x.1) (q x.2.1) *
      min (q x.2.1) (q x.2.2) * min (q x.2.2) (q x.1) ∂ν.prod (ν.prod ν)) ≤ _
  refine hMono.trans ?_
  rw [integral_prod_mul (μ := ν) (ν := ν.prod ν) q (fun x : ℝ × ℝ => q x.1*q x.2),
    integral_prod_mul (μ := ν) (ν := ν) q q]
  change A*(A*A) ≤ _
  simpa [pow_succ,mul_assoc] using pow_le_pow_left₀ hA0 hA 3

end
end JSP960.TrueFourCycle

