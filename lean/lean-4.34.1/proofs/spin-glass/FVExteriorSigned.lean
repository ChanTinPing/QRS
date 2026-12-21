module

public import FVExteriorWindow
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
@[expose] public section

/-!
# A remote field that fixes the sign

At distance about L^(u/σ), with u=(1+σ)/2, all L² couplings have size
of order L^(-u). The rectangle's strength tends to infinity, whereas the
sum of cubed coefficients tends to zero.
-/

namespace FVExterior
open MeasureTheory Filter SpinChain ChainBoundary FiniteField Real
open InfiniteExterior (Ω)
open scoped Topology
noncomputable section

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {L : ℕ} {σ β τ C : ℝ}

private theorem distance_bounds {u : ℝ} (hL : 0 < L) (hσ : 0 < σ) (hu : σ ≤ u)
    (hb : 0 < β) (e : Edge L) :
    β * (4:ℝ)^(-σ) * (L:ℝ)^(-u) ≤ β * weight σ ⌈(L:ℝ)^(u/σ)⌉₊ e ∧
    β * weight σ ⌈(L:ℝ)^(u/σ)⌉₊ e ≤ β * (L:ℝ)^(-u) := by
  let r := (L:ℝ)^(u/σ)
  let R := ⌈r⌉₊
  let d := L - e.1.val + (R + e.2.val)
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have h₁ : (L:ℝ) ≤ r := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hp ((one_le_div hσ).mpr hu)
  have h₂ : r ≤ (d:ℝ) :=
    (Nat.le_ceil r).trans (by exact_mod_cast (show R ≤ d by unfold d; omega))
  have h₃ : (d:ℝ) ≤ 4*r := by
    have h₄ : (d:ℝ) ≤ (L:ℝ) + (R:ℝ) + (L:ℝ) := by
      exact_mod_cast (show d ≤ L + R + L by unfold d; omega)
    have h₅ : (R:ℝ) < r + 1 := Nat.ceil_lt_add_one (by unfold r; positivity)
    linarith
  have he : (L:ℝ)^(-u) = r^(-σ) := by
    unfold r
    rw [← rpow_mul (Nat.cast_nonneg L),
      show (u/σ) * -σ = -u by field_simp]
  rw [he, mul_assoc, ← mul_rpow (by norm_num : (0:ℝ) ≤ 4) (by linarith : 0 ≤ r)]
  exact ⟨mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith) h₃ (by linarith)) hb.le,
    mul_le_mul_of_nonneg_left (rpow_le_rpow_of_nonpos (by linarith) h₂ (by linarith)) hb.le⟩

private theorem window_scale {u : ℝ} (hu : u < 1) (hl : 2 < 3*u)
    (hb : 0 < β) (ht : 0 < τ) (σ C : ℝ) :
    ∀ᶠ L : ℕ in atTop,
      Scales.D (τ * (β * (4:ℝ)^(-σ) * (L:ℝ)^(-u)) * (L:ℝ)) +
        C * ((L:ℝ) * L) * (β * (L:ℝ)^(-u))^3 ≤ 1/16 := by
  have h₁ : Tendsto (fun L : ℕ => τ * (β * (4:ℝ)^(-σ)) * (L:ℝ)^(1-u)) atTop atTop :=
    ((tendsto_rpow_atTop (sub_pos.mpr hu)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
      (by positivity)
  have h₂ : Tendsto (fun L : ℕ => C * β^3 * (L:ℝ)^(-(3*u-2))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr hl)).comp tendsto_natCast_atTop_atTop).const_mul
        (C * β^3)
  filter_upwards [eventually_gt_atTop 0, h₁.eventually (eventually_ge_atTop (exp 640000)),
    h₂.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/32))] with L hL hlarge hsmall
  have hp : (0:ℝ) < L := by positivity
  have he : τ * (β * (4:ℝ)^(-σ) * (L:ℝ)^(-u)) * (L:ℝ) =
      τ * (β * (4:ℝ)^(-σ)) * (L:ℝ)^(1-u) := by
    rw [sub_eq_add_neg, rpow_add hp, rpow_one]
    ring
  have hf : C * ((L:ℝ) * L) * (β * (L:ℝ)^(-u))^3 =
      C * β^3 * (L:ℝ)^(-(3*u-2)) := by
    rw [show -(3*u-2) = 1 + 1 + -u + -u + -u by ring]
    simp only [rpow_add hp, rpow_one]
    ring
  rw [he, hf]
  let v := τ * (β * (4:ℝ)^(-σ)) * (L:ℝ)^(1-u)
  have hv : 640000 ≤ log v := by
    simpa only [log_exp] using log_le_log (exp_pos _) hlarge
  have hd : Scales.D v ≤ 1/32 := by
    refine (Scales.D_tail (by linarith : 32 ≤ log v)).trans ?_
    have hs := Real.le_sqrt_of_sq_le (show (800:ℝ)^2 ≤ log v by linarith)
    exact (div_le_iff₀ (by linarith : 0 < √(log v))).mpr (by linarith)
  exact (add_le_add hd hsmall.le).trans (by norm_num)

theorem negative_small (z : ℤ) (hσ : 1/2 < σ) (hu : σ < 1)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hb : 0 < β) (ht : 0 < τ) (hcross : FVCompare.Crossing ν τ C) :
    ∀ᶠ L : ℕ in atTop, (∫ ω, test β σ 1 qneg (project L z σ ω) ∂μ ν) ≤ 1/16 := by
  let u := (1+σ)/2
  have hl : 2 < 3*u := by unfold u; linarith
  have hu' : u < 1 := by unfold u; linarith
  filter_upwards [eventually_gt_atTop 0, window_scale hu' hl hb ht σ C] with L hL h
  refine le_trans ?_ h
  exact window_estimate z hσ hm hv hcross hL ⌈(L:ℝ)^(u/σ)⌉₊ (by positivity)
    (distance_bounds hL (by linarith : 0 < σ) (by unfold u; linarith) hb)

private theorem signed_bound (hL : 0 < L) (β σ : ℝ) (d : Draw L) :
    test β σ 1 (fun w => overlap w ^ 2) d - 2 * test β σ 1 qneg d ≤
      test β σ 1 overlap d := by
  have hid (w : Spin L × Spin L) : overlap w ^ 2 - 2 * qneg w ≤ overlap w := by
    have ho : |overlap w| ≤ 1 :=
      ChainOrder.mean_bound (fun z i (_ : i < L) => abs_site z i) (by omega : 0+L ≤ L) hL w
    rcases le_total 0 (overlap w) with h|h
    · rw [qneg, max_eq_right (neg_nonpos.mpr h)]
      nlinarith [(abs_le.mp ho).2]
    · rw [qneg, max_eq_left (neg_nonneg.mpr h)]
      nlinarith [(abs_le.mp ho).1]
  unfold test pair Covariance.mean
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [mul_left_comm (2 : ℝ), ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hid z)
    (Covariance.base_nonneg (law_nonneg β σ 1 d) (law_nonneg β σ 1 d) z)

theorem signed_large (z : ℤ) (hσ : 1/2 < σ) (hu : σ < 1)
    (hm : (∫ x, x ∂ν) = 0) (hv : 0 < ∫ x, x^2 ∂ν)
    (hb : 0 < β) (ht : 0 < τ) (hcross : FVCompare.Crossing ν τ C)
    (hl : Large ν σ β) :
    ∀ᶠ L : ℕ in atTop, 3/4 ≤ ∫ ω, test β σ 1 overlap (project L z σ ω) ∂μ ν := by
  filter_upwards [eventually_gt_atTop 0, inside_estimate z hl,
    negative_small z hσ hu hm hv hb ht hcross] with L hL h₁ h₂
  have hi (f : Spin L × Spin L → ℝ) :=
    integrable_test (m := μ ν) (measurable_project L z σ) β σ f
  refine le_trans ?_ (integral_mono ((hi (fun w => overlap w ^ 2)).sub ((hi qneg).const_mul 2))
    (hi overlap) (fun _ => signed_bound hL _ _ _))
  simp only [Pi.sub_apply]
  rw [integral_sub (hi _) ((hi _).const_mul 2), integral_const_mul]
  linarith

end
end FVExterior
