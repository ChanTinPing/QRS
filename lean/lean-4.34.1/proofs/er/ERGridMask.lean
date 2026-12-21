module

public import ERGridCover
@[expose] public section

/-! Weighted barycentres of the scalar and posterior coordinates.
Zero-mass rows use the all-wildcard prior. -/
noncomputable section
namespace Response.ERLower.Chart
open MeasureTheory Finset Filter Response.ER QRSColour Response.ER.Probe
open scoped Classical Topology

variable {k n : ℕ} {d : ℝ} (hk : 2 ≤ k)

structure Mask (k : ℕ) where
  w : C(T k,ℝ)
  nn : ∀ t, 0 ≤ w t

namespace Mask

variable (M : Mask k) (μ : ProbabilityMeasure (T k))

def mass := ∫ t, M.w t ∂μ.toMeasure
def read (f : T k → ℝ) := ∫ t, M.w t * f t ∂μ.toMeasure

theorem nn_mass : 0 ≤ M.mass μ := integral_nonneg M.nn

theorem int {f : T k → ℝ} (hf : Continuous f) : Integrable f μ.toMeasure :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem bdd {f : T k → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t) (hb : ∀ t, f t ≤ 1) :
    0 ≤ M.read μ f ∧ M.read μ f ≤ M.mass μ :=
  ⟨integral_nonneg (fun t => mul_nonneg (M.nn t) (hn t)),
    integral_mono (int μ (M.w.continuous.mul hf)) (int μ M.w.continuous)
      (fun t => mul_le_of_le_one_right (M.nn t) (hb t))⟩

theorem error {f : T k → ℝ} (hf : Continuous f) {a b : ℝ}
    (hb : ∀ t, M.w t ≠ 0 → |f t - a| ≤ b) :
    |M.read μ f - M.mass μ * a| ≤ M.mass μ * b := by
  unfold read mass
  rw [← integral_mul_const, ← integral_sub (int μ (f:=fun t => M.w t * f t) (M.w.continuous.mul hf))
    ((int μ M.w.continuous).mul_const _), ← integral_mul_const]
  refine (abs_integral_le_integral_abs).trans (integral_mono
    (int μ ((M.w.continuous.mul hf).sub (M.w.continuous.mul continuous_const)).abs)
      (int μ (M.w.continuous.mul continuous_const)) ?_)
  intro t
  change |M.w t * f t - M.w t * a| ≤ M.w t * b
  by_cases h : M.w t = 0
  · simp [h]
  rw [← mul_sub,abs_mul,abs_of_nonneg (M.nn t)]
  exact mul_le_mul_of_nonneg_left (hb t h) (M.nn t)

theorem cancel {f : T k → ℝ} (hf : Continuous f) :
    M.mass μ * (M.read μ f / M.mass μ) = M.read μ f := by
  by_cases h : M.mass μ = 0
  · have hh := M.error μ hf (a:=0) (b:=‖(⟨f,hf⟩ : C(T k,ℝ))‖) (fun t _ => by
      rw [sub_zero,← Real.norm_eq_abs]; exact ContinuousMap.norm_coe_le_norm ⟨f,hf⟩ t)
    rw [h,zero_mul]
    rw [mul_zero,sub_zero,h,zero_mul,abs_nonpos_iff] at hh
    exact hh.symm
  exact mul_div_cancel₀ _ h

theorem close {f : T k → ℝ} (hf : Continuous f) {a b : ℝ}
    (hm : M.mass μ ≠ 0) (hb : ∀ t, M.w t ≠ 0 → |f t - a| ≤ b) :
    |M.read μ f / M.mass μ - a| ≤ b := by
  apply le_of_mul_le_mul_left _ ((M.nn_mass μ).lt_of_ne hm.symm)
  conv_lhs => lhs; rw [← abs_of_nonneg (M.nn_mass μ)]
  rw [← abs_mul,mul_sub,M.cancel μ hf]
  exact M.error μ hf hb

def base : UnitInterval :=
  if h : M.mass μ = 0 then ⟨1,zero_le_one,le_rfl⟩ else
    let b := M.bdd μ (continuous_subtypeVal.comp continuous_fst) (fun t => t.1.property.1)
      (fun t => t.1.property.2)
    ⟨_, div_nonneg b.1 (M.nn_mass μ),
      (div_le_one ((M.nn_mass μ).lt_of_ne (Ne.symm h))).mpr b.2⟩

theorem base_eq : M.mass μ * (M.base μ).val = M.read μ (fun t => t.1.val) := by
  have h := M.cancel μ (f:=fun t => t.1.val) (by fun_prop)
  unfold base
  split
  · rename_i hz
    simpa [hz] using h
  exact h

@[fun_prop] theorem hard_cont (a : Fin k) : Continuous (fun t : T k => t.2.val a) :=
  (continuous_apply a).comp (continuous_subtypeVal.comp continuous_snd)

def hard : Hard k := by
  refine ⟨fun a => M.read μ (fun t => t.2.val a) / M.mass μ,fun a =>
    div_nonneg (integral_nonneg fun t => mul_nonneg (M.nn t) (t.2.property.1 a)) (M.nn_mass μ),?_⟩
  by_cases h : M.mass μ = 0
  · simp [h]
  rw [← sum_div, div_le_one ((M.nn_mass μ).lt_of_ne (Ne.symm h))]
  unfold read mass
  rw [← integral_finsetSum _ (fun a _ => int μ (f:=fun t => M.w t * t.2.val a) (M.w.continuous.mul (hard_cont a)))]
  refine integral_mono (int μ (continuous_finsetSum _ fun a _ => M.w.continuous.mul (hard_cont a))) (int μ M.w.continuous) fun t => ?_
  simpa only [mul_sum] using mul_le_of_le_one_right (M.nn t) t.2.property.2

theorem hard_eq (a : Fin k) : M.mass μ * (M.hard μ).val a = M.read μ (fun t => t.2.val a) :=
  M.cancel μ (hard_cont a)

end Mask
#print axioms Mask.hard
end Response.ERLower.Chart
