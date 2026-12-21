module

public import BookPrivateCavitySameMStaticObservedHostRegime
public import BookPrivateCavitySameMStaticForestCutNumerics
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Reservoir Filter
open scoped Topology BigOperators

theorem staticSharpMaskEnvelope_superpoly (r : ℝ) :
    Tendsto (fun n : ℝ=>n^r*staticSharpMaskEnvelope n) atTop (𝓝 0) := by
  have h₁ := physicalMaskEnvelope_superpoly r
  have h₂ := rpow_stretch_exp_to_zero (1/32) (3/2) r (by norm_num) (by norm_num)
  have h₃ := stretch_exp_absorbs_pow (Real.log 2) (19/16) r (9/8) 16
    (Real.log_pos (by norm_num)) (by norm_num) (by norm_num)
  have hh := (h₁.add (h₂.const_mul (2:ℝ))).add h₃
  simp only [mul_zero,add_zero] at hh
  apply hh.congr'
  exact Eventually.of_forall fun n=>by
    unfold staticSharpMaskEnvelope
    dsimp only
    rw [show -(1/32:ℝ)*n^(3/2:ℝ)= -n^(3/2:ℝ)/32 by ring]
    ring

theorem logForestCut_sharp_mask_small (s : ℕ) :
    ∀ᶠ n : ℝ in atTop, ((2*s*logForestCut n:ℕ):ℝ)*fixedMaskQ n+
      staticSharpMaskEnvelope n≤1/2 := by
  have hM := logForestCut_mask_growth (2*s) (by positivity)
  have hE := staticSharpMaskEnvelope_superpoly 0
  simp only [Real.rpow_zero,one_mul] at hE
  have h := (hM.add hE)
  simp only [add_zero] at h
  filter_upwards [h.eventually_le_const (by norm_num : (0:ℝ)<1/2),
    eventually_ge_atTop (1:ℝ)] with n hn hOne
  have hq : 0≤fixedMaskQ n := Real.rpow_nonneg (by linarith) _
  have hAdd : (↑(2*s*logForestCut n:ℕ):ℝ) ≤ 2*(s:ℝ)*(logForestCut n:ℝ)+2 := by
    push_cast
    linarith
  exact (add_le_add_right (mul_le_mul_of_nonneg_right hAdd hq) _).trans hn

noncomputable def staticSusceptibilityThreshold (n : ℝ) : ℝ := n^(65/128:ℝ)

theorem staticSusceptibilityThreshold_pos (n : ℝ) (hn : 0<n) :
    0<staticSusceptibilityThreshold n:=Real.rpow_pos_of_pos hn _

theorem static_susceptibility_markov_power (n : ℝ) (hn : 0<n) :
    (Real.sqrt n)^384/(staticSusceptibilityThreshold n)^384=n^(-3:ℝ) := by
  rw [Real.sqrt_eq_rpow,staticSusceptibilityThreshold,←Real.rpow_mul_natCast hn.le,
    ←Real.rpow_mul_natCast hn.le,←Real.rpow_sub hn]
  norm_num

end JSP960.BookPrivateCavity.SameM
