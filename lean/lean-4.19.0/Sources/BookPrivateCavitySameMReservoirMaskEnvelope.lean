module

public import BookPrivateCavitySameMReservoirMaskSize
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.Reservoir
open Filter
open scoped Topology

theorem rpow_stretch_exp_to_zero (c p s : ℝ) (hc : 0<c) (hp : 0<p) :
    Tendsto (fun x:ℝ => x^s*Real.exp (-c*x^p)) atTop (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (s/p) c hc).comp (tendsto_rpow_atTop hp)).congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (by linarith : 0≤x),show p*(s/p)=s by field_simp]

theorem stretch_exp_absorbs_rpow (c p s C : ℝ) (hc : 0<c) (hs : s<p) :
    ∀ᶠ x:ℝ in atTop, C*x^s≤c*x^p := by
  have ht := tendsto_rpow_atTop (show 0<p-s by linarith)
  filter_upwards [ht.eventually_ge_atTop (C/c),eventually_ge_atTop (1:ℝ)] with x hx hx'
  have hx0 : 0<x := by linarith
  have he := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hx) (Real.rpow_pos_of_pos hx0 s).le
  refine he.trans_eq ?_
  calc
    x^(p-s)*c*x^s = c*(x^(p-s)*x^s) := by ring
    _ = _ := by rw [← Real.rpow_add hx0,sub_add_cancel]

theorem stretch_exp_absorbs_pow (c p r s C : ℝ) (hc : 0<c) (hp : 0<p) (hs : s<p) :
    Tendsto (fun x:ℝ => x^r*Real.exp (C*x^s-c*x^p)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (rpow_stretch_exp_to_zero (c/2) p r (by positivity) hp) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    exact mul_nonneg (Real.rpow_nonneg (by linarith) _) (Real.exp_pos _).le
  · filter_upwards [stretch_exp_absorbs_rpow (c/2) p s C (by positivity) hs,
      eventually_ge_atTop (1:ℝ)] with x hx hx'
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by linarith) _)
    exact Real.exp_le_exp.mpr (by nlinarith)

noncomputable def physicalMaskEnvelope (n : ℝ) : ℝ :=
    2*(n*Real.exp (-n^(9/16:ℝ)/80)) +
    (Real.exp (Real.log 2*n-n^(17/16:ℝ)/640) + Real.exp (Real.log 2*n-n^(9/8:ℝ)/640)) +
    n^2*(Real.exp (4*n^(1/16:ℝ)-Real.log 2*n^(1/4:ℝ))+
      Real.exp (2*n^(1/8:ℝ)-Real.log 2*n^(1/4:ℝ))) +
    2*Real.exp (-n/32) + 2*Real.exp (-n^(3/2:ℝ)/32)

theorem physicalMaskEnvelope_superpoly (r : ℝ) :
    Tendsto (fun n:ℝ => n^r * physicalMaskEnvelope n) atTop (𝓝 0) := by
  have h₁ := rpow_stretch_exp_to_zero (1/80) (9/16) (r+1) (by norm_num) (by norm_num)
  have h₂ := stretch_exp_absorbs_pow (1/640) (17/16) r 1 (Real.log 2) (by norm_num) (by norm_num) (by norm_num)
  have h₃ := stretch_exp_absorbs_pow (1/640) (9/8) r 1 (Real.log 2) (by norm_num) (by norm_num) (by norm_num)
  have h₄ := stretch_exp_absorbs_pow (Real.log 2) (1/4) (r+2) (1/16) 4 (Real.log_pos (by norm_num)) (by norm_num) (by norm_num)
  have h₅ := stretch_exp_absorbs_pow (Real.log 2) (1/4) (r+2) (1/8) 2 (Real.log_pos (by norm_num)) (by norm_num) (by norm_num)
  have h₆ := rpow_stretch_exp_to_zero (1/32) 1 r (by norm_num) (by norm_num)
  have h₇ := rpow_stretch_exp_to_zero (1/32) (3/2) r (by norm_num) (by norm_num)
  have h := ((((h₁.const_mul 2).add (h₂.add h₃)).add (h₄.add h₅)).add (h₆.const_mul 2)).add (h₇.const_mul 2)
  simp only [mul_zero,add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  have x0 : 0<x := by linarith
  simp only [physicalMaskEnvelope,Pi.add_apply,Real.rpow_one]
  rw [Real.rpow_add x0, Real.rpow_add x0, Real.rpow_one, Real.rpow_two]
  have hh₁ : -((1/80:ℝ))*x^(9/16:ℝ)= -x^(9/16:ℝ)/80 := by ring
  have hh₂ : Real.log 2*x-x^(17/16:ℝ)/640=Real.log 2*x-(1/640:ℝ)*x^(17/16:ℝ) := by ring
  have hh₃ : Real.log 2*x-x^(9/8:ℝ)/640=Real.log 2*x-(1/640:ℝ)*x^(9/8:ℝ) := by ring
  have hh₆ : -((1/32:ℝ))*x= -x/32 := by ring
  have hh₇ : -((1/32:ℝ))*x^(3/2:ℝ)= -x^(3/2:ℝ)/32 := by ring
  rw [hh₁,←hh₂,←hh₃,hh₆,hh₇]
  ring

end JSP960.BookPrivateCavity.SameM.Reservoir

