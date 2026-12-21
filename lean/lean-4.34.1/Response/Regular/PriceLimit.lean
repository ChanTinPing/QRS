module

public import Response.Regular.SummedPrice
@[expose] public section

open Real Filter Topology
noncomputable section
namespace Response.Regular

def derivativeBase (C k : ℝ) := C*log k^6
def derivativeCap (C k : ℝ) := C/log k^4
def remainderScale (C k : ℝ) := C*exp (log k/4)

theorem exp_sqrt {k : ℝ} (hk : 0 < k) : √k = exp (log k/2) := by
  rw [sqrt_eq_rpow,rpow_def_of_pos hk]
  congr 1; ring

theorem price_vanishes (C : ℝ) :
    Tendsto (fun k : ℕ => localPrice (reciprocalRoot k) (derivativeBase C k)
      (derivativeCap C k) (remainderScale C k)) atTop (𝓝 0) := by
  have u := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/12)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have a : Tendsto (fun k : ℕ => derivativeBase C k * reciprocalRoot k) atTop (𝓝 0) := by
    have e := (u.pow 6).const_mul C
    norm_num at e
    refine e.congr' ?_
    filter_upwards [large_size (show Tendsto (fun k : ℕ => k) atTop atTop from tendsto_id)] with k h
    have t : 0 < (k:ℝ) := by simpa using lt_trans (by norm_num : (0:ℝ)<1) h
    simp only [derivativeBase,reciprocalRoot,div_pow,
      rpow_def_of_pos t,exp_sqrt t,← exp_natCast_mul]
    norm_num
    rw [show 6*(log k*(1/12)) = log k/2 by ring]
    ring
  have v := log_grows (show Tendsto (fun k : ℕ => k) atTop atTop from tendsto_id)
  have b : Tendsto (fun k : ℕ => derivativeCap C k) atTop (𝓝 0) := by
    have e := (v.inv_tendsto_atTop.pow 4).const_mul C
    norm_num at e
    simpa [derivativeCap,div_eq_mul_inv,inv_pow] using e
  have c : Tendsto (fun k : ℕ => remainderScale C k * reciprocalRoot k) atTop (𝓝 0) := by
    have y : Tendsto (fun k : ℕ => log k/4) atTop atTop :=
      v.atTop_div_const (by norm_num)
    have f := (tendsto_exp_atTop.comp y).inv_tendsto_atTop.const_mul C
    rw [mul_zero] at f
    refine f.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k h
    have u : 0 < (k:ℝ) := by exact_mod_cast h
    simp only [Function.comp_apply,remainderScale,reciprocalRoot,exp_sqrt u,Pi.inv_apply]
    rw [show log k/2 = log k/4+log k/4 by ring,exp_add]
    field_simp
  have w := (((a.pow 2).add (b.pow 2)).const_mul 10000000000000).const_mul 8
  have z := w.add (c.const_mul 4000000000000)
  norm_num at z
  simpa only [localPrice,slopeCost,mul_assoc] using z

end Response.Regular
