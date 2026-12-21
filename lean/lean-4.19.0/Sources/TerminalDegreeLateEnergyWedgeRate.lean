module

public import TerminalDegreeLateEnergyWedgeRisk
public import CriticalQueryTrueResidualForestT4ErrorRate
@[expose] public section
namespace JSP960.TerminalDegreeAdaptive
open Filter Topology
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival IntegerCut OffPathEnvelope
open scoped Topology
noncomputable section

theorem late_degree_wedge_rate {a δ : ℝ} (ha : 0<a) (hδ : 57*sharedCutEta<δ) :
    Tendsto (fun n : ℕ=>(n:ℝ)^3*t4CutError a 8 2 3 n/(n:ℝ)^(3/2+δ)) atTop (𝓝 0) := by
  let C := t4CutErrorConstant 3
  have hC : 0≤C := by unfold C t4CutErrorConstant; positivity
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let h₁ : ℝ := -(8:ℝ)+2*sharedCutEta+1/2-δ
  let h₂ : ℝ := 57*sharedCutEta-δ
  have h₁n : h₁<0 := by dsimp [h₁]; norm_num [sharedCutEta] at hδ ⊢; linarith
  have h₂n : h₂<0 := by dsimp [h₂]; linarith
  have hPow (s : ℝ) (hs : s<0) : Tendsto (fun n : ℕ=>(n:ℝ)^s) atTop (𝓝 0) := by
    simpa only [neg_neg,Function.comp_def] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr hs)).comp hCast
  have ht := ((hPow h₁ h₁n).const_mul 36).add ((hPow h₂ h₂n).const_mul (72*C))
  simp only [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [t4_cut_errors_pointwise_rate a 8 2 3, eventually_ge_atTop (12:ℕ)] with n hn hN
    have hx : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hCorr := integer_cut_polynomial_corridor (by norm_num [sharedCutEta] : 0≤sharedCutEta)
      (by norm_num [sharedCutEta]) hN
    have hp : 0<t4CutP n := (Real.rpow_pos_of_pos hx _).trans_le hCorr.1
    have hd : 0<lowerCommonD n := (Real.rpow_pos_of_pos hx _).trans_le hCorr.2.2.1
    have hB : 0<t4CutBase n := mul_pos hp (benchmark_pos hd.le (by norm_num))
    have h := mul_nonneg hn.1 (sq_nonneg (t4CutBase n))
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')] at h
    exact div_nonneg (mul_nonneg (by positivity) h) (by positivity)
  · filter_upwards [t4_cut_errors_pointwise_rate a 8 2 3,
      (t4_cut_spread_limit ha 8 (by norm_num) 2).2.eventually (Iio_mem_nhds (by norm_num : (1:ℝ)<2)),
      eventually_ge_atTop (12:ℕ)] with n hr hS hn
    let x : ℝ := n
    have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<n by omega)
    have hCorr := integer_cut_polynomial_corridor (by norm_num [sharedCutEta] : 0≤sharedCutEta)
      (by norm_num [sharedCutEta]) hn
    have hp : 0<t4CutP n := (Real.rpow_pos_of_pos hx _).trans_le hCorr.1
    have hd : 0<lowerCommonD n := (Real.rpow_pos_of_pos hx _).trans_le hCorr.2.2.1
    have hB : 0<t4CutBase n := mul_pos hp (benchmark_pos hd.le (by norm_num))
    have hW := t4_benchmark_cut_correction (show 0<n by omega) hp (rfl : lowerCommonD n=x*(t4CutP n)^2)
    change t4CutBase n=_ at hW
    have hZ : 0≤1-(1+2*lowerCommonD n)⁻¹ := by
      rw [sub_nonneg]
      simpa using inv_anti₀ (show (0:ℝ)<1 by norm_num) (show 1≤1+2*lowerCommonD n by linarith)
    have hBsq : t4CutBase n^2≤(2*x)⁻¹ := by
      rw [hW,mul_pow,t4Nominal,inv_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hZ]
      exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))
    let u := x^(-(8:ℝ)+2*sharedCutEta)
    let v := x^(57*sharedCutEta-1/2)
    have hU : 0≤u := by positivity
    have hV : 0≤v := by positivity
    have hS' : t4CutS a 8 2 n≤2 := le_of_lt hS
    have hR : t4CutError a 8 2 3 n/(t4CutBase n)^2≤(36*u+72*C*v)*2 := by
      refine hr.2.1.trans ?_
      push_cast
      rw [show sharedCutEta*2=2*sharedCutEta by ring,show (2+55:ℝ)=57 by norm_num]
      change (2:ℝ)^2*((3^2*u+2*C*3^2*v)*t4CutS a 8 2 n)≤_
      convert mul_le_mul_of_nonneg_left hS' (show 0≤36*u+72*C*v by positivity) using 1; ring
    have hv : t4CutError a 8 2 3 n≤(36*u+72*C*v)*2*(2*x)⁻¹ :=
      (div_le_iff₀ (sq_pos_of_pos hB)).mp (hR.trans (le_refl _)) |>.trans
        (mul_le_mul_of_nonneg_left hBsq (by positivity))
    change x^3*t4CutError a 8 2 3 n/x^(3/2+δ)≤_
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by positivity)) (by positivity)).trans_eq ?_
    change x^3*((36*u+72*C*v)*2*(2*x)⁻¹)/x^(3/2+δ)=36*x^h₁+72*C*x^h₂
    have hA : x^3*2*(2*x)⁻¹=x^2 := by field_simp [hx.ne']; ring
    calc
      _ = (36*u+72*C*v)*(x^2/x^(3/2+δ)) := by rw [←hA]; ring
      _ = _ := by
        rw [←Real.rpow_natCast x 2,←Real.rpow_sub hx,add_mul]
        dsimp [u,v,h₁,h₂]
        rw [mul_assoc,mul_assoc (72*C),←Real.rpow_add hx,←Real.rpow_add hx]
        congr 3 <;> ring

end
end JSP960.TerminalDegreeAdaptive
