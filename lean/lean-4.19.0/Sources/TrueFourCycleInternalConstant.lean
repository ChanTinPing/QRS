module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
@[expose] public section

/-! Scalar evaluation of the internal part of the true four-cycle
coefficient. The conditional lifetime squares are provided by the
shared physical chord coupling; this file does not control exterior
signed contributions or prove the cavity approximation. -/
namespace JSP960.TrueFourCycle
open Filter MeasureTheory Set
open scoped Topology
noncomputable section

def chordCavity (h w : ℝ) : ℝ := (Real.sqrt (1+2*h*w))⁻¹

def cavityWidth (h : ℝ) : ℝ := Real.sqrt (1+2*h)

theorem cavityWidth_sq {h : ℝ} (hh : 0 < h) :
    (cavityWidth h)^2 = 1 + 2*h := Real.sq_sqrt (by linarith)

theorem cavityWidth_gt_one {h : ℝ} (hh : 0 < h) : 1 < cavityWidth h := by
  have hn : 0 ≤ cavityWidth h := Real.sqrt_nonneg _
  by_contra! hb
  have hSq := cavityWidth_sq hh
  nlinarith [mul_nonneg (sub_nonneg.mpr hb) (by linarith : 0 ≤ 1+cavityWidth h)]

private theorem positive_gap {h : ℝ} (hh : 0 < h) {w : ℝ} (hw : w ∈ Icc 0 1) :
    0 < 1+2*h*w := by
  have hn : 0 ≤ 2*h*w := mul_nonneg (by linarith) hw.1
  linarith

private theorem deriv_sqrt_coord {h : ℝ} (hh : 0 < h) {w : ℝ} (hw : w ∈ Icc 0 1) :
    HasDerivAt (fun s => Real.sqrt (1+2*h*s)) (h / Real.sqrt (1+2*h*w)) w := by
  have hA : HasDerivAt (fun s : ℝ => 1+2*h*s) (2*h) w := by
    simpa only [id, mul_one] using ((hasDerivAt_id w).const_mul (2*h)).const_add 1
  convert hA.sqrt (positive_gap hh hw).ne' using 1
  have H : Real.sqrt (1+2*h*w) ≠ 0 := (Real.sqrt_pos.2 (positive_gap hh hw)).ne'
  field_simp [H]

theorem chordCavity_continuousOn {h : ℝ} (hh : 0 < h) :
    ContinuousOn (chordCavity h) (Icc 0 1) := by
  unfold chordCavity
  apply ContinuousOn.inv₀
    ((Real.continuous_sqrt.comp
      (continuous_const.add (continuous_const.mul continuous_id))).continuousOn)
  intro w hw
  exact (Real.sqrt_pos.2 (positive_gap hh hw)).ne'

/-- Exact first and second off-world chord lifetime moments of the
calibrated scalar cavity. -/
theorem chordCavity_integral {h : ℝ} (hh : 0 < h) :
    (∫ w in (0:ℝ)..1, chordCavity h w) = (cavityWidth h - 1)/h := by
  let F (w : ℝ) := Real.sqrt (1+2*h*w)/h
  have hD (w : ℝ) (hw : w ∈ Icc 0 1) : HasDerivAt F (chordCavity h w) w := by
    unfold F chordCavity
    convert (deriv_sqrt_coord hh hw).div_const h using 1
    have H : Real.sqrt (1+2*h*w) ≠ 0 := (Real.sqrt_pos.2 (positive_gap hh hw)).ne'
    field_simp [hh.ne',H]
  have hC : IntervalIntegrable (chordCavity h) volume 0 1 :=
    (chordCavity_continuousOn hh).intervalIntegrable_of_Icc zero_le_one
  have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w hw => hD w (by simpa only [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using hw)) hC
  unfold F at hE
  simpa [cavityWidth,sub_div] using hE

theorem chordCavity_integral_weighted {h : ℝ} (hh : 0 < h) :
    (∫ w in (0:ℝ)..1, 2*w*chordCavity h w) =
      (cavityWidth h^3/3 - cavityWidth h + 2/3)/h^2 := by
  let F (w : ℝ) := let z := Real.sqrt (1+2*h*w); (z^3/3-z)/h^2
  have hd (w : ℝ) (hw : w ∈ Icc 0 1) : HasDerivAt F (2*w*chordCavity h w) w := by
    let z (x : ℝ) := Real.sqrt (1+2*h*x)
    have hzD : HasDerivAt z (h/z w) w := deriv_sqrt_coord hh hw
    have hf := (((hzD.pow 3).div_const 3).sub hzD).div_const (h^2)
    change HasDerivAt (fun w => (z w^3/3-z w)/h^2) (2*w*(z w)⁻¹) w
    convert hf using 1
    have hz : z w ≠ 0 := (Real.sqrt_pos.2 (positive_gap hh hw)).ne'
    have hz2 : z w^2 = 1+2*h*w := Real.sq_sqrt (positive_gap hh hw).le
    field_simp [hh.ne',hz]
    norm_num
    nlinarith only [hz2]
  have hInt : IntervalIntegrable (fun w => 2*w*chordCavity h w) volume 0 1 :=
    (((continuous_const.mul continuous_id).continuousOn).mul
      (chordCavity_continuousOn hh)).intervalIntegrable_of_Icc zero_le_one
  have hE := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w hw => hd w (by simpa only [uIcc_of_le (show (0:ℝ)≤1 by norm_num)] using hw)) hInt
  rw [hE]
  unfold F cavityWidth
  simp only [mul_one,mul_zero,add_zero,Real.sqrt_one,one_pow]
  ring

/-- The second lifetime moment divided by edge survival has an exact
finite-h correction. It is not a ratio of two independent lifetimes. -/
theorem normalized_chord_second_moment {h : ℝ} (hh : 0 < h) :
    (∫ w in (0:ℝ)..1, 2*w*chordCavity h w) / chordCavity h 1 =
      (4/3:ℝ) * (1 - ((cavityWidth h+1)^2)⁻¹) := by
  rw [chordCavity_integral_weighted hh]
  let u := cavityWidth h
  have hu : 1 < u := cavityWidth_gt_one hh
  have huN : u ≠ 0 := by linarith
  have huN' : u+1 ≠ 0 := by linarith
  have huN'' : u-1 ≠ 0 := by linarith
  have hSq : u^2 = 1+2*h := cavityWidth_sq hh
  have hFactor : h = (u-1)*(u+1)/2 := by linarith
  have hEval : chordCavity h 1 = u⁻¹ := by simp [chordCavity,cavityWidth,u]
  rw [hEval]
  change (u^3/3-u+2/3)/h^2/u⁻¹ = (4/3:ℝ)*(1-((u+1)^2)⁻¹)
  rw [hFactor]
  field_simp [huN,huN',huN'']; ring

/-- Two diagonal terms, with the singleton leading alternating sum
already canceled, approach the explicit internal source 8/3. -/
theorem two_diagonal_internal_limit :
    Tendsto (fun h : ℝ => 2 * ((∫ w in (0:ℝ)..1, 2*w*chordCavity h w) / chordCavity h 1))
      atTop (𝓝 (8/3:ℝ)) := by
  have hC : Tendsto (fun h : ℝ => ((cavityWidth h+1)^2)⁻¹) atTop (𝓝 0) := by
    have hZ : Tendsto (fun h : ℝ => ((1+2*h:ℝ))⁻¹) atTop (𝓝 0) := by
      apply tendsto_inv_atTop_zero.comp
      apply tendsto_atTop.2
      intro a
      filter_upwards [eventually_ge_atTop a,eventually_ge_atTop (0:ℝ)] with h hh ht
      linarith
    apply squeeze_zero' (Eventually.of_forall (fun h => inv_nonneg.mpr (sq_nonneg _))) _ hZ
    filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
    have hv : 1 < cavityWidth h := cavityWidth_gt_one hh
    have hs := cavityWidth_sq hh
    exact inv_anti₀ (by linarith : 0 < 1+2*h) (by
      nlinarith : 1+2*h ≤ (cavityWidth h+1)^2)
  have h := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (1:ℝ)) atTop (𝓝 1)).sub hC
  have h4 := (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => (4/3:ℝ)) atTop (𝓝 (4/3:ℝ))).mul h
  have he : Tendsto (fun x : ℝ => 2 * ((4/3:ℝ)*(1 - ((cavityWidth x+1)^2)⁻¹)))
      atTop (𝓝 (8/3:ℝ)) := by
    convert (tendsto_const_nhds :
      Tendsto (fun _ : ℝ => (2:ℝ)) atTop (𝓝 2)).mul h4 using 1
    norm_num
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with h hh
  rw [normalized_chord_second_moment hh]

end
end JSP960.TrueFourCycle
