module

public import TrueFourCycleRestoreRawClosingBudget
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookPrivateCavity JSP960.BookJointSurvival.Timeline Filter
open scoped Topology
noncomputable section

def restoreHomogeneousDiamondAmplitude (D : ℝ) : ℝ :=
  (benchmark D 1)^4*(2*(∫ t in (0:ℝ)..1,t*benchmark D t))

set_option maxHeartbeats 800000 in
theorem restore_homogeneous_amplitude_lower (D : ℝ) (hD : (10:ℝ)^10≤D) :
    (999/1000:ℝ)*((4/3:ℝ)*(1/Real.sqrt (2*D))^5) ≤ restoreHomogeneousDiamondAmplitude D := by
  let w := Real.sqrt (2*D)
  let x := (2*D)⁻¹
  let r := benchmark D 1*w
  let a := w*(2*(∫ t in (0:ℝ)..1,t*benchmark D t))
  have hD0 : 0<D := by nlinarith only [hD]
  have hw : 0<w := Real.sqrt_pos.mpr (by positivity)
  have hx : 0<x := by unfold x; positivity
  have hxU : x≤1/(10:ℝ)^10 := by
    simpa only [x,one_div] using
      inv_anti₀ (show 0<(10:ℝ)^10 by norm_num) (show (10:ℝ)^10≤2*D by linarith only [hD])
  have hs : Real.sqrt x≤1/100000 := by
    exact Real.sqrt_le_iff.mpr ⟨by norm_num,hxU.trans (by norm_num)⟩
  have hr : r=(Real.sqrt (1+x))⁻¹ := by
    have hL : 1+2*D=(2*D)*(1+x) := by
      dsimp [x]
      field_simp [hD0.ne']
      ring
    have hR : 0<Real.sqrt (1+x) := Real.sqrt_pos.mpr (by positivity)
    unfold r benchmark
    rw [mul_one,hL,Real.sqrt_mul (by positivity : 0≤2*D)]
    change (w*Real.sqrt (1+x))⁻¹*w=_
    field_simp [hw.ne',hR.ne']
  have hX0 : 0<Real.sqrt (1+x) := Real.sqrt_pos.mpr (by positivity)
  have hX1 : 1≤Real.sqrt (1+x) := Real.one_le_sqrt.mpr (by linarith)
  have hX2 : Real.sqrt (1+x)≤1+x :=
    Real.sqrt_le_iff.mpr ⟨by linarith only [hx.le],by nlinarith only [hx.le,sq_nonneg x]⟩
  have hr0 : 0≤r := by rw [hr]; positivity
  have hrU : r≤1 := by rw [hr]; exact (inv_le_one₀ hX0).mpr hX1
  have hrL : 1-x≤r := by
    rw [hr]
    refine le_trans ?_ (inv_anti₀ hX0 hX2)
    rw [←one_div]
    exact (le_div_iff₀ (by positivity : 0<1+x)).mpr (by nlinarith only [sq_nonneg x])
  have hr4 : (9999/10000:ℝ)≤r^4 := by
    have hQ : 1+r+r^2+r^3≤4 := by
      have h2 := pow_le_one₀ hr0 hrU (n:=2)
      have h3 := pow_le_one₀ hr0 hrU (n:=3)
      linarith only [hrU,h2,h3]
    have h := mul_le_mul (show 1-r≤x by linarith) hQ
      (by positivity : 0≤1+r+r^2+r^3) hx.le
    have he : (1-r)*(1+r+r^2+r^3)=1-r^4 := by ring
    rw [he] at h
    linarith only [h,hxU]
  have hC := (restore_shared_chord_coefficient D hD0).2
  have ha : (9999/10000:ℝ)*(4/3:ℝ)≤a := by
    change (4/3:ℝ)-a≤2*Real.sqrt x at hC
    linarith only [hC,hs]
  have ha0 : 0≤a := (by norm_num : (0:ℝ)≤(9999/10000)*(4/3)).trans ha
  apply (le_of_mul_le_mul_right ?_ (pow_pos hw 5))
  have hLeft : (999/1000:ℝ)*((4/3:ℝ)*(1/w)^5)*w^5=(999/1000:ℝ)*(4/3) := by
    field_simp [hw.ne']
    ring
  have hRight : restoreHomogeneousDiamondAmplitude D*w^5=r^4*a := by
    unfold restoreHomogeneousDiamondAmplitude r a
    ring
  rw [hLeft,hRight]
  exact (by norm_num : (999/1000:ℝ)*(4/3) ≤ (9999/10000)*((9999/10000)*(4/3))).trans
    (mul_le_mul hr4 ha (by norm_num) (pow_nonneg hr0 _))

theorem eventually_restore_actual_homogeneous_amplitude_lower :
    ∀ᶠ n : ℕ in atTop,
      (999/1000:ℝ)*restoreNominalChordAmplitude n≤restoreHomogeneousDiamondAmplitude (lowerCommonD n) := by
  have hη : 0<2*sharedCutEta := by norm_num [sharedCutEta]
  have hL := ((tendsto_rpow_atTop hη).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop
      ((10:ℝ)^10)
  filter_upwards [hL,eventually_ge_atTop (12:ℕ)] with n hN hn
  have hCorr := JSP960.BookSingleSurvival.IntegerCut.integer_cut_polynomial_corridor
    (show 0≤sharedCutEta by norm_num [sharedCutEta])
    (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn
  exact restore_homogeneous_amplitude_lower _ (hN.trans hCorr.2.2.1)

end
end JSP960.TrueFourCycle
