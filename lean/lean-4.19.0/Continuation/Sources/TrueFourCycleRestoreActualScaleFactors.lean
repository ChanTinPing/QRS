module

public import TrueFourCycleRestoreActualAbsoluteResidual
@[expose] public section

/-! Source only. The actual cut supplies the same deterministic
amplitude and size factors to both directions of the restored limit. -/
namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory Real
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Topology Classical BigOperators
noncomputable section

def restoreScaledDiamondAmplitude (n : ℕ) : ℝ :=
  restoreHomogeneousDiamondAmplitude (lowerCommonD n)*(Real.sqrt (2*lowerCommonD n))^5

theorem restore_scaled_diamond_amplitude_tendsto :
    Tendsto restoreScaledDiamondAmplitude atTop (𝓝 (4/3:ℝ)) := by
  let D := lowerCommonD
  let x (n : ℕ) := (2*D n)⁻¹
  let a (n : ℕ) := Real.sqrt (2*D n)*(2*(∫ t in (0:ℝ)..1,t*benchmark (D n) t))
  let r (n : ℕ) := (Real.sqrt (1+x n))⁻¹
  have hx : Tendsto x atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (restore_cut_density_tends_top.const_mul_atTop (by norm_num))
  have hRoot : Tendsto (fun n=>Real.sqrt (1+x n)) atTop (𝓝 1) := by
    simpa only [add_zero,Real.sqrt_one] using
      ((tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).add hx).sqrt
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa only [inv_one] using hRoot.inv₀ (by norm_num : (1:ℝ)≠0)
  have hD : ∀ᶠ n in atTop,0<D n := restore_cut_density_tends_top.eventually_gt_atTop 0
  have hx2 : Tendsto (fun n=>2*Real.sqrt (x n)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero,mul_zero] using hx.sqrt.const_mul (2:ℝ)
  have hErr : Tendsto (fun n=>(4/3:ℝ)-a n) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hx2
    · filter_upwards [hD] with n hDn
      exact (restore_shared_chord_coefficient (D n) hDn).1
    · filter_upwards [hD] with n hDn
      exact (restore_shared_chord_coefficient (D n) hDn).2
  have ha : Tendsto a atTop (𝓝 (4/3:ℝ)) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(4/3:ℝ)) atTop (𝓝 (4/3:ℝ))).sub hErr
    simpa only [sub_zero,sub_sub_cancel] using h
  have hProduct : Tendsto (fun n=>(r n)^4*a n) atTop (𝓝 (4/3:ℝ)) := by
    simpa only [one_pow,one_mul] using (hr.pow 4).mul ha
  apply hProduct.congr'
  filter_upwards [hD] with n hDn
  let w := Real.sqrt (2*D n)
  have hw : 0<w := Real.sqrt_pos.mpr (by positivity)
  have hx0 : 0≤x n := by unfold x; positivity
  have hz : 0<Real.sqrt (1+x n) := Real.sqrt_pos.mpr (by linarith)
  have hShift : 1+2*D n=(2*D n)*(1+x n) := by
    dsimp [x]
    field_simp [hDn.ne']
    ring
  have hQ : benchmark (D n) 1*w=r n := by
    unfold benchmark r
    rw [mul_one,hShift,Real.sqrt_mul (by positivity : 0≤2*D n)]
    change (w*Real.sqrt (1+x n))⁻¹*w=(Real.sqrt (1+x n))⁻¹
    field_simp [hw.ne',hz.ne']
  rw [←hQ]
  unfold restoreScaledDiamondAmplitude restoreHomogeneousDiamondAmplitude a w D
  ring

def restoreOrderedFallingFactor (n : ℕ) : ℝ :=
  (1-(n:ℝ)⁻¹)*(1-2*(n:ℝ)⁻¹)*(1-3*(n:ℝ)⁻¹)

theorem restore_ordered_falling_factor_tendsto :
    Tendsto restoreOrderedFallingFactor atTop (𝓝 1) := by
  have hInv : Tendsto (fun n : ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun n : ℕ=>1-(n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub hInv
  have h2 (k : ℝ) : Tendsto (fun n : ℕ=>1-k*(n:ℝ)⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ=>(1:ℝ)) atTop (𝓝 1)).sub (hInv.const_mul k)
  simpa only [restoreOrderedFallingFactor,one_mul] using (h1.mul (h2 2)).mul (h2 3)

theorem restore_nominal_capacity_eq_diamond_factors (n : ℕ) (hn : 12≤n) :
    restoreOrderedCapacity n (restoreNominalCenter n)=
      restoreOrderedFallingFactor n*restoreDiamondNorm n*(1/Real.sqrt (2*lowerCommonD n))^5 := by
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hShape :
      (n:ℝ)*((n:ℝ)-1)*((n:ℝ)-2)*((n:ℝ)-3)=restoreOrderedFallingFactor n*(n:ℝ)^4 := by
    unfold restoreOrderedFallingFactor
    field_simp [hN.ne']
    ring
  unfold restoreOrderedCapacity nativeC4DensityCapacity restoreDiamondNorm
  rw [←restore_cut_nominal_cancellation n hn,hShape]
  ring

theorem restore_diamond_main_scaled_exact (n : ℕ) (hn : 12≤n) (G : Graph) :
    restoreOrderedDiamondMain n G*restoreOrderedFallingFactor n=
      restoreOrderedCapacity n (restoreNominalCenter n)*
        (2*(restoreDiamondCount (n:=n) G/restoreDiamondNorm n)*restoreScaledDiamondAmplitude n) := by
  have hM : 0<restoreDiamondNorm n := by
    have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have hp := (restore_cut_fraction_bounds n hn).2.1
    unfold restoreDiamondNorm
    positivity
  have hD := (JSP960.BookSingleSurvival.IntegerCut.integer_cut_polynomial_corridor
    sharedCutEta_lower_admissible.1.le (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hn).2.2.1
  have hD0 : 0<lowerCommonD n :=
    (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<n by omega)) _).trans_le hD
  have hw : 0<Real.sqrt (2*lowerCommonD n) := Real.sqrt_pos.mpr (by positivity)
  rw [restore_nominal_capacity_eq_diamond_factors n hn]
  unfold restoreOrderedDiamondMain restoreScaledDiamondAmplitude
  field_simp [hM.ne',hw.ne']
  ring

theorem restore_forecast_capacity_eq_nominal_ratio (n : ℕ) (hn : 0<n) (q : ℝ) :
    restoreOrderedCapacity n q=restoreOrderedCapacity n (restoreNominalCenter n)*
      (q/restoreNominalCenter n)^5 := by
  have hb : 0<restoreNominalCenter n := by
    rw [restore_nominal_center_sqrt n hn]
    have hN : 0<(n:ℝ) := by exact_mod_cast hn
    positivity
  unfold restoreOrderedCapacity nativeC4DensityCapacity
  field_simp [hb.ne']
  ring

#print axioms restore_scaled_diamond_amplitude_tendsto
#print axioms restore_diamond_main_scaled_exact
end
end JSP960.TrueFourCycle