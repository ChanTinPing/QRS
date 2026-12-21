module

public import TrueFourCycleEffectiveLinkTimeRecovered
public import Mathlib.MeasureTheory.Function.Jacobian
@[expose] public section

/-! Measured time change for genuine source errors. The integrands may
include moving-domain indicators and absolute values; continuity of
the physical source error is not needed for these identities. -/
namespace JSP960.TrueFourCycle
open MeasureTheory Set
noncomputable section

def nativeSourceLogHorizon (h : ℝ) : ℝ := Real.log (1+2*h)/2

theorem native_source_physical_time_strictMono {h : ℝ} (hh : 0<h) :
    StrictMono (effectiveLinkPhysicalTime h) := by
  intro x y hxy
  unfold effectiveLinkPhysicalTime
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith : 2*x<2*y)) 1)
    (by positivity)

theorem native_source_physical_time_image {h : ℝ} (hh : 0<h) :
    effectiveLinkPhysicalTime h '' Icc 0 (nativeSourceLogHorizon h)=Icc 0 1 := by
  let f := effectiveLinkPhysicalTime h
  let R := nativeSourceLogHorizon h
  have hR : 0≤R := by
    exact div_nonneg (Real.log_nonneg (by linarith : 1≤1+2*h)) (by norm_num)
  have hf : Continuous f :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub continuous_const).div_const _
  have h0 : f 0=0 := by simp [f,effectiveLinkPhysicalTime]
  have h1 : f R=1 := by
    unfold f R effectiveLinkPhysicalTime nativeSourceLogHorizon
    rw [show 2*(Real.log (1+2*h)/2)=Real.log (1+2*h) by ring,
      Real.exp_log (by positivity : 0<1+2*h)]
    rw [add_sub_cancel_left,div_self (by positivity : 2*h≠0)]
  change f '' Icc 0 R=Icc 0 1
  calc
    _ = Icc (f 0) (f R) := Subset.antisymm
      (native_source_physical_time_strictMono hh).monotone.image_Icc_subset
      (intermediate_value_Icc hR hf.continuousOn)
    _ = _ := by rw [h0,h1]

theorem native_source_physical_time_measured_substitution {h : ℝ} (hh : 0<h)
    (f : ℝ→ℝ) :
    (∫ t in Icc (0:ℝ) 1,f t)=
      ∫ u in Icc (0:ℝ) (nativeSourceLogHorizon h),((Real.exp (2*u))/h)*f (effectiveLinkPhysicalTime h u) := by
  have hJac := integral_image_eq_integral_abs_deriv_smul
    (s:=Icc (0:ℝ) (nativeSourceLogHorizon h)) (f:=effectiveLinkPhysicalTime h)
    (f':=fun u=>Real.exp (2*u)/h) measurableSet_Icc
    (fun u _=>(effective_link_physical_time_deriv h u hh).hasDerivWithinAt)
    (native_source_physical_time_strictMono hh).injective.injOn f
  rw [native_source_physical_time_image hh] at hJac
  calc
    _ = _ := hJac
    _ = _ := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro u _
      dsimp only
      rw [smul_eq_mul,abs_of_pos (by positivity : 0<Real.exp (2*u)/h)]

theorem native_source_measured_equal_time {h : ℝ} (hh : 0<h) (f : ℝ→ℝ) :
    (∫ u in Icc (0:ℝ) (nativeSourceLogHorizon h),((Real.exp (3*u))/h)*f (effectiveLinkPhysicalTime h u)) =
      ∫ t in Icc (0:ℝ) 1,f t/effectiveLinkPhysicalProfile h t := by
  rw [native_source_physical_time_measured_substitution hh
    (fun t=>f t/effectiveLinkPhysicalProfile h t)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  dsimp only
  rw [effective_link_physical_profile_time h u hh]
  rw [show f (effectiveLinkPhysicalTime h u)/Real.exp (-u) =
    f (effectiveLinkPhysicalTime h u)*Real.exp u by
      rw [div_eq_mul_inv,←Real.exp_neg,neg_neg]]
  rw [show 3*u=2*u+u by ring,Real.exp_add]
  ring

theorem native_source_measured_mixed_time {h : ℝ} (hh : 0<h) (f : ℝ→ℝ) :
    (∫ u in Icc (0:ℝ) (nativeSourceLogHorizon h),((Real.exp u)/h)*f (effectiveLinkPhysicalTime h u)) =
      ∫ t in Icc (0:ℝ) 1,effectiveLinkPhysicalProfile h t*f t := by
  rw [native_source_physical_time_measured_substitution hh
    (fun t=>effectiveLinkPhysicalProfile h t*f t)]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  dsimp only
  rw [effective_link_physical_profile_time h u hh,
    show Real.exp u=Real.exp (2*u)*Real.exp (-u) by
      rw [←Real.exp_add,show 2*u+-u=u by ring]]
  ring

end
end JSP960.TrueFourCycle
