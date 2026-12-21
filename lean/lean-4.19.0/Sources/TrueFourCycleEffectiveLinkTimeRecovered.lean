module

public import Mathlib
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
noncomputable section

def effectiveLinkPhysicalTime (h s : ℝ) : ℝ := (Real.exp (2*s)-1)/(2*h)
def effectiveLinkPhysicalProfile (h t : ℝ) : ℝ := 1 / Real.sqrt (1+2*h*t)

theorem effective_link_physical_time_deriv (h s : ℝ) (hh : 0<h) :
    HasDerivAt (effectiveLinkPhysicalTime h) (Real.exp (2*s)/h) s := by
  have hD := ((((hasDerivAt_id s).const_mul 2).exp).sub_const 1).div_const (2*h)
  convert hD using 1
  dsimp only [id_eq]
  field_simp [hh.ne']
  ring

theorem effective_link_physical_profile_time (h s : ℝ) (hh : 0<h) :
    effectiveLinkPhysicalProfile h (effectiveLinkPhysicalTime h s)=Real.exp (-s) := by
  have he : Real.exp (2*s)=Real.exp s^2 := by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  have ht : 1+2*h*effectiveLinkPhysicalTime h s=Real.exp (2*s) := by
    unfold effectiveLinkPhysicalTime
    field_simp [hh.ne']
  rw [effectiveLinkPhysicalProfile,ht,he,Real.sqrt_sq_eq_abs,abs_of_pos (Real.exp_pos s),
    one_div,Real.exp_neg]

theorem effective_ordinary_lifetime_time_change_recovered {h a b : ℝ} (hh : 0<h)
    (f g : ℝ→ℝ) (hf : Continuous f) (hg : Continuous g) :
    (∫ t in effectiveLinkPhysicalTime h a..effectiveLinkPhysicalTime h b, f t*g t)
      = ∫ s in a..b,
        ((f (effectiveLinkPhysicalTime h s)/Real.exp (-s)) *
          (g (effectiveLinkPhysicalTime h s)/Real.exp (-s)))/h := by
  rw [←integral_comp_mul_deriv (fun t _=>effective_link_physical_time_deriv h t hh)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const h).continuousOn)
    (hf.mul hg)]
  congr 1
  funext s
  dsimp only [Function.comp_apply]
  rw [Real.exp_neg,show Real.exp (2*s)=Real.exp s*Real.exp s by
    rw [←Real.exp_add]; congr 1; ring]
  field_simp [(Real.exp_pos s).ne']
  ring

theorem effective_shared_factor_time_change_recovered {h a b : ℝ} (hh : 0<h)
    (f : ℝ→ℝ) (hf : Continuous f) :
    (∫ t in effectiveLinkPhysicalTime h a..effectiveLinkPhysicalTime h b, f t)
      = ∫ s in a..b, (f (effectiveLinkPhysicalTime h s)/Real.exp (-s))*Real.exp s/h := by
  rw [←integral_comp_mul_deriv (fun t _=>effective_link_physical_time_deriv h t hh)
    (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).div_const h).continuousOn) hf]
  congr 1
  funext s
  dsimp only [Function.comp_apply]
  rw [Real.exp_neg,show Real.exp (2*s)=Real.exp s*Real.exp s by
    rw [←Real.exp_add]; congr 1; ring]
  field_simp [(Real.exp_pos s).ne']
  ring

#print axioms effective_ordinary_lifetime_time_change_recovered
#print axioms effective_shared_factor_time_change_recovered
end
end JSP960.TrueFourCycle
