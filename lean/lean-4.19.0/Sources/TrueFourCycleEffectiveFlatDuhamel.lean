module

public import TrueFourCycleEffectiveNonautonomousDyson
@[expose] public section

namespace JSP960.TrueFourCycle

open intervalIntegral
noncomputable section
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- Exact left integrating-factor identity for the time-dependent
perturbation of a flat-link semigroup. No interchange of noncommuting
factors is used. In applications F is the flat backward flow. -/
theorem effective_flat_left_integrating_factor
    (P : A) (R F E : ℝ→A) (a b : ℝ)
    (hR : Continuous R)
    (hF : ∀ t, HasDerivAt F (F t*P) t)
    (hE : ∀ t, HasDerivAt E (-((P+R t)*E t)) t) :
    F b*E b = F a*E a - ∫ t in a..b, F t*R t*E t := by
  have hD (t : ℝ) : HasDerivAt (fun t=>F t*E t) (-(F t*R t*E t)) t := by
    convert (hF t).mul (hE t) using 1
    noncomm_ring
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hF t).continuousAt)
  have hEc : Continuous E := continuous_iff_continuousAt.mpr (fun t=>(hE t).continuousAt)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t=>F t*E t) (f':=fun t=> -(F t*R t*E t))
    (fun t _=>hD t) (((hFc.mul hR).mul hEc).neg.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg] at hh
  rw [sub_eq_add_neg]
  rw [hh]
  abel

theorem effective_flat_right_integrating_factor
    (P : A) (R F E : ℝ→A) (a b : ℝ)
    (hR : Continuous R)
    (hF : ∀ t, HasDerivAt F (P*F t) t)
    (hE : ∀ t, HasDerivAt E (-(E t*(P+R t))) t) :
    E b*F b = E a*F a - ∫ t in a..b, E t*R t*F t := by
  have hD (t : ℝ) : HasDerivAt (fun t=>E t*F t) (-(E t*R t*F t)) t := by
    convert (hE t).mul (hF t) using 1
    noncomm_ring
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun t=>(hF t).continuousAt)
  have hEc : Continuous E := continuous_iff_continuousAt.mpr (fun t=>(hE t).continuousAt)
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t=>E t*F t) (f':=fun t=> -(E t*R t*F t))
    (fun t _=>hD t) (((hEc.mul hR).mul hFc).neg.intervalIntegrable a b)
  rw [intervalIntegral.integral_neg] at hh
  rw [sub_eq_add_neg,hh]
  abel

def effectiveFlatBackward (P : A) (b t : ℝ) : A :=
  1 + (Real.exp (t-b)-1) • P

omit [CompleteSpace A] in
theorem effective_flat_backward_deriv (P : A) (hP : P*P=P) (b t : ℝ) :
    HasDerivAt (effectiveFlatBackward P b) (effectiveFlatBackward P b t * P) t := by
  have hd := ((((hasDerivAt_id t).sub_const b).exp).sub_const 1).smul_const P
  have h := hd.const_add (1:A)
  unfold effectiveFlatBackward
  convert h using 1
  · simp only [id_eq]
  · simp only [add_mul, one_mul, smul_mul_assoc, hP, id_eq, mul_one]
    calc
      P + (Real.exp (t-b)-1) • P = (1+(Real.exp (t-b)-1)) • P := by rw [add_smul, one_smul]
      _ = Real.exp (t-b) • P := by congr 1; ring

theorem effective_flat_duhamel_left (P : A) (hP : P*P=P) (R E : ℝ→A) (a b : ℝ)
    (hR : Continuous R) (hE : ∀ t, HasDerivAt E (-((P+R t)*E t)) t) :
    E b = effectiveFlatBackward P b a * E a -
      ∫ t in a..b, effectiveFlatBackward P b t * R t * E t := by
  simpa [show effectiveFlatBackward P b b=1 by simp [effectiveFlatBackward]]
    using effective_flat_left_integrating_factor P R (effectiveFlatBackward P b) E a b hR
      (effective_flat_backward_deriv P hP b) hE

#print axioms effective_flat_duhamel_left
#print axioms effective_flat_right_integrating_factor
#print axioms effective_flat_left_integrating_factor
end
end JSP960.TrueFourCycle
