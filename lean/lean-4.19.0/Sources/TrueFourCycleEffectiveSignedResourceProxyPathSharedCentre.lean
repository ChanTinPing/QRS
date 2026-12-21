module

public import TrueFourCycleEffectiveSharedSpokeLogWeight
public import TrueFourCycleEffectiveSignedResourceProxyTetraLocalScalar
public import TrueFourCycleEffectiveRelativePortProductCentre
@[expose] public section

namespace JSP960.TrueFourCycle
noncomputable section

/-- The physical-time Jacobians give exactly one `exp(min)` central
factor even for heterogeneous tails. This does not replace the common
spoke by independent copies, nor assume the cancellation term has a
relative error near zero. The factors a,b are the two different rims. -/
theorem effective_proxy_spoke_center_upper
    {x y D A B p q : ℝ} (hD : 0<D) (hA : 0≤A) (hB : 0≤B)
    (hA' : A≤p*Real.exp (-x)) (hB' : B≤p*Real.exp (-y))
    (hp : 0≤p) (hq : 0≤q)
    (hT : q≤p*Real.exp (-(max x y))) {q' : ℝ} (hq' : 0≤q' ∧ q'≤1) :
    |(Real.exp (2*x)/D)*(Real.exp (2*y)/D)*q*(1-q')*A*B|≤
      (p^3/D^2)*Real.exp (min x y) := by
  have hQ : 0≤q*(1-q') := mul_nonneg hq (sub_nonneg.mpr hq'.2)
  have hQ' : q*(1-q')≤p*Real.exp (-(max x y)) :=
    (mul_le_of_le_one_right hq (by linarith only [hq'.1])).trans hT
  have H : q*(1-q')*A*B≤(p*Real.exp (-(max x y)))*(p*Real.exp (-x))*(p*Real.exp (-y)) :=
    mul_le_mul (mul_le_mul hQ' hA' hA (by positivity)) hB' hB (by positivity)
  rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hq)
    (sub_nonneg.mpr hq'.2)) hA) hB)]
  calc
    _ = ((Real.exp (2*x)/D)*(Real.exp (2*y)/D))*(q*(1-q')*A*B) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left H (by positivity :
      0≤(Real.exp (2*x)/D)*(Real.exp (2*y)/D))).trans_eq (by
      have h : Real.exp (2*x)*Real.exp (2*y)*Real.exp (-(max x y))*Real.exp (-x)*Real.exp (-y)=
          Real.exp (min x y) := by
        rw [←Real.exp_add,←Real.exp_add,←Real.exp_add,←Real.exp_add]
        congr 1
        rcases le_total x y with h|h
        · rw [max_eq_right h,min_eq_left h]; ring
        · rw [max_eq_left h,min_eq_right h]; ring
      calc
        _ = (p^3/D^2)*(Real.exp (2*x)*Real.exp (2*y)*Real.exp (-(max x y))*Real.exp (-x)*Real.exp (-y)) := by
          field_simp [hD.ne']; ring
        _ = _ := by rw [h])

#print axioms effective_proxy_spoke_center_upper
end
end JSP960.TrueFourCycle

