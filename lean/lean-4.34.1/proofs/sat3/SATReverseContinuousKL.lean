module

public import SATReverseClippedScore
@[expose] public section

/-! Continuous paid conditional entropy; integrates the exact
nonnegative centering square on the original cavity probability law.
No discretization of the real forward/reverse fields is used. -/
noncomputable section
open MeasureTheory Filter Real
namespace Response.SATModel.ReverseReport

def paidRelativeDensity (f g F G : ℝ) : ℝ := f * Real.log ((f*G)/(g*F))

theorem paidRelativeDensity_bounds {f g F G : ℝ}
    (hf : 0 < f) (hg : 0 < g) (hF : 0 < F) (hG : 0 < G) :
    f-(F/G)*g ≤ paidRelativeDensity f g F G ∧
      paidRelativeDensity f g F G ≤ (G/F)*(f^2/g)-f := by
  have hd : 0 < f*G/(g*F) := div_pos (mul_pos hf hG) (mul_pos hg hF)
  constructor
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (inv_pos.mpr hd)) hf.le
    rw [Real.log_inv] at h
    unfold paidRelativeDensity
    rw [show f*((f*G/(g*F))⁻¹-1) = (F/G)*g-f by
      field_simp [hf.ne',hG.ne',hg.ne',hF.ne']] at h
    linarith only [h]
  · have h := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hd) hf.le
    unfold paidRelativeDensity
    refine h.trans_eq ?_
    field_simp [hg.ne',hF.ne']

theorem continuous_paid_relative_entropy {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] {f g : A → ℝ}
    (hf : Measurable f) (hg : Measurable g) (hfi : Integrable f μ) (hgi : Integrable g μ)
    (hfp : ∀ x,0<f x) (hgp : ∀ x,0<g x)
    (hQ : Integrable (fun x => f x^2/g x) μ)
    {F G : ℝ} (hF : 0<F) (hG : 0<G)
    (hFm : (∫ x,f x ∂μ)=F) (hGm : (∫ x,g x ∂μ)=G)
    (a : ℝ) :
    (∫ x,paidRelativeDensity (f x) (g x) F G ∂μ) ≤
      (G/F)*(∫ x,(f x-a*g x)^2/g x ∂μ) := by
  have hmf : Measurable (fun x => paidRelativeDensity (f x) (g x) F G) := by
    unfold paidRelativeDensity
    exact hf.mul (((hf.mul measurable_const).div (hg.mul measurable_const)).log)
  have hBounds (x : A) := paidRelativeDensity_bounds (hfp x) (hgp x) hF hG
  have hPrice : Integrable (fun x => paidRelativeDensity (f x) (g x) F G) μ := by
    refine ((hQ.const_mul (G/F)).add (hgi.const_mul (F/G))).mono' hmf.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    have hh := hBounds x
    have h₁ : 0 ≤ G/F*(f x^2/g x) :=
      mul_nonneg (div_nonneg hG.le hF.le) (div_nonneg (sq_nonneg _) (hgp x).le)
    have h₂ : 0 ≤ F/G*g x := mul_nonneg (div_nonneg hF.le hG.le) (hgp x).le
    rw [Real.norm_eq_abs]
    change |paidRelativeDensity (f x) (g x) F G| ≤ G/F*(f x^2/g x)+F/G*g x
    exact abs_le.mpr ⟨by linarith only [hh.1,h₁,(hfp x).le],
      by linarith only [hh.2,h₂,(hfp x).le]⟩
  have hBound := integral_mono hPrice ((hQ.const_mul _).sub hfi) (fun x => (hBounds x).2)
  change _ ≤ ∫ x,G/F*(f x^2/g x)-f x ∂μ at hBound
  rw [integral_sub (hQ.const_mul _) hfi,integral_const_mul,hFm] at hBound
  have he : (fun x => (f x-a*g x)^2/g x) =
    fun x => f x^2/g x-(2*a)*f x+a^2*g x := by
    funext x
    field_simp [(hgp x).ne'] ; ring
  have hE :
      (∫ x,(f x-a*g x)^2/g x ∂μ) = (∫ x,f x^2/g x ∂μ)-2*a*F+a^2*G := by
    have hi : Integrable (fun x => f x^2/g x-2*a*f x) μ := hQ.sub (hfi.const_mul _)
    rw [he,integral_add hi (hgi.const_mul _),integral_sub hQ (hfi.const_mul _),
      integral_const_mul,integral_const_mul,hFm,hGm]
  refine hBound.trans ?_
  rw [hE]
  have hr : (G/F)*((∫ x,f x^2/g x ∂μ)-2*a*F+a^2*G) -
       ((G/F)*(∫ x,f x^2/g x ∂μ)-F) = (a*G-F)^2/F := by
    field_simp [hF.ne'] ; ring
  apply sub_nonneg.mp
  rw [hr]
  exact div_nonneg (sq_nonneg _) hF.le

#print axioms continuous_paid_relative_entropy
end Response.SATModel.ReverseReport
