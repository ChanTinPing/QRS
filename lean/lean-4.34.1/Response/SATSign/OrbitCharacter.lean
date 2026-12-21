module

public import Response.SATSign.InverseBudget
public import Response.SATSign.BetaCoefficients
@[expose] public section

namespace Response.SATSign
open MeasureTheory Complex Response.ER

/-- Complex arm character on a positive survival. The log at zero may
be set to zero here, as zero survival is null under each Regular arm law. -/
noncomputable def logCharacter (z : ℂ) (q : ℝ) : ℂ :=
  Complex.exp ((Real.log q:ℂ)*z)

theorem logCharacter_norm {z : ℂ} (hz : 0 ≤ z.re) {q : ℝ} (hq : 0≤q) (hq' : q≤1) :
    ‖logCharacter z q‖ ≤ 1 := by
  rw [logCharacter,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos hq hq') hz)

theorem logCharacter_mult (z : ℂ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    logCharacter z (a*b) = logCharacter z a * logCharacter z b := by
  unfold logCharacter
  rw [Real.log_mul ha.ne' hb.ne',Complex.ofReal_add,add_mul,Complex.exp_add]

noncomputable def spectralExponent (rate : ℝ) (ρ : Law) (n : ℕ) (t : ℝ) : ℝ :=
  2*rate*((∫ p, (logCharacter (spectralZ n t) (Response.SAT.stay p)).re
    ∂(Response.SAT.independent ρ ρ))-1)

theorem spectralExponent_bounds {rate : ℝ} (hr : 0≤rate) (ρ : Law) (n : ℕ) (t : ℝ) :
    -4*rate ≤ spectralExponent rate ρ n t ∧ spectralExponent rate ρ n t ≤ 0 := by
  let μ := Response.SAT.independent ρ ρ
  let f := fun p : UnitInterval × UnitInterval =>
    (logCharacter (spectralZ n t) (Response.SAT.stay p)).re
  have hm : Measurable f := by
    unfold f logCharacter Response.SAT.stay
    fun_prop
  have hnet (p : UnitInterval × UnitInterval) : ‖logCharacter (spectralZ n t) (Response.SAT.stay p)‖ ≤ 1 := by
    refine logCharacter_norm ?_ ?_ ?_
    · simp [spectralZ,Complex.div_re]; positivity
    · exact (Response.SAT.avoid p.1 p.2).property.1
    · exact (Response.SAT.avoid p.1 p.2).property.2
  have hF (p) : |f p|≤1 := (Complex.abs_re_le_norm _).trans (hnet p)
  have hI : Integrable f μ := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => by simpa only [Real.norm_eq_abs] using hF p)
  have hlo : -1≤∫ p,f p ∂μ := by
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono (integrable_const (-1:ℝ)) hI (fun p => (abs_le.mp (hF p)).1))
  have hhi : (∫ p,f p ∂μ)≤1 := by
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono hI (integrable_const (1:ℝ)) (fun p => (abs_le.mp (hF p)).2))
  change -4*rate ≤ 2*rate*((∫ p,f p ∂μ)-1) ∧ 2*rate*((∫ p,f p ∂μ)-1)≤0
  constructor
  · nlinarith [mul_nonneg hr (show 0≤(∫ p,f p ∂μ)+1 by linarith)]
  · exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hhi)

theorem spectralMultiplier_clip {rate : ℝ} (hr : 0≤rate) (h26 : 4*rate≤26)
    (ρ : Law) (n : ℕ) (t : ℝ) :
    spectralExponent rate ρ n t ∈ Set.Icc (-26:ℝ) 0 ∧
      Real.exp (spectralExponent rate ρ n t) ∈ Set.Icc (0:ℝ) 1 := by
  have h := spectralExponent_bounds hr ρ n t
  exact ⟨⟨by linarith only [h.1,h26],h.2⟩,⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr h.2⟩⟩

end Response.SATSign
