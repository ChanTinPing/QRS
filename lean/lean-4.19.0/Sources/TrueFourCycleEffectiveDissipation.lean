module

public import TrueFourCycleEffectiveSignedColumn
public import BookPrivateCavityResourceSemigroup
@[expose] public section

/-! A genuinely time-dependent negative link evolution is stable in
Euclidean norm. Large positive row budget is not exponentiated:
the flat component is dissipative and costs nothing in the energy
inequality. This supplies the spectral leg for the signed row and
column opening estimate. -/
namespace JSP960.TrueFourCycle
open scoped RealInnerProductSpace
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

set_option maxHeartbeats 1500000 in
theorem nonautonomous_dissipative_link_norm
    (v : ℝ → F) (P : F →L[ℝ] F) (R : ℝ → F →L[ℝ] F)
    {a b δ : ℝ} (hab : a ≤ b)
    (hP : ∀ y : F, (0:ℝ) ≤ inner ℝ y (P y))
    (hR : ∀ t ∈ Set.Icc a b, ‖R t‖ ≤ δ)
    (hDeriv : ∀ t ∈ Set.Icc a b, HasDerivAt v (-(P (v t) + R t (v t))) t) :
    ‖v b‖ ≤ Real.exp (δ*(b-a))*‖v a‖ := by
  let w := fun t => ‖v t‖^2
  let weight := fun t => Real.exp (-2*δ*(t-a))
  let J : F →L[ℝ] F →L[ℝ] ℝ := innerSL ℝ
  let forcing (t : ℝ) : ℝ := -2*inner ℝ (v t) (P (v t)) - 2*inner ℝ (v t) (R t (v t))
  have hw (t : ℝ) (ht : t ∈ Set.Icc a b) : HasDerivAt w (forcing t) t := by
    have hh := ((J.hasFDerivAt.comp_hasDerivAt t (hDeriv t ht)).clm_apply (hDeriv t ht))
    convert hh using 1
    · funext r
      exact (real_inner_self_eq_norm_sq _).symm
    · change forcing t = inner ℝ (-(P (v t) + R t (v t))) (v t) +
        inner ℝ (v t) (-(P (v t) + R t (v t)))
      rw [inner_neg_left,inner_neg_right,real_inner_comm (v t) (P (v t) + R t (v t)),inner_add_right]
      unfold forcing
      ring
  have hBound (t : ℝ) (ht : t ∈ Set.Icc a b) : forcing t ≤ 2*δ*w t := by
    have hC := abs_real_inner_le_norm (v t) (R t (v t))
    have hCLM : ‖R t (v t)‖ ≤ δ*‖v t‖ :=
      ((R t).le_opNorm (v t)).trans (mul_le_mul_of_nonneg_right (hR t ht) (norm_nonneg _))
    have hI : -(inner ℝ (v t) (R t (v t))) ≤ ‖v t‖*(δ*‖v t‖) :=
      (neg_le_abs _).trans (hC.trans (mul_le_mul_of_nonneg_left hCLM (norm_nonneg _)))
    dsimp only [forcing,w]
    nlinarith only [hI,hP (v t)]
  have hWeight (t : ℝ) : HasDerivAt weight ((-2*δ)*weight t) t := by
    have hb := (((hasDerivAt_id t).sub_const a).const_mul (-2*δ)).exp
    simpa only [weight,id_eq,one_mul,mul_one,mul_comm] using hb
  have hCombined (t : ℝ) (ht : t ∈ Set.Icc a b) :
      HasDerivAt (fun t => weight t*w t) (weight t*(forcing t-2*δ*w t)) t := by
    convert (hWeight t).mul (hw t ht) using 1; ring
  have hAnti : AntitoneOn (fun t => weight t*w t) (Set.Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro t ht
      exact (hCombined t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hCombined t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hCombined t (interior_subset ht)).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr (hBound t (interior_subset ht)))
  have hEnergy := hAnti ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩ hab
  change weight b*w b ≤ weight a*w a at hEnergy
  have hAtA : weight a = 1 := by simp [weight]
  rw [hAtA,one_mul] at hEnergy
  have hE : weight b = (Real.exp (2*δ*(b-a)))⁻¹ := by
    dsimp [weight]
    rw [← Real.exp_neg]
    congr 1
    ring
  rw [hE] at hEnergy
  have hh := mul_le_mul_of_nonneg_left hEnergy (Real.exp_nonneg (2*δ*(b-a)))
  rw [← mul_assoc,mul_inv_cancel₀ (Real.exp_ne_zero _),one_mul] at hh
  have hSq : (Real.exp (δ*(b-a))*‖v a‖)^2 = Real.exp (2*δ*(b-a))*w a := by
    rw [mul_pow,← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hNon : 0 ≤ Real.exp (δ*(b-a))*‖v a‖ := by positivity
  have hNon' : 0 ≤ ‖v b‖ := norm_nonneg _
  dsimp [w] at hh hSq
  nlinarith only [hh,hSq,hNon,hNon']

end
end JSP960.TrueFourCycle

