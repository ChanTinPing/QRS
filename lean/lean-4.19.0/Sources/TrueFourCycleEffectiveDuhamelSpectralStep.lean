module

public import TrueFourCycleEffectiveDuhamelSeriesChart
public import TrueFourCycleEffectiveOperatorEvolution
@[expose] public section

namespace JSP960.TrueFourCycle
open MeasureTheory Set intervalIntegral
open scoped RealInnerProductSpace
noncomputable section
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem effective_flat_backward_operator_bound
    (P : EffectiveEnd F) (hP : P*P=P)
    (hPos : ∀ y : F,(0:ℝ) ≤ inner ℝ y (P y)) {s b : ℝ} (hs : s≤b) :
    ‖effectiveFlatBackward P b s‖≤1 := by
  let E := fun u=>effectiveFlatBackward P b (b-u)
  have hI : E 0=1 := by simp [E,effectiveFlatBackward]
  have hDiff (t : ℝ) : HasDerivAt E (-(P*E t)) t := by
    have hrev : HasDerivAt (fun u : ℝ => b-u) (-1) t := by
      simpa only [id_eq] using ((hasDerivAt_id t).const_sub b)
    have h := (effective_flat_backward_deriv_right P hP b (b-t)).scomp t hrev
    simpa [E,Function.comp_def] using h
  have h := effective_left_operator_evolution_bound E P (fun _=>0) (sub_nonneg.mpr hs) hI
    hPos (fun _ _ => norm_zero.le) (fun t _ => by simpa only [add_zero] using hDiff t)
  have hb : b-(b-s)=s := by ring
  simpa [E,hb] using h

theorem effective_duhamel_spectral_step
    (right : Bool) (P : EffectiveEnd F) (hP : P*P=P)
    (hPos : ∀ y : F,(0:ℝ) ≤ inner ℝ y (P y))
    (R f : ℝ→EffectiveEnd F) (hR : Continuous R) (hf : Continuous f)
    {a b r B : ℝ} (hab : a≤b) (hr : 0≤r) (hB : 0≤B)
    (hRb : ∀ t∈Icc a b, ‖R t‖≤r) (hFb : ∀ t∈Icc a b, ‖f t‖≤B) :
    ‖effectiveDuhamelKernel right P R f a b‖≤(b-a)*r*B := by
  let G := fun t=>if right then f t*R t*effectiveFlatBackward P b t
    else effectiveFlatBackward P b t*R t*f t
  have hK : Continuous (effectiveFlatBackward P b) :=
    continuous_const.add
      ((((Real.continuous_exp.comp (continuous_id.sub continuous_const)).sub continuous_const)).smul
        continuous_const)
  have hG : Continuous G := by
    cases right
    · exact (hK.mul hR).mul hf
    · exact (hf.mul hR).mul hK
  change ‖-(∫ t in a..b,G t)‖≤_
  rw [norm_neg]
  calc
    _ ≤ ∫ t in a..b,‖G t‖ := norm_integral_le_integral_norm hab
    _ ≤ ∫ _ in a..b,r*B := by
      apply integral_mono_on hab (hG.norm.intervalIntegrable a b) intervalIntegrable_const
      intro t ht
      have hflat := effective_flat_backward_operator_bound P hP hPos ht.2
      cases right
      · exact (norm_mul_le _ _).trans
          (mul_le_mul ((norm_mul_le _ _).trans (by simpa only [one_mul] using
              (mul_le_mul hflat (hRb t ht) (norm_nonneg _) zero_le_one)))
            (hFb t ht) (norm_nonneg _) hr)
      · change ‖f t*R t*effectiveFlatBackward P b t‖≤r*B
        rw [mul_comm r B]
        exact (norm_mul_le _ _).trans (by
          simpa only [mul_one] using
            (mul_le_mul ((norm_mul_le _ _).trans
              (mul_le_mul (hFb t ht) (hRb t ht) (norm_nonneg _) hB))
              hflat (norm_nonneg _) (mul_nonneg hB hr)))
    _ = _ := by rw [intervalIntegral.integral_const]; simp only [smul_eq_mul]; ring

#print axioms effective_duhamel_spectral_step
end
end JSP960.TrueFourCycle
