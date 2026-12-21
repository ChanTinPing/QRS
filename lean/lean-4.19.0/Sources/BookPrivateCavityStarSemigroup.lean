module

public import BookJointSurvivalCavityODE
public import Mathlib.Analysis.SpecialFunctions.Exponential
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set NormedSpace
open JSP960.BookJointSurvival

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 1000000 in
/-- Rectangular incidence reduction, valid without inverting either star map. -/
theorem star_exp_action (U : F →L[ℝ] E) (V : E →L[ℝ] F) (t : ℝ) (x : E) :
    (exp ((-t) • U.comp V)) x =
      x - U (∫ s in (0 : ℝ)..t, (exp ((-s) • V.comp U)) (V x)) := by
  let M := V.comp U
  let R := U.comp V
  let f : ℝ → F := fun s => (exp (s • (-M))) (V x)
  let y : ℝ → E := fun s => x - U (∫ z in (0:ℝ)..s, f z)
  let +nondep : NormedAlgebra ℚ (F →L[ℝ] F) := NormedAlgebra.restrictScalars ℚ ℝ _
  have cF : Continuous f := (exp_continuous.comp (by fun_prop)).clm_apply continuous_const
  have hy (s : ℝ) : HasDerivAt y ((-R) (y s) + 0) s := by
    have hf (v : ℝ) : HasDerivAt f (-(M (f v))) v := by
      have hd :=
        (hasDerivAt_exp_smul_const' (-M) v).clm_apply (hasDerivAt_const v (V x))
      simp only [map_zero, add_zero] at hd
      exact hd
    have hInt : IntervalIntegrable (fun v => -(M (f v))) volume 0 s :=
      ((M.continuous.comp cF).neg).intervalIntegrable 0 s
    have hMd := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hf v) hInt
    have h0 : f 0 = V x := by simp [f,one_apply_eq_self]
    rw [h0] at hMd
    have hint : (∫ z in (0 : ℝ)..s, -M (f z)) = -(M (∫ z in (0 : ℝ)..s, f z)) := by
      rw [intervalIntegral.integral_neg, M.intervalIntegral_comp_comm (cF.intervalIntegrable 0 s)]
    rw [hint] at hMd
    have hfInt := intervalIntegral.integral_hasDerivAt_right (cF.intervalIntegrable 0 s)
      cF.aestronglyMeasurable.stronglyMeasurableAtFilter cF.continuousAt
    convert (U.hasFDerivAt.comp_hasDerivAt s hfInt).const_sub x using 1 <;> try rfl
    have hfeq : f s = V x - M (∫ z in (0:ℝ)..s, f z) := by
      simpa [sub_eq_add_neg,add_comm] using (sub_eq_iff_eq_add.mp hMd.symm)
    rw [hfeq]
    simp [R, M, y, sub_eq_add_neg, add_comm]
  have hz := vector_duhamel_identity (-R) y (fun _ => 0) t
    (fun s _ => hy s) (by simp)
  have hy0 : y 0 = x := by simp [y]
  rw [hy0] at hz
  simpa [y, f, R, M, smul_neg, ContinuousLinearMap.map_zero] using hz.symm

theorem star_exp_norm_le (U : F →L[ℝ] E) (V : E →L[ℝ] F) {t : ℝ} (ht : 0 ≤ t)
    (hV : ∀ s ∈ Icc 0 t, ‖exp ((-s) • V.comp U)‖ ≤ 1) :
    ‖exp ((-t) • U.comp V)‖ ≤ 1 + ‖U‖ * ‖V‖ * t := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  rw [star_exp_action]
  have hInt : ‖∫ s in (0:ℝ)..t, (exp ((-s) • V.comp U)) (V x)‖ ≤ t * ‖V x‖ := by
    have hb (s : ℝ) (hs : s ∈ uIcc 0 t) :
        ‖(exp ((-s) • V.comp U)) (V x)‖ ≤ ‖V x‖ := by
      rw [uIcc_of_le ht] at hs
      exact ((exp ((-s) • V.comp U)).le_opNorm (V x)).trans
        (by simpa using mul_le_mul_of_nonneg_right (hV s hs) (norm_nonneg (V x)))
    simpa [sub_zero,abs_of_nonneg ht,mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const (fun s hs => hb s (uIoc_subset_uIcc hs))
  calc
    _ ≤ ‖x‖ + ‖U (∫ s in (0:ℝ)..t, (exp ((-s) • V.comp U)) (V x))‖ := norm_sub_le _ _
    _ ≤ ‖x‖ + ‖U‖ * (t * ‖V x‖) :=
      add_le_add_right ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left hInt (norm_nonneg U))) _
    _ ≤ (1+ ‖U‖ * ‖V‖ * t) * ‖x‖ := by
      calc
        _ ≤ ‖x‖ + ‖U‖ * (t * (‖V‖ * ‖x‖)) :=
          add_le_add_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (V.le_opNorm x) ht) (norm_nonneg U)) _
        _ = _ := by ring


theorem bath_exp_norm_le {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (x : A) :
    ‖exp x‖ ≤ Real.exp ‖x‖ := by
  rw [← (exp_series_hasSum_exp' (𝕂 := ℝ) x).tsum_eq, Real.exp_eq_exp_ℝ,
    ← (exp_series_hasSum_exp' (𝕂 := ℝ) ‖x‖).tsum_eq]
  refine (norm_tsum_le_tsum_norm (norm_expSeries_summable' (𝕂 := ℝ) x)).trans ?_
  apply Summable.tsum_le_tsum _ (norm_expSeries_summable' (𝕂 := ℝ) x)
    (expSeries_summable' (𝕂 := ℝ) ‖x‖)
  intro n
  rw [norm_smul, Real.norm_of_nonneg (by positivity), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le x n) (by positivity)

theorem shifted_contraction {A : Type*} [NormedRing A] [NormOneClass A]
    [NormedAlgebra ℝ A] [CompleteSpace A] (W : A) (hW : ‖W‖ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) : ‖exp ((-s) • (1+W))‖ ≤ 1 := by
  let +nondep : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℝ _
  rw [smul_add, exp_add_of_commute ((Commute.one_left W).smul_left _ |>.smul_right _)]
  have hE : exp ((-s) • (1 : A)) = Real.exp (-s) • (1 : A) := by
    rw [← Algebra.algebraMap_eq_smul_one, ← algebraMap_exp_comm, ← Real.exp_eq_exp_ℝ,
      Algebra.algebraMap_eq_smul_one]
  rw [hE, smul_mul_assoc, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have h : ‖exp ((-s) • W)‖ ≤ Real.exp s := by
    refine (bath_exp_norm_le _).trans (Real.exp_le_exp.mpr ?_)
    rw [norm_smul, norm_neg, Real.norm_of_nonneg hs]
    simpa using mul_le_mul_of_nonneg_left hW hs
  calc
    _ ≤ Real.exp (-s) * Real.exp s := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]

theorem star_exp_norm_markov [Nontrivial F] (U : F →L[ℝ] E) (V : E →L[ℝ] F)
    (W : F →L[ℝ] F) (hM : V.comp U = 1 + W) (hW : ‖W‖ ≤ 1)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖exp ((-s) • U.comp V)‖ ≤ 1 + ‖U‖ * ‖V‖ * s := by
  apply star_exp_norm_le U V hs
  intro t ht
  rw [hM]
  exact shifted_contraction W hW ht.1

end JSP960.BookPrivateCavity

