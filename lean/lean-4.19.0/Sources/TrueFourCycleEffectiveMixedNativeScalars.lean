module

public import TrueFourCycleEffectiveMixedPositiveTermOrientation
public import TrueFourCycleEffectiveOccupiedClosedRepeatScale
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Set Filter Asymptotics
open scoped Topology
noncomputable section

theorem effective_negated_word_abs {I : Type*} [Fintype I] [DecidableEq I]
    (F : ℝ → EffectiveEucEnd I) (ts : List ℝ) (i j : I) :
    |(ts.map (fun t => effectiveOperatorMatrix (-F t))).prod i j| =
      |(ts.map (fun t => effectiveOperatorMatrix (F t))).prod i j| := by
  have h : (ts.map (fun t => effectiveOperatorMatrix (-F t))).prod =
      (-1 : ℝ)^ts.length • (ts.map (fun t => effectiveOperatorMatrix (F t))).prod := by
    induction ts with
    | nil => simp
    | cons t ts ih =>
      rw [List.map_cons,List.prod_cons,ih]
      simp only [List.map_cons, List.prod_cons, List.length_cons,
        effective_operator_matrix_negate, Matrix.mul_smul, neg_mul, pow_succ]
      rw [mul_smul, neg_one_smul, smul_neg]
  rw [h, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]

theorem effective_mixed_log_span_correction {η : ℝ} (hη : 0<η) :
    ∀ᶠ N : ℕ in atTop, ∀ U V : ℝ, U≤Real.log N → V≤Real.log N →
      (1+(N:ℝ)^(-η)-1)*(U+V)≤Real.log 2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hη).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ=>(Real.log x)^2*x^(-η)) atTop (𝓝 0) := by
    refine h.congr' ((eventually_ge_atTop (0:ℝ)).mono fun x hx=>?_ )
    dsimp only
    simp only [Real.rpow_neg hx,div_eq_mul_inv]
    exact congrArg (fun y : ℝ=>y*(x^η)⁻¹) (Real.rpow_natCast _ 2)
  have hN := h2.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hN4 : ∀ᶠ N : ℕ in atTop, (Real.exp 2 : ℝ) ≤ N :=
    tendsto_natCast_atTop_atTop (R:=ℝ) (eventually_ge_atTop (Real.exp 2))
  filter_upwards [hN (Iic_mem_nhds (Real.log_pos (by norm_num : (1:ℝ)<2))),hN4]
    with N hB hN U V hU hV
  have hN0 : (0:ℝ)<N := (Real.exp_pos _).trans_le hN
  have hL : 2≤Real.log N := by
    have hh := Real.strictMonoOn_log.monotoneOn (Real.exp_pos 2) hN0 hN
    simpa only [Real.log_exp] using hh
  have hL' : U+V≤(Real.log N)^2 := by nlinarith [mul_nonneg (by linarith : 0≤Real.log N) (sub_nonneg.mpr hL)]
  have hη0 := Real.rpow_nonneg hN0.le (-η)
  change (Real.log N)^2 * (N:ℝ)^(-η) ≤ Real.log 2 at hB
  simp only [add_sub_cancel_left]
  exact (mul_le_mul_of_nonneg_left hL' hη0).trans (by simpa only [mul_comm] using hB)

#print axioms effective_mixed_log_span_correction
end
end JSP960.TrueFourCycle

