module

public import SATTaggedRational
@[expose] public section

noncomputable section
namespace Response.SATSign.Tagged
open MeasureTheory Set Filter
open Response.SAT
open Response.ER (UnitInterval Law)

theorem opp_cont (b : UnitInterval) : Continuous (highOppRead b) := by
  unfold highOppRead
  by_cases hb : b.val = 0
  · simp only [hb,zero_div]
    exact continuous_const
  have hb' := lt_of_le_of_ne b.property.1 (Ne.symm hb)
  exact continuous_const.div (continuous_const.add (continuous_subtypeVal.mul continuous_const))
    (fun a => (add_pos_of_pos_of_nonneg hb'
      (mul_nonneg a.property.1 (sub_nonneg.2 b.property.2))).ne')

theorem avg_cont (Q : Law) : Continuous (highAverageOpp Q) := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  refine tendsto_integral_filter_of_dominated_convergence
    (F:=fun x b => highOppRead b x) (μ:=Q.toMeasure) (f:=fun b => highOppRead b a)
    (fun _ => (1:ℝ)) (Eventually.of_forall fun x => (highOppRight_int Q x).aestronglyMeasurable)
    (Eventually.of_forall fun x => Eventually.of_forall fun b => ?_) (integrable_const _)
    (Eventually.of_forall fun b => (opp_cont b).continuousAt)
  rw [Real.norm_eq_abs,abs_of_nonneg (highOppRead_nonneg b x)]
  exact highOppRead_le_one _ _

theorem avg_second {B : ℝ → ℝ} (HB : Majorant B) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ B t)
    (hm : AntitoneOn B (Icc (0:ℝ) 1)) {Q : Law}
    (hi : Integrable (fun b => B b.val) Q.toMeasure) {K : ℝ}
    (hK : (∫ b, B b.val ∂Q.toMeasure) ≤ K) (x y z : UnitInterval) :
    highAverageOpp Q (mult (mult x y) z) - highAverageOpp Q (mult x y) -
      (highAverageOpp Q (mult x z) - highAverageOpp Q x) ≤ K*(1-z.val)*(1-y.val) := by
  have h := integral_mono
    ((highOppRight_reply_int Q (mult x y) z).sub (highOppRight_reply_int Q x z))
    ((hi.mul_const (1-z.val)).mul_const (1-y.val)) (fun b => mark_second HB hn hm b x y z)
  simp only [Pi.sub_apply] at h
  rw [integral_sub (highOppRight_reply_int Q (mult x y) z) (highOppRight_reply_int Q x z),
    ← highAverageOpp_reply,← highAverageOpp_reply,integral_mul_const,integral_mul_const] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK
    (sub_nonneg.2 z.property.2)) (sub_nonneg.2 y.property.2))

#print axioms avg_second
end Response.SATSign.Tagged
