module

public import Response.SATSign.FaceHighActualRow
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

noncomputable def highAverageOpp (Q : Law) (a : UnitInterval) : ℝ :=
  ∫ b,highOppRead b a ∂Q.toMeasure

theorem highOppJoint_meas : Measurable (fun u : Input=>highOppRead u.2 u.1) := by
  unfold highOppRead
  fun_prop

theorem highAverageOpp_meas (Q : Law) : Measurable (highAverageOpp Q) :=
  highOppJoint_meas.stronglyMeasurable.integral_prod_right'.measurable

theorem highAverageOpp_nonneg (Q : Law) (a : UnitInterval) : 0≤highAverageOpp Q a :=
  integral_nonneg fun b=>highOppRead_nonneg b a

theorem highOppRight_int (Q : Law) (a : UnitInterval) :
    Integrable (fun b=>highOppRead b a) Q.toMeasure :=
  Integrable.of_bound (highOppJoint_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable 1
    (Eventually.of_forall fun b=>by rw [Real.norm_eq_abs,abs_of_nonneg (highOppRead_nonneg b a)]; exact highOppRead_le_one b a)

theorem highAverageOpp_le_one (Q : Law) (a : UnitInterval) : highAverageOpp Q a≤1 := by
  have H := integral_mono (highOppRight_int Q a) (integrable_const 1) (fun b=>highOppRead_le_one b a)
  simpa only [highAverageOpp,integral_const,probReal_univ,one_smul] using (show (∫ b,highOppRead b a ∂Q.toMeasure)≤∫ b, (1:ℝ) ∂Q.toMeasure from H)

theorem highAverageOpp_antitone (Q : Law) : Antitone (highAverageOpp Q) := by
  intro a a' hA
  exact integral_mono (highOppRight_int Q a') (highOppRight_int Q a) fun b=>highOppRead_antitone b hA

theorem highAverageOpp_bdd (Q : Law) (a : UnitInterval) : ‖highAverageOpp Q a‖≤1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (highAverageOpp_nonneg Q a)]
  exact highAverageOpp_le_one Q a

theorem highAverageOpp_reply (Q : Law) (a s : UnitInterval) :
    highBlueReply (highAverageOpp Q) (a,s)=∫ b,highBlueReply (highOppRead b) (a,s) ∂Q.toMeasure := by
  simpa only [highBlueReply,highAverageOpp] using
    (integral_sub (highOppRight_int Q (mult a s)) (highOppRight_int Q a)).symm

theorem highOppRight_reply_int (Q : Law) (a s : UnitInterval) :
    Integrable (fun b=>highBlueReply (highOppRead b) (a,s)) Q.toMeasure :=
  (highOppRight_int Q (mult a s)).sub (highOppRight_int Q a)

theorem highAverageOpp_omittedCost (Q : Law) (x y z : UnitInterval) (hy : 0<y.val) :
    highBlueReply (highAverageOpp Q) (mult x y,z) ≤ invValue y*highBlueReply (highAverageOpp Q) (x,z) := by
  rw [highAverageOpp_reply,highAverageOpp_reply,← integral_const_mul]
  exact integral_mono (highOppRight_reply_int Q (mult x y) z)
    ((highOppRight_reply_int Q x z).const_mul _) fun b=>highOppRead_omittedCost b x y z hy

end Response.SATSign
