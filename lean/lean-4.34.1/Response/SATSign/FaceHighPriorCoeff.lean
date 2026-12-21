module

public import Response.SATSign.FaceHighAverage
@[expose] public section

namespace Response.SATSign
open MeasureTheory Set Finset Filter
open Response.ER (UnitInterval Law)
open Response.SAT

theorem highCommonK_le_one (a b : UnitInterval) : highCommonK a b≤1 := by
  have hab : a.val*b.val≤W a.val b.val := by
    have h := mul_le_of_le_one_right a.property.1 b.property.2
    have h' : a.val≤W a.val b.val := by rw [balance]; exact le_add_of_nonneg_right (fires _ _).property.1
    exact h.trans h'
  unfold highCommonK
  rcases (alive a b).property.1.eq_or_lt with h | h
  · change 0=W a.val b.val at h
    simp [← h]
  · exact (div_le_one h).2 hab

theorem highCommonV_le_one (a b : UnitInterval) : highCommonV a b≤1 := by
  by_cases h : b.val=0
  · unfold highCommonV W
    simp only [h,sub_zero,mul_one,add_zero,mul_zero]
    exact div_self_le_one _
  · exact (highCommonV_lt_one a b (lt_of_le_of_ne b.property.1 (Ne.symm h))).le

theorem highCommonK_meas : Measurable (fun u : Input=>highCommonK u.1 u.2) := by
  unfold highCommonK W
  fun_prop

theorem highCommonV_meas : Measurable (fun u : Input=>highCommonV u.1 u.2) := by
  unfold highCommonV W
  fun_prop

/-- The actual prior-by-prior row; it is not any sampled or bracketed
arm approximation. -/
noncomputable def highPriorCoefficient (P Q : Law) (t : ℕ) : ℝ :=
  ∫ u:Input,highCommonK u.1 u.2*highCommonV u.1 u.2^t ∂independent P Q

theorem highPriorCoefficient_nonneg (P Q : Law) (t : ℕ) : 0≤highPriorCoefficient P Q t :=
  integral_nonneg fun u=>mul_nonneg (highCommonK_nonneg u.1 u.2) (pow_nonneg (highCommonV_nonneg u.1 u.2) _)

private theorem highPriorIntegrable (P Q : Law) (t : ℕ) :
    Integrable (fun u:Input=>highCommonK u.1 u.2*highCommonV u.1 u.2^t) (independent P Q) :=
  Integrable.of_bound (highCommonK_meas.mul (highCommonV_meas.pow_const _)).aestronglyMeasurable 1
    (Eventually.of_forall fun u=>by
      rw [Real.norm_eq_abs,abs_of_nonneg
        (mul_nonneg (highCommonK_nonneg u.1 u.2) (pow_nonneg (highCommonV_nonneg u.1 u.2) _))]
      exact (mul_le_of_le_one_right (highCommonK_nonneg u.1 u.2)
        (pow_le_one₀ (highCommonV_nonneg u.1 u.2) (highCommonV_le_one u.1 u.2))).trans (highCommonK_le_one _ _))

theorem highAverageOpp_insert_meas (Q : Law) :
    Measurable (highBlueReply (highAverageOpp Q)) :=
  ((highAverageOpp_meas Q).comp mult_cont.measurable).sub
    ((highAverageOpp_meas Q).comp measurable_fst)

theorem highAverageOpp_insert_bdd (Q : Law) (u : Input) :
    ‖highBlueReply (highAverageOpp Q) u‖≤1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (highBlueReply_nonneg (highAverageOpp_antitone Q) u)]
  unfold highBlueReply
  exact (sub_le_self _ (highAverageOpp_nonneg Q u.1)).trans (highAverageOpp_le_one Q _)

theorem highAverageOpp_coeffBound (P Q : Law) (s : UnitInterval) (T : ℕ) :
    (∑ t∈range T,highPriorCoefficient P Q (t+1)*(1-s.val)^(t+1))≤
      ∫ a,a.val*highBlueReply (highAverageOpp Q) (a,s) ∂P.toMeasure := by
  let f (u : Input) := u.1.val*highBlueReply (highOppRead u.2) (u.1,s)
  have hc : Measurable (fun u:Input=>(mult u.1 s,u.2)) :=
    (mult_cont.measurable.comp (measurable_fst.prodMk measurable_const)).prodMk measurable_snd
  have hF : Measurable f := (measurable_subtypeVal.comp measurable_fst).mul
    ((highOppJoint_meas.comp hc).sub highOppJoint_meas)
  have hf (u : Input) : ‖f u‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg u.1.property.1
      (highBlueReply_nonneg (highOppRead_antitone u.2) (u.1,s)))]
    exact (mul_le_of_le_one_right u.1.property.1
      ((sub_le_self _ (highOppRead_nonneg u.2 u.1)).trans (highOppRead_le_one u.2 _))).trans u.1.property.2
  have hI : Integrable f (independent P Q) :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (Eventually.of_forall hf)
  have hFub : (∫ u,f u ∂independent P Q)=
      ∫ a,a.val*highBlueReply (highAverageOpp Q) (a,s) ∂P.toMeasure := by
    rw [independent,integral_prod _ hI]
    apply integral_congr_ae
    filter_upwards [] with a
    change (∫ b, a.val*highBlueReply (highOppRead b) (a,s) ∂Q.toMeasure)=_
    rw [integral_const_mul,highAverageOpp_reply]
  let F (t : ℕ) (u : Input) := (1-s.val)^(t+1)*(highCommonK u.1 u.2*highCommonV u.1 u.2^(t+1))
  have hFI (t : ℕ) : Integrable (F t) (independent P Q) := (highPriorIntegrable P Q (t+1)).const_mul _
  have hC : (∑ t∈range T,highPriorCoefficient P Q (t+1)*(1-s.val)^(t+1))=
      ∫ u, (∑ t∈range T,F t u) ∂independent P Q := by
    rw [integral_finsetSum _ (fun t _=>hFI t)]
    simp only [F,integral_const_mul,highPriorCoefficient,mul_comm]
  rw [hC,← hFub]
  refine integral_mono (integrable_finsetSum _ (fun t _=>hFI t)) hI fun u=>?_
  have he : (∑ t∈range T,F t u)=
      highCommonK u.1 u.2*(∑ t∈range T,((1-s.val)*highCommonV u.1 u.2)^(t+1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _=>?_
    unfold F
    rw [mul_pow]
    ring
  rw [he]
  by_cases hb : u.2.val=0
  · simp [f,highCommonK,highBlueReply,highOppRead,hb]
  · exact highOppRead_coefficient u.1 u.2 s (lt_of_le_of_ne u.2.property.1 (Ne.symm hb)) T

end Response.SATSign
