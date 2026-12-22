module

public import TrueFourCycleRestoreDiamondMoment
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Filter Set JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess
open scoped BigOperators Topology Classical
noncomputable section

def restoreDiamondNorm (n : ℕ) : ℝ := (n:ℝ)^4*(t4CutP n)^5

def restoreDiamondM2 (n : ℕ) (a : ℝ) : ℝ :=
  finiteWeightedMean (restoreOutcomeWeight (restorePrefixLaw n))
    (fun w => (restoreGuardedDiamondCount n a w.val / restoreDiamondNorm n - 1)^2)

/-- The finite-support sum is exactly the prefix-law mean of the squared error. -/
theorem restore_diamond_m2_eq_prefix_mean (n : ℕ) (a : ℝ) :
    restoreDiamondM2 n a =
      mean (restorePrefixLaw n) (fun w =>
        (restoreGuardedDiamondCount n a w / restoreDiamondNorm n - 1)^2) := by
  unfold restoreDiamondM2 finiteWeightedMean mean
  let Q := restorePrefixLaw n
  let f := fun w => (restoreGuardedDiamondCount n a w / restoreDiamondNorm n - 1)^2
  change (∑ x : Q.outcomes, Q.weight x.val * f x.val) = ∑ w ∈ Q.outcomes, Q.weight w * f w
  rw [univ_eq_attach, sum_attach Q.outcomes (fun w => Q.weight w * f w)]

theorem restore_diamond_m2_nonneg (n : ℕ) (a : ℝ) : 0≤restoreDiamondM2 n a := by
  unfold restoreDiamondM2 finiteWeightedMean
  exact sum_nonneg (fun w _ =>
    mul_nonneg ((restorePrefixLaw n).weight_nonneg w.val w.property) (sq_nonneg _))

theorem restore_diamond_reciprocal_bound (n : ℕ) (hn : 12≤n) :
    0≤((n:ℝ)*t4CutP n)⁻¹ ∧ ((n:ℝ)*t4CutP n)⁻¹≤(n:ℝ)^(-1/2:ℝ) := by
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hr : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  have hh := mul_le_mul_of_nonneg_left (restore_cut_fraction_bounds n hn).1 hn0.le
  have hEq : (n:ℝ)*(1/Real.sqrt (n:ℝ)) = Real.sqrt (n:ℝ) := by
    have hs := Real.sq_sqrt hn0.le
    field_simp [hr.ne']
    exact hs.symm
  rw [hEq] at hh
  refine ⟨inv_nonneg.mpr (hr.le.trans hh),?_⟩
  rw [show (-1/2:ℝ)=-(1/2) by ring,Real.rpow_neg hn0.le,←Real.sqrt_eq_rpow]
  exact inv_anti₀ hr hh

theorem restore_diamond_m2_tendsto {a : ℝ} (ha : 0<a) (haΓ : a<canonicalBFLGamma) :
    Tendsto (fun n=>restoreDiamondM2 n a) atTop (𝓝 0) := by
  classical
  let : Fintype RestoreDiamondOverlap := Fintype.ofFinite _
  let C : ℝ := Fintype.card RestoreDiamondOverlap
  have hInv : Tendsto (fun n:ℕ=>(n:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hRoot : Tendsto (fun n : ℕ=>(n:ℝ)^(-1/2:ℝ)) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
    simpa only [Function.comp_def,neg_div] using h
  have hRest : Tendsto (fun n : ℕ=>32/(n:ℝ)+C*2*(n:ℝ)^(-1/2:ℝ)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero,add_zero] using
      (hInv.const_mul (32:ℝ)).add (hRoot.const_mul (C*2))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let z := min 1 (ε/12)
  have hz0 : 0<z := lt_min (by norm_num) (by positivity)
  have hz1 : z≤1 := min_le_left _ _
  have hze : z≤ε/12 := min_le_right _ _
  filter_upwards [restore_actual_prefix_lower_five ha haΓ z hz0,
    restore_actual_prefix_upper_fixed ha z hz0 10,eventually_ge_atTop (12:ℕ),
    hRest.eventually (Iio_mem_nhds (show (0:ℝ)<ε/2 by positivity))] with n hLo hHi hn hR
  have hB := restore_diamond_m2_from_guarded_spread n a hn z hz0.le hz1 hHi hLo
  have hC : 0≤C := by unfold C; positivity
  have hh := mul_le_mul_of_nonneg_left (restore_diamond_reciprocal_bound n hn).2
    (mul_nonneg hC (by norm_num : (0:ℝ)≤2))
  change 32/(n:ℝ)+C*2*(n:ℝ)^(-1/2:ℝ)<ε/2 at hR
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (restore_diamond_m2_nonneg n a)]
  change restoreDiamondM2 n a≤3*z+32/(n:ℝ)+C*2/((n:ℝ)*t4CutP n) at hB
  rw [div_eq_mul_inv (C*2)] at hB
  linarith only [hB,hh,hR,hze,hε]

theorem restore_prefix_good_guard_tail {a : ℝ} (ha : 0<a) (haΓ : a<canonicalBFLGamma) :
    ∀ᶠ n : ℕ in atTop,
      prob (restorePrefixLaw n) (fun w=>
        !decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) w)) ≤
        5*(n:ℝ)^(-2:ℝ) := by
  filter_upwards [t4_actual_good_pass ha haΓ 2 (by norm_num)] with n hPass
  let G (w : PrefixTrace (lowerCommonSteps n)) :=
    decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) w)
  have he : restoreGuardedSeed n a ∅=G := by
    funext w
    simp [restoreGuardedSeed,bareSeed,G]
  have hOne := restore_guarded_seed_exact n a ∅
  rw [he] at hOne
  have hComp := actual_gate_probability_complement (restorePrefixLaw n) G
  change prob (restorePrefixLaw n) (fun w=> !G w) ≤ _
  linarith only [hComp,hOne,hPass]

set_option maxHeartbeats 650000 in
/-- Whole true accepted-prefix diamond census, with no post-cut triangle-free assumption.
    The one prescribed chord is counted over all ordered distinct rims. -/
theorem restore_actual_prefix_diamond_whp {a : ℝ} (ha : 0<a) (haΓ : a<canonicalBFLGamma)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>decide
      (ε≤|restoreDiamondCount (n:=n) (host (physicalCompleteGraph n) w)/restoreDiamondNorm n-1|)))
      atTop (𝓝 0) := by
  classical
  let good (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    decide (traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) w)
  let bad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    decide (ε≤|restoreDiamondCount (n:=n) (host (physicalCompleteGraph n) w)/restoreDiamondNorm n-1|)
  have hUp : Tendsto (fun n : ℕ=>5*(n:ℝ)^(-2:ℝ)+(ε^2)⁻¹*restoreDiamondM2 n a) atTop (𝓝 0) := by
    have h1 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<2 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (5:ℝ)
    have h2 := (restore_diamond_m2_tendsto ha haΓ).const_mul (ε^2)⁻¹
    simpa only [Function.comp_apply,mul_zero,add_zero] using h1.add h2
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
  · exact Eventually.of_forall (fun n=>by
      rw [← restore_weightedTest_on_support_eq_prob]
      unfold weightedTest
      exact sum_nonneg (fun w _ => by
        split
        · exact (restorePrefixLaw n).weight_nonneg w.val w.property
        · exact le_rfl))
  · filter_upwards [restore_prefix_good_guard_tail ha haΓ] with n hG
    change prob (restorePrefixLaw n) (bad n)≤_
    suffices hMain : prob (restorePrefixLaw n) (bad n)≤
        prob (restorePrefixLaw n) (fun w=> !good n w)+(ε^2)⁻¹*restoreDiamondM2 n a from
      hMain.trans (add_le_add_left hG _)
    rw [← restore_weightedTest_on_support_eq_prob, ← restore_weightedTest_on_support_eq_prob]
    unfold weightedTest restoreDiamondM2 finiteWeightedMean
    rw [mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro x _
    let w := x.val
    let W := restoreOutcomeWeight (restorePrefixLaw n) x
    let t := restoreGuardedDiamondCount n a w / restoreDiamondNorm n - 1
    change (if bad n w then W else 0) ≤ (if !good n w then W else 0) + (ε^2)⁻¹*(W*t^2)
    have hW : 0≤W := (restorePrefixLaw n).weight_nonneg w x.property
    have hSq : 0≤(ε^2)⁻¹*(W*t^2) := by positivity
    by_cases hb : bad n w=true
    · rw [ite_eq_left hb]
      by_cases hg : traceGood (t4ActualGood n a) 0 (physicalCompleteGraph n) w
      · have hg' : ¬(!good n w)=true := by simp [good,hg]
        rw [ite_eq_right hg',zero_add]
        change decide (ε≤|restoreDiamondCount (n:=n) (host (physicalCompleteGraph n) w)/
          restoreDiamondNorm n-1|)=true at hb
        have h := of_decide_eq_true hb
        rw [←restore_diamond_guarded_exact n a w hg] at h
        have hs := pow_le_pow_left₀ hε.le (show ε≤|t| from h) 2
        rw [sq_abs] at hs
        have hPos : 0<ε^2 := sq_pos_of_pos hε
        calc
          W = (ε^2)⁻¹*(W*ε^2) := by field_simp [hPos.ne']
          _ ≤ (ε^2)⁻¹*(W*t^2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hW) (inv_nonneg.mpr hPos.le)
      · have hg' : (!good n w)=true := by simp only [good,hg,decide_false,Bool.not_false]
        rw [ite_eq_left hg']
        exact le_add_of_nonneg_right hSq
    · rw [ite_eq_right hb]
      exact add_nonneg (by split; exact hW; exact le_rfl) hSq

end
end JSP960.TrueFourCycle
