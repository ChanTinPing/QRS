module

public import TrueFourCycleRestoreCommonCalibrationGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM
open scoped Topology BigOperators Classical
noncomputable section

theorem restore_nominal_capacity_lower (n : ℕ) (hn : 6≤n) :
    (1/256:ℝ)*(n:ℝ)^(3/2:ℝ)≤restoreOrderedCapacity n (restoreNominalCenter n) := by
  apply higher_off_density_capacity_from_lower_window hn
  have hn0 : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  rw [restore_nominal_center_sqrt n (by omega),show (-1/2:ℝ)= -(1/2) by ring,
    Real.rpow_neg hn0.le,←Real.sqrt_eq_rpow]
  have hS : 0<Real.sqrt (2*(n:ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hN : 0<Real.sqrt (n:ℝ) := Real.sqrt_pos.mpr hn0
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
  have hTwo : Real.sqrt (2:ℝ)≤2 := Real.sqrt_le_iff.mpr (by norm_num)
  have hm : Real.sqrt (2:ℝ)*Real.sqrt n≤2*Real.sqrt n :=
    mul_le_mul_of_nonneg_right hTwo hN.le
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at hS
  have hP := inv_anti₀ hS hm
  simpa only [one_div,mul_inv_rev,mul_comm] using hP

theorem restore_probability_or_tends_zero
    (F G : ∀ n,PrefixTrace (lowerCommonSteps n)→Bool)
    (hF : Tendsto (fun n=>prob (restorePrefixLaw n) (F n)) atTop (𝓝 0))
    (hG : Tendsto (fun n=>prob (restorePrefixLaw n) (G n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>F n w || G n w)) atTop (𝓝 0) := by
  have hT := hF.add hG
  rw [zero_add] at hT
  apply squeeze_zero' (Eventually.of_forall fun n=>?_ )
    (Eventually.of_forall fun n=>finite_prob_or_bound (restorePrefixLaw n) (F n) (G n)) hT
  unfold prob
  exact sum_nonneg (fun w hw=>mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw)
    (by unfold bit; split <;> norm_num))

private theorem restore_residual_contradiction (raw center cap x a b e s f : ℝ)
    (hr : raw-center=2*a+2*b-2*e+4*s+f) (hraw : raw<center-cap/120)
    (ht : 16*x≤cap/120) (ha : -x<a) (hb : -x<b) (he : e<x) (hf : -x<f)
    (hs : -x≤s) (hx : 0≤x) : False := by
  linarith

set_option maxHeartbeats 1000000 in
/-- The final **conditional** Lean-facing facade for the restoration
    sector. The long upstream coupling is an actual native coefficient;
    the remaining separately named inputs are the calibration mean and
    deterministic-model two-diagonal extension mean. -/
theorem restore_actual_raw_residual_of_guarded_means
    (ref : ∀ n,RestoreAxisCellFamily n) (C γ : ℝ) (hγ : 0<γ)
    (hCouple : ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
        |restoreActualOneDiagMaskRaw n v M w-ref n v M w| else 0) ≤ 8*(n:ℝ)^(-291/100:ℝ))
    (hCal : ∀ᶠ n : ℕ in atTop,
      mean (restorePrefixLaw n) (fun w=>if restoreCommonGuard n w then
        |restorePackedAxisTotal (ref n) w -
          cycleFold (restoreHomogeneousAxisTrim n (host (physicalCompleteGraph n) w))| else 0)≤
        C*(n:ℝ)^(3/2-γ))
    (hExtra : ∀ᶠ n : ℕ in atTop,
      mean (restorePrefixLaw n) (fun w=>if restoreCommonGuard n w then
        |cycleFold (fun a b c d : Fin n=>if edge b.val d.val∈host (physicalCompleteGraph n) w then
          restoreHomogeneousAxisTerm n (host (physicalCompleteGraph n) w) a b c d else 0)| else 0)≤
        C*(n:ℝ)^(3/2-γ)) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (restoreRawResidualBad n)) atTop (𝓝 0) := by
  let t : ℝ := 1/(256*120*16)
  have ht : 0<t := by norm_num [t]
  let G (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := host (physicalCompleteGraph n) w
  let Z (n : ℕ) := restoreCommonGuard n
  let A (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    cycleFold (restoreOneDiagonalAC n (G n w))-restorePackedAxisTotal (ref n) w
  let B (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    restorePackedAxisTotal (ref n) w-cycleFold (restoreHomogeneousAxisTrim n (G n w))
  let E (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    cycleFold (fun a b c d : Fin n=>if edge b.val d.val∈G n w then
      restoreHomogeneousAxisTerm n (G n w) a b c d else 0)
  let F (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := restoreDoubleDiagonalRaw n (G n w)
  let J (f : ∀ n,PrefixTrace (lowerCommonSteps n)→ℝ)
      (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := decide (t*(n:ℝ)^(3/2:ℝ)≤|f n w|)
  have hA : Tendsto (fun n=>prob (restorePrefixLaw n) (J A n)) atTop (𝓝 0) := by
    apply restore_guarded_normalized_annealed_tail higherOffNativeKeep A
      higher_off_actual_native_keep_negligible t 512 (41/100) ht (by norm_num)
    filter_upwards [hCouple,eventually_ge_atTop (1:ℕ)] with n hc hn
    simpa only [A,G,show (3/2:ℝ)-41/100=109/100 by norm_num] using
      restore_packed_axis_expected_debt n hn (ref n) hc
  have hB := restore_guarded_normalized_annealed_tail Z B restore_actual_common_guard_negligible t C γ ht hγ hCal
  have hE := restore_guarded_normalized_annealed_tail Z E restore_actual_common_guard_negligible t C γ ht hγ hExtra
  have hF : Tendsto (fun n=>prob (restorePrefixLaw n) (J F n)) atTop (𝓝 0) := by
    apply restore_guarded_normalized_annealed_tail higherOffNativeKeep F
      higher_off_actual_native_keep_negligible t 128 (44/100) ht (by norm_num)
    simpa only [F,G,show (3/2:ℝ)-44/100=106/100 by norm_num] using eventually_restore_double_diagonal_mean
  let bad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    (!Z n w) || (J A n w || (J B n w || (J E n w || J F n w)))
  have hAll : Tendsto (fun n=>prob (restorePrefixLaw n) (bad n)) atTop (𝓝 0) :=
    restore_probability_or_tends_zero _ _ restore_actual_common_guard_negligible
      (restore_probability_or_tends_zero _ _ hA
        (restore_probability_or_tends_zero _ _ hB
          (restore_probability_or_tends_zero _ _ hE hF)))
  refine squeeze_zero' (Eventually.of_forall fun n=>?_) ?_ hAll
  · unfold prob
    exact sum_nonneg (fun w hw=>mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [restore_signed_same_guard_deterministic t ht,eventually_ge_atTop (12:ℕ)] with n hSign hn
    apply prob_mono_on
    intro w _ hBad
    cases h : bad n w
    · have hz : Z n w=true := by
        by_contra hh
        have h0 : Z n w=false := Bool.eq_false_iff.mpr hh
        simp [bad,h0] at h
      have hhA : |A n w|<t*(n:ℝ)^(3/2:ℝ) := by
        have := h
        simp only [bad,hz,Bool.not_true,Bool.false_or,Bool.or_eq_false_iff,J,decide_eq_false_iff_not,not_le] at this
        exact this.1
      have hhB : |B n w|<t*(n:ℝ)^(3/2:ℝ) := by
        have := h
        simp only [bad,hz,Bool.not_true,Bool.false_or,Bool.or_eq_false_iff,J,decide_eq_false_iff_not,not_le] at this
        exact this.2.1
      have hhE : |E n w|<t*(n:ℝ)^(3/2:ℝ) := by
        have := h
        simp only [bad,hz,Bool.not_true,Bool.false_or,Bool.or_eq_false_iff,J,decide_eq_false_iff_not,not_le] at this
        exact this.2.2.1
      have hhF : |F n w|<t*(n:ℝ)^(3/2:ℝ) := by
        have := h
        simp only [bad,hz,Bool.not_true,Bool.false_or,Bool.or_eq_false_iff,J,decide_eq_false_iff_not,not_le] at this
        exact this.2.2.2
      have hz' := Bool.and_eq_true_iff.mp hz
      have hPrefix := hz'.1
      simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hPrefix
      have hS := hSign w hPrefix.1 (of_decide_eq_true hz'.2).le
      change |cycleFold (restoreSingleGateActualAxis n (G n w))| ≤ t*(n:ℝ)^(3/2:ℝ) at hS
      have hCap := restore_nominal_capacity_lower n (by omega : 6≤n)
      have hTol : 16*(t*(n:ℝ)^(3/2:ℝ))≤restoreOrderedCapacity n (restoreNominalCenter n)/120 := by
        unfold t
        linarith only [hCap]
      have hr := restore_ordered_residual_exact n w (ref n)
      have hR : restoreOrderedRaw n (G n w)-
        2*restoreDiamondCount (n:=n) (G n w)*restoreHomogeneousDiamondAmplitude (lowerCommonD n) =
        2*A n w+2*B n w-2*E n w+4*cycleFold (restoreSingleGateActualAxis n (G n w))+F n w := hr
      have hRaw := of_decide_eq_true hBad
      change restoreOrderedRaw n (G n w)<
        2*restoreDiamondCount (n:=n) (G n w)*restoreHomogeneousDiamondAmplitude (lowerCommonD n) -
           restoreOrderedCapacity n (restoreNominalCenter n)/120 at hRaw
      obtain ⟨aL,_⟩ := abs_lt.mp hhA
      obtain ⟨bL,_⟩ := abs_lt.mp hhB
      obtain ⟨_,eU⟩ := abs_lt.mp hhE
      obtain ⟨fL,_⟩ := abs_lt.mp hhF
      have ht0 : 0≤t*(n:ℝ)^(3/2:ℝ) := by positivity
      exact False.elim (restore_residual_contradiction _ _ _ _ _ _ _ _ _ hR hRaw hTol aL bL eU fL (abs_le.mp hS).1 ht0)
    · rfl

end
end JSP960.TrueFourCycle
