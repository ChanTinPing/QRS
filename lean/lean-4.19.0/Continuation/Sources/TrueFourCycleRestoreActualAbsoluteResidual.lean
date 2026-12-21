module

public import TrueFourCycleRestoreActualCalibrationRoster
@[expose] public section

/-! Source only. The five literal v5 remainders give a two-sided
arbitrary-tolerance raw estimate with their original common witness. -/
namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Topology Classical BigOperators
noncomputable section

def restoreOrderedDiamondMain (n : ℕ) (G : Graph) : ℝ :=
  2*restoreDiamondCount (n:=n) G*restoreHomogeneousDiamondAmplitude (lowerCommonD n)

theorem restore_actual_raw_absolute_residual_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>decide
      (ε*(n:ℝ)^(3/2:ℝ)≤|restoreOrderedRaw n (host (physicalCompleteGraph n) w)-
        restoreOrderedDiamondMain n (host (physicalCompleteGraph n) w)|))) atTop (𝓝 0) := by
  obtain ⟨ref,href⟩ := restore_same_actual_packed_witness
  have hRef : ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      RestorePackedCellWitness n v M (ref n v M) :=
    href.mono (fun _ h v M=>(h v M).1)
  have hCouple : ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      mean (restorePrefixLaw n) (fun w=>if higherOffNativeKeep n w then
        |restoreActualOneDiagMaskRaw n v M w-ref n v M w| else 0)≤8*(n:ℝ)^(-291/100:ℝ) :=
    href.mono (fun _ h v M=>(h v M).2)
  let G (n : ℕ) : PrefixTrace (lowerCommonSteps n) → Graph := host (physicalCompleteGraph n)
  let Z := restoreCommonGuard
  let A (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    cycleFold (restoreOneDiagonalAC n (G n w))-restorePackedAxisTotal (ref n) w
  let B (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    restorePackedAxisTotal (ref n) w-cycleFold (restoreHomogeneousAxisTrim n (G n w))
  let E (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    cycleFold (fun a b c d : Fin n=>if edge b.val d.val∈G n w then
      restoreHomogeneousAxisTerm n (G n w) a b c d else 0)
  let F (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := restoreDoubleDiagonalRaw n (G n w)
  let t : ℝ := ε/16
  have ht : 0<t := by unfold t; positivity
  let event (f : ∀ n,PrefixTrace (lowerCommonSteps n)→ℝ)
      (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    decide (t*(n:ℝ)^(3/2:ℝ)≤|f n w|)
  have hA : Tendsto (fun n=>prob (restorePrefixLaw n) (event A n)) atTop (𝓝 0) := by
    apply restore_guarded_normalized_annealed_tail higherOffNativeKeep A
      higher_off_actual_native_keep_negligible t 512 (41/100) ht (by norm_num)
    filter_upwards [hCouple,eventually_ge_atTop (1:ℕ)] with n hC hn
    simpa only [A,G,show (3/2:ℝ)-41/100=109/100 by norm_num] using
      restore_packed_axis_expected_debt n hn (ref n) hC
  have hB : Tendsto (fun n=>prob (restorePrefixLaw n) (event B n)) atTop (𝓝 0) :=
    restore_guarded_normalized_annealed_tail Z B restore_actual_common_guard_negligible
      t 3000000000 (nativeC4CutA/4) ht restore_calibration_exponent_window.1
      (restore_actual_calibration_joint_annealed ref hRef)
  have hE : Tendsto (fun n=>prob (restorePrefixLaw n) (event E n)) atTop (𝓝 0) := by
    apply restore_guarded_normalized_annealed_tail Z E restore_actual_common_guard_negligible
      t 1408 (44/100) ht (by norm_num)
    simpa only [Z,E,G,show (3/2:ℝ)-44/100=106/100 by norm_num] using
      eventually_restore_homogeneous_extension_mean
  have hF : Tendsto (fun n=>prob (restorePrefixLaw n) (event F n)) atTop (𝓝 0) := by
    apply restore_guarded_normalized_annealed_tail higherOffNativeKeep F
      higher_off_actual_native_keep_negligible t 128 (44/100) ht (by norm_num)
    simpa only [F,G,show (3/2:ℝ)-44/100=106/100 by norm_num] using
      eventually_restore_double_diagonal_mean
  let union (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    (!Z n w) || (event A n w || (event B n w || (event E n w || event F n w)))
  have hUnion : Tendsto (fun n=>prob (restorePrefixLaw n) (union n)) atTop (𝓝 0) :=
    restore_probability_or_tends_zero _ _ restore_actual_common_guard_negligible
      (restore_probability_or_tends_zero _ _ hA
        (restore_probability_or_tends_zero _ _ hB
          (restore_probability_or_tends_zero _ _ hE hF)))
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hUnion
  · unfold prob
    exact sum_nonneg (fun w hw=>mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [restore_signed_same_guard_deterministic t ht] with n hSign
    apply prob_mono_on
    intro w _ hBad
    by_contra hUnionBad
    have hOff : union n w=false := Bool.eq_false_iff.mpr hUnionBad
    have hGood := hOff
    simp only [union,Bool.or_eq_false_iff,Bool.not_eq_false'] at hGood
    have hz : Z n w=true := hGood.1
    obtain ⟨hA',hB',hE',hF'⟩ := hGood.2
    have ha : |A n w|<t*(n:ℝ)^(3/2:ℝ) := lt_of_not_ge (of_decide_eq_false hA')
    have hb : |B n w|<t*(n:ℝ)^(3/2:ℝ) := lt_of_not_ge (of_decide_eq_false hB')
    have he : |E n w|<t*(n:ℝ)^(3/2:ℝ) := lt_of_not_ge (of_decide_eq_false hE')
    have hf : |F n w|<t*(n:ℝ)^(3/2:ℝ) := lt_of_not_ge (of_decide_eq_false hF')
    obtain ⟨hKeep,hForecast⟩ : higherOffNativeKeep n w = true ∧
        restoreDeepForecastGood n w = true := by
      simpa only [Z, restoreCommonGuard, Bool.and_eq_true] using hz
    simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hKeep
    have hForecastLt :
        |nativePrefixMeanDensity n (G n w) - restoreNominalCenter n| <
          restoreSignedForecastRadius n * restoreNominalCenter n :=
      of_decide_eq_true hForecast
    have hS : |cycleFold (restoreSingleGateActualAxis n (G n w))| ≤ t*(n:ℝ)^(3/2:ℝ) :=
      hSign w hKeep.1 hForecastLt.le
    have hExact : restoreOrderedRaw n (G n w)-restoreOrderedDiamondMain n (G n w) =
        2*A n w+2*B n w-2*E n w+4*cycleFold (restoreSingleGateActualAxis n (G n w))+F n w :=
      restore_ordered_residual_exact n w (ref n)
    have hSize : 0≤t*(n:ℝ)^(3/2:ℝ) := by positivity
    have hTol : 16*(t*(n:ℝ)^(3/2:ℝ))=ε*(n:ℝ)^(3/2:ℝ) := by unfold t; ring
    have hSmall : |restoreOrderedRaw n (G n w)-restoreOrderedDiamondMain n (G n w)|<
        ε*(n:ℝ)^(3/2:ℝ) := by
      have hTerms (a b e s f r : ℝ) (hr : 0 ≤ r) (ha : |a| < r) (hb : |b| < r)
          (he : |e| < r) (hs : |s| ≤ r) (hf : |f| < r) :
          |2*a + 2*b - 2*e + 4*s + f| < 16*r := by
        obtain ⟨haL,haU⟩ := abs_lt.mp ha
        obtain ⟨hbL,hbU⟩ := abs_lt.mp hb
        obtain ⟨heL,heU⟩ := abs_lt.mp he
        obtain ⟨hfL,hfU⟩ := abs_lt.mp hf
        obtain ⟨hsL,hsU⟩ := abs_le.mp hs
        exact abs_lt.mpr ⟨by linarith only [hr,haL,hbL,heU,hfL,hsL],
          by linarith only [hr,haU,hbU,heL,hfU,hsU]⟩
      rw [hExact, ←hTol]
      exact hTerms _ _ _ _ _ _ hSize ha hb he hS hf
    exact (not_le_of_gt hSmall) (of_decide_eq_true hBad)

#print axioms restore_actual_raw_absolute_residual_tail
end
end JSP960.TrueFourCycle