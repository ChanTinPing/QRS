module

public import TrueFourCycleRestoreHomogeneousExtensionPoint
public import TrueFourCycleRestoreCommonCalibrationGuard
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset MeasureTheory Set
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.PrefixExpectation
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM
open scoped Topology Classical BigOperators
noncomputable section

def restoreHomogeneousExtCell (n : ℕ) (v : HigherOffTuple n) (M : Finset (Fin 6))
    (w : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  let G := host (physicalCompleteGraph n) w
  if distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
      M=higherOffNativeCell G v ∧ 1∈M ∧ 4∈M then
    restoreHomogeneousAxisTerm n G
      v.1 v.2.1 v.2.2.1 v.2.2.2
  else 0

set_option maxHeartbeats 850000 in
/-- The homogeneous-score extension into both-diagonal cells pays six powers even with absent rim
    bits. No additional random event is used. -/
theorem eventually_restore_homogeneous_ext_cell :
    ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      mean (restorePrefixLaw n) (fun w=>if restoreCommonGuard n w then
        |restoreHomogeneousExtCell n v M w| else 0) ≤ 22*(n:ℝ)^(-294/100:ℝ) := by
  filter_upwards [eventually_restore_common_guarded_seed_spread,eventually_higher_off_native_pad,
    eventually_restore_nominal_center_local_calibration,eventually_restore_cut_fraction_le_half,
    native_terminal_integer_bounds,
    eventually_higher_off_native_density_and_capacity,eventually_ge_atTop (12:ℕ)] with n hP hPad hbCal hp hNums hD hn
  intro v M
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let J := lowerCommonSteps n
  let Λ := restorePrefixLaw n
  let F := M.image (higherOffSixEdges v)
  let r := F.card
  let m := (Finset.univ\higherOffCellLive v F).card
  let p := higherOffNativePad n
  let q := (n:ℝ)^(-49/100:ℝ)
  let seed : PrefixTrace J→Bool := bareSeed (host g)
    (fun w=>decide (traceGood (nativeC4Strong n) 0 g w)) F
  have hr : r≤6 := Finset.card_image_le.trans (by simpa using Finset.card_le_univ M)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hn0 : (0:ℝ)<n := by linarith
  have hq : 0≤q := Real.rpow_nonneg hn0.le _
  have hq1 : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  by_cases hV : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧ 1∈M ∧ 4∈M
  · have hA : higherOffSixEdges v 1∈F := Finset.mem_image.mpr ⟨1,hV.2.1,rfl⟩
    have hB : higherOffSixEdges v 4∈F := Finset.mem_image.mpr ⟨4,hV.2.2,rfl⟩
    have h6 : 6≤r+m := restore_both_diagonal_six_power v F hV.1 hA hB
    have hBound : mean Λ (fun w=>if restoreCommonGuard n w then
        |restoreHomogeneousExtCell n v M w| else 0) ≤ (22*q^m)*prob Λ seed := by
      unfold mean prob
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w hw=>?_ 
      rw [show ∀ x y : ℝ,(22*q^m)*(x*y)=x*((22*q^m)*y) by intros; ring]
      apply mul_le_mul_of_nonneg_left _ (Λ.weight_nonneg w hw)
      dsimp only
      have hPay : 0 ≤ (22 * q^m) * bit (seed w) :=
        mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hq _))
          (by unfold bit; split <;> norm_num)
      by_cases hKeep : restoreCommonGuard n w=true
      · let G := host g w
        have hCan : Canonical G := by
          apply actual_accepted_prefix_host_canonical
          intro e he
          exact (completeInitial_mem n e.1 e.2).mp he |>.1
        have hKeep' : higherOffNativeKeep n w = true := by
          have hBoth : higherOffNativeKeep n w = true ∧ restoreDeepForecastGood n w = true := by
            simpa only [restoreCommonGuard, Bool.and_eq_true] using hKeep
          exact hBoth.1
        simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hKeep'
        rw [ite_eq_left hKeep]
        change |if distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
          M=higherOffNativeCell G v ∧ 1∈M ∧ 4∈M then
            restoreHomogeneousAxisTerm n G v.1 v.2.1 v.2.2.1 v.2.2.2
          else 0| ≤ (22*q^m)*bit (seed w)
        by_cases hMask : M=higherOffNativeCell G v
        · have hSeed : restoreRimSeed G v.1 v.2.1 v.2.2.1 v.2.2.2=F :=
            (restore_seed_eq_literal_mask v G hCan).trans (congrArg (fun B=>B.image (higherOffSixEdges v)) hMask.symm)
          have hS : seed w=true := by
            unfold seed bareSeed
            have hSub : F ⊆ (host g w).toFinset := by
              rw [←hSeed]
              unfold restoreRimSeed JSP960.BookJointSurvival.within
              exact Finset.filter_subset _ _
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨hKeep'.1, hSub⟩
          let b := nativePrefixMeanDensity n G
          obtain ⟨hb0,hbQ,_⟩ := hD _ hCan hKeep'.2
          have hb : b∈Icc (0:ℝ) 1 := ⟨hb0,hbQ.trans hq1⟩
          have hB0 := (hbCal w hKeep).2
          have hQ0 : 0≤benchmark (lowerCommonD n) 1 := by
            have hD0 := hNums.1
            exact (benchmark_pos (by linarith) (by norm_num)).le
          have hBQ : b≤2*benchmark (lowerCommonD n) 1 :=
            hB0.trans (mul_le_mul_of_nonneg_right (by linarith only [hp]) hQ0)
          have hRaw := restore_homogeneous_extension_missing_bound n v G hV.1 F hSeed hNums.1 hb hBQ
          have hCond : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
              M=higherOffNativeCell G v ∧ 1∈M ∧ 4∈M := ⟨hV.1,hMask,hV.2⟩
          rw [ite_eq_left hCond,hS]
          simpa only [bit,ite_true,mul_one] using
            hRaw.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb0 hbQ _) (by norm_num))
        · have hNot : ¬(distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
              M=higherOffNativeCell G v ∧ 1∈M ∧ 4∈M) := fun h=>hMask h.2.1
          simpa only [ite_eq_right hNot,abs_zero] using hPay
      · simpa only [ite_eq_right hKeep] using hPay
    calc
      _ ≤ (22*q^m)*p^r := hBound.trans (mul_le_mul_of_nonneg_left (hP F hr)
        (mul_nonneg (by norm_num) (pow_nonneg hq _)))
      _ ≤ (22:ℝ)*q^(r+m) := by
        rw [pow_add]
        calc
          (22:ℝ) * q^m * p^r ≤ (22:ℝ) * q^m * q^r :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hPad.1 hPad.2 _)
              (mul_nonneg (by norm_num) (pow_nonneg hq m))
          _ = 22 * (q^r * q^m) := by ring
      _ ≤ (22:ℝ)*q^6 := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hq hq1 h6) (by norm_num)
      _ = _ := by
        unfold q
        rw [←Real.rpow_natCast,←Real.rpow_mul hn0.le]
        norm_num
  · have hZero (w : PrefixTrace J) : restoreHomogeneousExtCell n v M w=0 := by
      unfold restoreHomogeneousExtCell
      dsimp only
      rw [ite_eq_right (fun h=>hV ⟨h.1,h.2.2⟩)]
    have hMean : mean Λ (fun w=>if restoreCommonGuard n w then
        |restoreHomogeneousExtCell n v M w| else 0)=0 := by
      unfold mean
      exact sum_eq_zero (fun w _=>by simp [hZero])
    rw [hMean]
    positivity

end
end JSP960.TrueFourCycle
