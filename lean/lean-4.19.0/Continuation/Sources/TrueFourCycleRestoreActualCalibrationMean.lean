module

public import TrueFourCycleRestorePackedCells
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Catalog JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.OffPathTiming JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open scoped Topology Classical BigOperators
noncomputable section

def restoreCellCalBill (n : ℕ) (v : HigherOffTuple n) (M : Finset (Fin 6)) : ℝ :=
  let F := M.image (higherOffSixEdges v)
  let r := (higherOffCellLive v F).card
  let D := lowerCommonD n
  let p := t4CutP n
  let Q := benchmark D 1
  let δ := 3*(n:ℝ)^(-nativeC4CutA/4)
  let q := (n:ℝ)^(-49/100:ℝ)
  12000*δ*(2*p*Q)^(4-r)*Q^r*(Real.sqrt D)⁻¹+(if 5≤F.card then 4*q else 0)

set_option maxHeartbeats 1800000 in
theorem eventually_restore_actual_cell_calibration :
    ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),
      ∀ ref,RestorePackedCellWitness n v M ref →
        ∀ w,restoreCommonGuard n w=true →
          let F := M.image (higherOffSixEdges v)
          let seed := bareSeed (host (physicalCompleteGraph n))
            (fun z=>decide (traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) z)) F
          |ref w-restoreHomogeneousTrimCell n v M w|≤restoreCellCalBill n v M*bit (seed w) := by
  filter_upwards [eventually_restore_private_calibration,eventually_restore_calibration_epsilon_small,
    eventually_restore_nominal_center_local_calibration,eventually_higher_off_native_density_and_capacity,
    eventually_higher_off_original_good_prefix 0 (by norm_num) 48,native_terminal_integer_bounds,
    eventually_restore_cut_fraction_le_half,
    eventually_ge_atTop (12:ℕ)] with n hLife hε hbCal hDensity hHost hNum hpHalf hn
  intro v M ref hRef w hGood F seed
  let G := host (physicalCompleteGraph n) w
  let os := suffixCatalog (physicalCompleteOffers n) G
  let b := nativePrefixMeanDensity n G
  let p := t4CutP n
  let D := lowerCommonD n
  let Q := benchmark D 1
  let ε := 3*(n:ℝ)^(-nativeC4CutA/4)
  let q := (n:ℝ)^(-49/100:ℝ)
  let k := nativeTerminalDepth n
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hN1 : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  have hp := (restore_cut_fraction_bounds n hn).2.1
  have hD : 0<D := by have h := hNum.1; linarith
  have hQ : 0<Q := benchmark_pos hD.le zero_le_one
  have hq : 0≤q := Real.rpow_nonneg hN.le _
  have hBill0 : 0≤restoreCellCalBill n v M := by
    unfold restoreCellCalBill
    dsimp only
    change 0≤12000*ε*(2*p*Q)^_ * Q^_*(Real.sqrt D)⁻¹+(if 5≤F.card then 4*q else 0)
    have hε0 := hε.1
    split <;> positivity
  by_cases hm : restoreActualOneDiagMask n v M w=true
  · have hMask := of_decide_eq_true hm
    have hd : distinctCycle v.1 v.2.1 v.2.2.1 v.2.2.2 := hMask.1
    have hAbs : edge v.2.1.val v.2.2.2.val∉G := hMask.2.2.1
    have hActive : ∃ S∈os,nativeRimInternal v.1 v.2.1 v.2.2.1 v.2.2.2 S=true := hMask.2.2.2
    have hKeep : higherOffNativeKeep n w=true := by
      have hBoth : higherOffNativeKeep n w = true ∧ restoreDeepForecastGood n w = true := by
        simpa only [restoreCommonGuard, Bool.and_eq_true] using hGood
      exact hBoth.1
    have hTrace := hKeep
    simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hTrace
    have hEnd : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) G :=
      (hHost.2.2 w hTrace.1 (restoreRimVertices v.1 v.2.1 v.2.2.1 v.2.2.2)
        (restore_rim_labels_card _ _ _ _)).1
    obtain ⟨R,T,U,hT,hU,hInt⟩ := hRef.2 w hKeep hm
    have hR := restore_actual_packet_full_coverage _ _ _ _ F w R
    have hbD := hDensity _ hEnd.canonical hTrace.2
    have hbQ : b≤2*p*Q := (hbCal w hGood).2
    have hb₁ : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num)
    have hb : b∈Set.Icc (0:ℝ) 1 := ⟨hbD.1,hbD.2.1.trans hb₁⟩
    have hqB : b≤q := hbD.2.1
    have hk : 0<k := hNum.2.2.1
    have hHalf : nativeTerminalDepth n/2≤(k-1)+1 := by omega
    have hJB : k-1≤k := Nat.sub_le _ _
    have hLC (e : HostEdge G) (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :
        |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=k)
          (restoreRimBan v.1 v.2.1 v.2.2.1 v.2.2.2 os) (k-1) e) t-benchmark D t|≤
          ε*benchmark D t :=
      hLife (physicalCompleteOffers n) G hEnd _ _ _ _ k (k-1) hHalf hJB e t ht
    have hLpQ : b≤2*Q := hbQ.trans (mul_le_mul_of_nonneg_right
      (by linarith only [hpHalf]) hQ.le)
    have h := restore_native_packet_homogeneous_comparison v G hEnd.bounded hd hAbs hActive
      R.edges hR T U hT hU hD ε hε hb hLpQ hLC
    dsimp only at h
    have hLive := restore_mask_live_rim_card v G F R.seed_exact
    have hSeedExact : restoreRimSeed G v.1 v.2.1 v.2.2.1 v.2.2.2 = F := R.seed_exact
    have hSe : seed w=true := by
      have hSub : F ⊆ G.toFinset := by
        rw [←hSeedExact]
        unfold restoreRimSeed JSP960.BookJointSurvival.within
        exact Finset.filter_subset _ _
      unfold seed bareSeed
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hTrace.1, hSub⟩
    have hJoint : (if T∈os ∧ U∈os then 4*b else 0)≤(if 5≤F.card then 4*q else 0) := by
      by_cases hJ : T∈os ∧ U∈os
      · have hFive := restore_full_diamond_cell_pays_five v G hd T U hT hU hEnd.bounded hJ
        rw [hSeedExact] at hFive
        rw [ite_eq_left hJ,ite_eq_left hFive]
        linarith only [hqB]
      · rw [ite_eq_right hJ]
        split <;> positivity
    let r := (higherOffCellLive v F).card
    have hMul : 12000*ε*b^(4-r)*Q^r*(Real.sqrt D)⁻¹≤
        12000*ε*(2*p*Q)^(4-r)*Q^r*(Real.sqrt D)⁻¹ := by
      have hε0 := hε.1
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.1 hbQ _) (by positivity)) (pow_nonneg hQ.le _))
        (by positivity)
    rw [restoreHomogeneousTrimCell,ite_eq_left hm,hInt]
    change _≤restoreCellCalBill n v M*bit (seed w)
    rw [hSe]
    simp only [bit,ite_true,mul_one]
    change _≤12000*ε*(2*p*Q)^(4-r)*Q^r*(Real.sqrt D)⁻¹+(if 5≤F.card then 4*q else 0)
    rw [hLive] at h
    exact h.trans (add_le_add hMul hJoint)
  · have hm₀ : restoreActualOneDiagMask n v M w=false := Bool.eq_false_iff.mpr hm
    rw [hRef.1 w hm₀,restoreHomogeneousTrimCell,ite_eq_right hm,sub_zero,abs_zero]
    unfold bit
    split <;> positivity

set_option maxHeartbeats 900000 in
theorem eventually_restore_calibration_mask_mean :
    ∀ᶠ n : ℕ in atTop,∀ v : HigherOffTuple n,∀ M : Finset (Fin 6),∀ ref,
      RestorePackedCellWitness n v M ref →
      mean (restorePrefixLaw n) (fun w=>if restoreCommonGuard n w then
        |ref w-restoreHomogeneousTrimCell n v M w| else 0)≤
        let D := lowerCommonD n
        let p := t4CutP n
        let Q := benchmark D 1
        let ε := 3*(n:ℝ)^(-nativeC4CutA/4)
        12288000*ε*p^5*Q^4*(Real.sqrt D)⁻¹+4*(n:ℝ)^(-294/100:ℝ) := by
  filter_upwards [eventually_restore_actual_cell_calibration,eventually_restore_common_guarded_seed_spread,
    eventually_restore_pad_near_cut,eventually_higher_off_native_pad,eventually_restore_cut_fraction_le_half,
    native_terminal_integer_bounds,eventually_ge_atTop (12:ℕ)] with n hPoint hSpread hPad hPadN hpHalf hNum hn
  intro v M ref hRef
  let D := lowerCommonD n
  let p := t4CutP n
  let Q := benchmark D 1
  let ε := 3*(n:ℝ)^(-nativeC4CutA/4)
  let F := M.image (higherOffSixEdges v)
  let r := (higherOffCellLive v F).card
  let s := F.card
  let H := lowerCommonSteps n
  let q := (n:ℝ)^(-49/100:ℝ)
  let pp := higherOffNativePad n
  let W := restoreCellCalBill n v M
  let seed : PrefixTrace H → Bool := bareSeed (host (physicalCompleteGraph n))
    (fun z=>decide (traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) z)) F
  let Λ := restorePrefixLaw n
  change mean Λ (fun w => if restoreCommonGuard n w then
    |ref w - restoreHomogeneousTrimCell n v M w| else 0) ≤
      12288000*ε*p^5*Q^4*(Real.sqrt D)⁻¹ + 4*(n:ℝ)^(-294/100:ℝ)
  have hN : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have hD : 0<D := by have h := hNum.1; linarith
  have hQ : 0<Q := benchmark_pos hD.le zero_le_one
  have hε : 0≤ε := by positivity
  have hp : 0<p := (restore_cut_fraction_bounds n hn).2.1
  have hp₁ : p≤1 := hpHalf.trans (by norm_num)
  have hq : 0≤q := Real.rpow_nonneg hN.le _
  have hq₁ : q≤1 := Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1≤n by omega)) (by norm_num)
  have hR : r≤4 := by dsimp only [r]; simpa using Finset.card_le_univ (higherOffCellLive v F)
  have hF : s≤6 := Finset.card_image_le.trans (by simpa using Finset.card_le_univ M)
  by_cases hEmpty : ∀ w,restoreActualOneDiagMask n v M w=false
  · have hZ : mean Λ (fun w=>if restoreCommonGuard n w then
          |ref w-restoreHomogeneousTrimCell n v M w| else 0)=0 := by
        unfold mean
        exact sum_eq_zero (fun w _=>by simp [hRef.1 w (hEmpty w),restoreHomogeneousTrimCell,hEmpty w])
    rw [hZ]
    positivity
  · have hSome : ∃ w,restoreActualOneDiagMask n v M w≠false := by
      by_contra hn; exact hEmpty (fun w=>not_ne_iff.mp fun hw=>hn ⟨w,hw⟩)
    obtain ⟨w,hw⟩ := hSome
    have hm : restoreActualOneDiagMask n v M w=true := Bool.eq_true_of_not_eq_false hw
    obtain ⟨hd,hOcc,_,_⟩ := restore_actual_mask_valid n v M w hm
    have hFive := restore_one_diagonal_extra_six v F hd hOcc
    have hM : (Finset.univ\higherOffCellLive v F).card=4-r := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    have he : 5≤s+4-r := by
      rw [hM] at hFive
      have hs : s=F.card := rfl
      omega
    have hW : 0≤W := by
      change 0≤12000*ε*(2*p*Q)^(4-r)*Q^r*(Real.sqrt D)⁻¹+(if 5≤s then 4*q else 0)
      split <;> positivity
    have hExp : mean Λ (fun w=>if restoreCommonGuard n w then
        |ref w-restoreHomogeneousTrimCell n v M w| else 0)≤W*prob Λ seed := by
      unfold mean prob
      rw [Finset.mul_sum]
      refine sum_le_sum fun w hw=>?_
      rw [show ∀ x y : ℝ,W*(x*y)=x*(W*y) by intros; ring]
      apply mul_le_mul_of_nonneg_left _ (Λ.weight_nonneg w hw)
      dsimp only
      by_cases hf : restoreCommonGuard n w=true
      · rw [ite_eq_left hf]
        exact hPoint v M ref hRef w hf
      · rw [ite_eq_right hf]
        unfold bit
        split <;> positivity
    have hMain := restore_calibration_five_powers p pp Q (2*p*Q) r s hR hF he ⟨hp.le,hp₁⟩ hPad hQ.le
      ⟨by positivity,le_rfl⟩
    have hFix : (if 5≤s then 4*q else 0)*pp^s≤4*q^6 := by
      by_cases h : 5≤s
      · rw [ite_eq_left h]
        have hpow := pow_le_pow_left₀ hPadN.1 hPadN.2 s
        have hqpow := pow_le_pow_of_le_one hq hq₁ h
        calc
          _ ≤ (4*q)*q^s := mul_le_mul_of_nonneg_left hpow (by positivity)
          _ ≤ (4*q)*q^5 := mul_le_mul_of_nonneg_left hqpow (by positivity)
          _ = _ := by ring
      · simp only [ite_eq_right h,zero_mul]
        positivity
    have hA := mul_le_mul_of_nonneg_left hMain (show 0≤12000*ε*(Real.sqrt D)⁻¹ by positivity)
    have hq6 : q^6=(n:ℝ)^(-294/100:ℝ) := by
      unfold q
      rw [←Real.rpow_natCast,←Real.rpow_mul hN.le]
      norm_num
    refine hExp.trans ((mul_le_mul_of_nonneg_left (hSpread F hF) hW).trans ?_)
    change ((12000*ε*(2*p*Q)^(4-r)*Q^r*(Real.sqrt D)⁻¹+
      (if 5≤s then 4*q else 0))*pp^s)≤_
    rw [←hq6]
    linarith only [hFix,hA,show (12000:ℝ)*1024=12288000 by norm_num]

end
end JSP960.TrueFourCycle
