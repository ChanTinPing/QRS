module

public import TrueFourCycleThinJointDebitAssembly
public import TrueFourCycleSameMOrdinaryThinAnnealedAbsolute
@[expose] public section

/-! Source only. This file consumes the absolute bill of each signed
native sector on the common physical host, dial, depth, and joint guard. -/
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

theorem ordinary_joint_thin_absolute_of_actual_sector_bills {I : Type*} [Fintype I]
    (r : ℕ) (base : Offer) (D₀ : ℕ→ℕ→ℕ)
    (tag : ℕ→ℕ→Graph→DegreeGateHostMarkedObject→I) (B : ℕ→ℕ→I→ℝ)
    (hPrice : ∀ᶠ N : ℕ in atTop, ∀ i∈ordinaryThinBand N,∀ d≥D₀ N i,∀ j : I,
      ordinaryJointThinChargeMean r N i (fun G=>
        |offThinNativeSignedSector N d G base (tag N i G) j|)≤B N i j)
    (hSum : Tendsto (fun N : ℕ=>(∑ i∈ordinaryThinBand N,∑ j : I,B N i j)/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ=>ordinaryNativeThinGuardAbsolute N base (offLongRootJointGuard r N)/
      (N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  obtain ⟨D,hD,hApprox⟩ := off_thin_choose_actual_common_depth base D₀
  have hApproxPos (N : ℕ) : 0≤offThinApproxError N := by unfold offThinApproxError; positivity
  have hInv := (tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp
    tendsto_natCast_atTop_atTop
  have hLim := hSum.add hInv
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun N=>?_)) ?_ hLim
  · apply div_nonneg _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    apply Finset.sum_nonneg
    intro i _
    have H := degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N)
      (offLongRootJointGuard r N) (fun _=>0)
      (fun G=>|ordinaryNativeSignedLinearDrift N base (ordinaryNominalCenter N) i G|)
      i 0 (physicalCompleteGraph N) (fun G _=>abs_nonneg _)
    rwa [ordinary_guarded_zero_score] at H
  · filter_upwards [hPrice,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hPrice hLive hGrid hN
    let M := ordinaryThinBand N
    let ε := offThinApproxError N
    let P := offLongRootJointGuard r N
    let T := physicalCompleteOffers N
    let G₀ := physicalCompleteGraph N
    let f (i : ℕ) (G : Graph) := ordinaryNativeSignedLinearDrift N base (ordinaryNominalCenter N) i G
    let c (i : ℕ) (G : Graph) (j : I) := offThinNativeSignedSector N (D N i) G base (tag N i G) j
    have hStep (i : ℕ) (hi : i∈M) :
        guardedHostMean T P (fun G=>|f i G|) i 0 G₀ ≤ ε+∑ j : I,B N i j := by
      have hPoint (G : Graph) (hg' : P (0+i) G) : |f i G|≤ε+∑ j : I,|c i G j| := by
        have hg : offLongRootJointGuard r N i G := by simpa only [Nat.zero_add] using hg'
        have hi' : i<lowerCommonSteps N := (mem_Ico.mp hi).2
        have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi'.le
        have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
        have hiCut : i≤JSP960.BookSingleSurvival.IntegerCut.actualCut offDeepEta N := by
          rw [show offDeepEta = sharedCutEta by norm_num [offDeepEta,sharedCutEta] ]
          exact hi'.le
        have hCorridor := wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
          (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hiCut
        have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
        have hh : 0<wheelCutDensity N (lowerCommonM₀ N) i :=
          (Real.rpow_pos_of_pos hN0 _).trans_le hCorridor.2.2.1
        have hLiveFloor : 0<offShortReleaseLiveFloor N i := by
          unfold offShortReleaseLiveFloor wheelCutMass
          exact div_pos (mul_pos hm hh) (by norm_num)
        have hOffers := hLiveFloor.trans_le (hLive i G hg.1.1)
        have hNonempty : (liveProposals (physicalCompleteOffers N) G).Nonempty :=
          Finset.card_pos.mp (by exact_mod_cast hOffers)
        let x := longInjectiveFiniteOrdinaryMean N (D N i) G (offShortReleaseActualGradient N base G)
        have hC : |x-f i G|≤ε := hApprox N i G hg.1.2.2 hNonempty
        have hL := abs_add_le (f i G-x) x
        rw [sub_add_cancel,abs_sub_comm] at hL
        have hPart : x=∑ j : I,c i G j :=
          off_thin_native_sector_partition N (D N i) G base (tag N i G)
        have hAbs : |x|≤∑ j : I,|c i G j| := by
          rw [hPart]
          exact Finset.abs_sum_le_sum_abs _ _
        exact hL.trans (add_le_add hC hAbs)
      refine (degree_gate_guarded_mean_mono_terminal T P _ _ i 0 G₀ hPoint).trans ?_
      rw [degree_gate_guarded_mean_add,offShortGuardedFiniteSum Finset.univ N i P]
      exact add_le_add (degree_gate_guarded_mean_const_le _ _ _ (hApproxPos N) _ _ _)
        (Finset.sum_le_sum (fun j _=>hPrice i hi (D N i) (hD N i) j))
    have hCardNat : M.card≤lowerCommonSteps N := by
      unfold M ordinaryThinBand
      rw [Nat.card_Ico]
      exact Nat.sub_le _ _
    have hCard : (M.card:ℝ)≤(N:ℝ)^2 :=
      (show (M.card:ℝ)≤(lowerCommonSteps N:ℝ) by exact_mod_cast hCardNat).trans
        (ordinary_finite_band_card_upper N hN)
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hN0 : 0<(N:ℝ) := zero_lt_one.trans_le hN1
    have hDen : 1≤(N:ℝ)^(3/2:ℝ) := Real.one_le_rpow hN1 (by norm_num)
    have hErr : (M.card:ℝ)*ε≤(N:ℝ)^(-1:ℝ) := by
      have hE : ε≤(N:ℝ)^(-3:ℝ) := by
        unfold ε offThinApproxError
        exact Real.rpow_le_rpow_of_nonpos hN0 (by linarith) (by norm_num)
      calc
        _ ≤ (N:ℝ)^2*(N:ℝ)^(-3:ℝ) := mul_le_mul hCard hE (hApproxPos N) (by positivity)
        _ = _ := by rw [←Real.rpow_natCast,←Real.rpow_add hN0]; norm_num
    have H := sum_le_sum (hStep)
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at H
    refine (div_le_div_of_nonneg_right H (zero_le_one.trans hDen)).trans ?_
    rw [add_div,add_comm]
    exact add_le_add_right ((div_le_self (mul_nonneg (Nat.cast_nonneg M.card) (hApproxPos N)) hDen).trans hErr) _

#print axioms ordinary_joint_thin_absolute_of_actual_sector_bills
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
