module

public import TrueFourCycleThinOriginalBankScore
public import TrueFourCycleLongInjectiveFullZeroEmptyCells
public import TrueFourCycleIndependentOffShortTrueRootForkAbsoluteTail
public import TrueFourCycleIndependentOffShortGuardedDialFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology Interval
noncomputable section

def offThinEmptyShortPrice (L a b N i : ℕ) : ℝ :=
  (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
    (offShortTrueRootForkCoeffScale a b*offShortOldStoppedWidth L a b N i)

theorem off_thin_empty_short_bill (r L a b : ℕ) (base : Offer) :
    ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∃ D : ℕ,∀ d≥D,
      ordinaryJointThinChargeMean r N i (fun G=>|offThinNativeSignedSector N d G base
        (fun z=>decide (z∈offShortTrueRootForkRoster N d L a b G base)) true|)
        ≤offThinEmptyShortPrice L a b N i := by
  filter_upwards [off_short_true_root_fork_actual_stopped_moment L a b,
    off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
    off_short_release_actual_harmonic_grid,eventually_ge_atTop (12:ℕ)] with N hMom hGrad hLive hGrid hN
  intro i hi
  obtain ⟨D,hD⟩ := hMom i hi.le
  refine ⟨D+(a+b)+1,?_⟩
  intro d hd
  let T := physicalCompleteOffers N
  let Q := offLongRootJointGuard r N
  let Q₀ := offShortReleaseGood N
  let G₀ := physicalCompleteGraph N
  let C := offShortReleaseGradientBound N i
  let M := offShortReleaseLiveFloor N i
  let R (G : Graph) := offShortTrueRootForkRoster N d L a b G base
  let A (G : Graph) := (offThinOriginalBank N d G).filter (fun z=>z∈R G)
  let U (G : Graph) (dial : ℝ) := ∑ z∈R G,|degreeGateNativeMarkedCoefficient N d G 1 dial z|
  let F (G : Graph) := offNativeRetainedDialScore N d G (A G) (offShortReleaseActualGradient N base G)
  have hc : 0≤C := by unfold C offShortReleaseGradientBound bflSignedWeight; positivity
  have hm : 0<M := by
    have hiR : (i:ℝ)≤lowerCommonSteps N := by exact_mod_cast hi.le
    have hMass : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith only [hiR,hGrid.1]
    have hi' : i≤actualCut offDeepEta N := by
      have hEta : sharedCutEta=offDeepEta := by norm_num [sharedCutEta,offDeepEta]
      rw [←hEta]
      exact hi.le
    have hLo := (wheel_integerCut_corridor hN (show 0≤offDeepEta by norm_num [offDeepEta])
      (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi').2.2.1
    have hh := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _).trans_le hLo
    change 0<(lowerCommonM₀ N-3*(i:ℝ))*wheelCutDensity N (lowerCommonM₀ N) i/6
    exact div_pos (mul_pos hMass hh) (by norm_num)
  have hCont (G : Graph) : Continuous (F G) := by
    unfold F offNativeRetainedDialScore
    simp only [mul_div_assoc]
    exact continuous_const.mul (off_native_retained_signed_dial_continuous N d G (A G) (offShortReleaseActualGradient N base G) 1)
  have hEach (dial : ℝ) (hDial : dial∈Set.Icc (0:ℝ) 1) :
      guardedHostMean T Q (fun G=>|F G dial|) i 0 G₀≤offThinEmptyShortPrice L a b N i := by
    have hg (G : Graph) (h : Q (0+i) G) : |F G dial|≤(2*C/M)*U G dial := by
      have hG : Q₀ i G := by simpa only [Nat.zero_add] using h.1
      have hRoot (z : DegreeGateHostMarkedObject) (hz : z∈A G) :
          z.1∈G.toFinset := ((off_thin_original_bank_mem N d G z).mp (mem_filter.mp hz).1).1
      refine (off_short_native_signed_row_gradient N d G (A G) G.toFinset
        (offShortReleaseActualGradient N base G) dial C M hc hm (hLive i G hG.1)
        hRoot (fun e _=>hGrad i G hG.1 base e)).trans ?_
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let val (z : DegreeGateHostMarkedObject) := |degreeGateNativeMarkedCoefficient N d G 1 dial z|
      refine (show _ ≤ ∑ e∈G.toFinset,∑ z∈(A G).filter (fun z=>z.1=e),val z from
        sum_le_sum (fun _ _=>abs_sum_le_sum_abs _ _)).trans ?_
      rw [sum_fiberwise_of_maps_to (g:=fun z : DegreeGateHostMarkedObject=>z.1) hRoot]
      exact sum_le_sum_of_subset_of_nonneg (fun z hz=>(mem_filter.mp hz).2) (fun _ _ _=>abs_nonneg _)
    refine (degree_gate_guarded_mean_mono_terminal T Q _ _ i 0 G₀ hg).trans ?_
    rw [guardedHostMean_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (off_thin_guard_restrict_nonnegative T Q Q₀ (fun G=>U G dial)
      (fun G=>sum_nonneg (fun _ _=>abs_nonneg _)) (fun _ _ h=>h.1) i 0 G₀).trans
      (hD d hd base dial hDial)
  change guardedHostMean T Q _ i 0 G₀≤_
  have hScore (G : Graph) := off_thin_original_cell_bank_score N d G base (fun z=>z∈R G)
  refine le_trans ?_ (off_native_guarded_integrated_cost_bound T Q F hCont i 0 G₀ _ hEach)
  apply le_of_eq
  apply congrArg (fun f : Graph→ℝ=>guardedHostMean T Q f i 0 G₀)
  funext G
  exact congrArg abs (hScore G)

theorem off_thin_empty_short_bill_vanishes (L a b : ℕ) :
    Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),offThinEmptyShortPrice L a b N i)/
      (N:ℝ)^(3/2:ℝ)) atTop (𝓝 0) := by
  have h := (off_short_old_actual_harmonic L a b).const_mul (offShortTrueRootForkCoeffScale a b)
  rw [mul_zero] at h
  convert h using 1
  funext N
  rw [←mul_div_assoc,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _=>by unfold offThinEmptyShortPrice; ring)

theorem off_thin_original_empty_short_iff (N d L : ℕ) (G : Graph) (base τ : Offer)
    (e : Edge) (he : e∈(physicalCompleteGraph N).toFinset.filter (fun f=>f∈G))
    (z : DegreeGateHostMarkedObject) (hz : z∈longInjectiveOriginalRootMarkBank N d G e τ) :
    z∈offShortTrueRootForkRoster N d L z.2.1.1.length z.2.1.2.length G base ↔
      (∃ h : z∈degreeGateNativeMarkedSector N d z.2.1.1.length z.2.1.2.length
          (longInjectiveCommonCount z) G,
        longInjectiveOriginalFullZeroAt N d G base z h ∧
          offShortTrueNonnested z.2.2 z.2.1.1 z.2.1.2) ∧
      longInjectiveZeroCell L z=.emptyShort := by
  have H := longInjective_original_empty_short_exact N d L G base e τ he z
  simp only [hz,true_and, longInjectiveZeroCellSet,mem_filter,
    longInjective_original_fullZero_read] at H
  rw [←H]
  apply and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨_,hNN,hZero⟩
    exact ⟨longInjective_original_root_mark_native_sector N d G e τ he z hz,hZero,hNN⟩
  · rintro ⟨_,hZero,hNN⟩
    exact ⟨True.intro,hNN,hZero⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
