module

public import TrueFourCycleIndependentOffShortActualFixedRelease
public import TrueFourCycleThinGuardedComponentTail
public import TrueFourCycleThinOriginalBankScore
public import TrueFourCycleIndependentOffShortGuardedDialFubini
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def offThinPositiveShortHost (L N d : ℕ) (G : Graph) (base : Offer) : ℝ :=
  ∫ b in (0:ℝ)..1,(1-b)*offNativeRetainedDialScore N d G
    (offShortActualAllRootRoster N d 0 L (offShortReleaseCutoff L N) G base)
    (offShortReleaseActualGradient N base G) b

theorem off_thin_positive_short_host_annealed
    (r L : ℕ) (base : Offer) (depth : ℕ→ℕ→ℕ)
    (hD : ∀ N i,offShortReleaseDepth L N i≤depth N i) :
    (∀ᶠ N : ℕ in atTop,∀ i∈ordinaryThinBand N,
      ordinaryJointThinChargeMean r N i (fun G=>|offThinPositiveShortHost L N (depth N i) G base|)
        ≤offShortReleaseFixedPrice 0 L N i) ∧
    Tendsto (fun N=>(∑ i∈ordinaryThinBand N,offShortReleaseFixedPrice 0 L N i)/(N:ℝ)^(3/2:ℝ))
      atTop (𝓝 0) := by
  have hDefault := off_short_actual_fixed_injective_dial_price 0 L base depth hD 1 (by norm_num)
  have hPrice : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ b∈Set.Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>|offNativeRetainedDialScore N (depth N i) G
          (offShortActualAllRootRoster N (depth N i) 0 L (offShortReleaseCutoff L N) G base)
          (offShortReleaseActualGradient N base G) b|)
        i 0 (physicalCompleteGraph N)≤offShortReleaseFixedPrice 0 L N i := by
    simpa only [one_mul] using hDefault
  constructor
  · filter_upwards [hPrice] with N hN
    intro i hi
    let d := depth N i
    let A (G : Graph) := offShortActualAllRootRoster N d 0 L (offShortReleaseCutoff L N) G base
    let F (G : Graph) := offNativeRetainedDialScore N d G (A G) (offShortReleaseActualGradient N base G)
    have hF (G : Graph) : Continuous (F G) := by
      unfold F offNativeRetainedDialScore
      simp only [mul_div_assoc]
      exact continuous_const.mul (off_native_retained_signed_dial_continuous N d G (A G)
          (offShortReleaseActualGradient N base G) 1)
    apply off_native_guarded_integrated_cost_bound _ _ F hF i 0 (physicalCompleteGraph N)
    intro b hb
    refine (off_thin_guard_restrict_nonnegative (physicalCompleteOffers N) (offLongRootJointGuard r N)
      (offShortReleaseGood N) (fun G=>|F G b|) (fun _=>abs_nonneg _) (fun _ _ h=>h.1)
      i 0 (physicalCompleteGraph N)).trans (hN i (mem_Ico.mp hi).2 b hb)
  · have hNon : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,0≤offShortReleaseFixedPrice 0 L N i := by
      filter_upwards [hPrice] with N hN
      intro i hi
      have H := degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun _=>0) (fun G=>|offNativeRetainedDialScore N (depth N i) G
          (offShortActualAllRootRoster N (depth N i) 0 L (offShortReleaseCutoff L N) G base)
          (offShortReleaseActualGradient N base G) 0|)
        i 0 (physicalCompleteGraph N) (fun G _=>abs_nonneg _)
      rw [ordinary_guarded_zero_score] at H
      exact H.trans (hN i hi 0 (by norm_num))
    refine squeeze_zero' ?_ ?_ (off_short_release_endpoint_fixed_hSum 0 L)
    · filter_upwards [hNon] with N hN
      exact div_nonneg (sum_nonneg (fun i hi=>hN i (mem_Ico.mp hi).2))
        (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    · filter_upwards [hNon] with N hN
      apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      exact sum_le_sum_of_subset_of_nonneg (fun i hi=>mem_range.mpr (mem_Ico.mp hi).2)
        (fun i hi _=>hN i (mem_range.mp hi))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
