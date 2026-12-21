module

-- Source-only: the original open term follows from the paid true debt and three explicit remaining debts.
public import TrueFourCycleAdjacentOpenThreeDebtClose
public import TrueFourCycleAdjacentNativeTransferTail
public import TrueFourCycleAdjacentOffCanonicalSplit
public import TrueFourCycleHigherOffNativeAllBinsEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Set Real
open scoped Topology BigOperators Classical
noncomputable section

def nativeAdjacentGuardedTrueDebt (n : ℕ) (h : PrefixTrace (lowerCommonSteps n)) : ℝ :=
  if higherOffNativeKeep n h then nativeAdjacentGenuineTransferDebt n h else 0

theorem native_adjacent_guarded_true_debt_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε*(n:ℝ)^(3/2:ℝ)≤nativeAdjacentGuardedTrueDebt n w))) atTop (𝓝 0) := by
  have hlim := ((tendsto_rpow_neg_atTop (show (0:ℝ)<23/100 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (120/ε)
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hlim
  · unfold prob
    exact Finset.sum_nonneg (fun h hh=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
      (by unfold bit; split <;> norm_num))
  filter_upwards [eventually_native_adjacent_genuine_transfer_paid,eventually_ge_atTop (1:ℕ)]
    with n hMean hn
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hCut : 0<ε*(n:ℝ)^(3/2:ℝ) := by positivity
  have hN (w : PrefixTrace (lowerCommonSteps n)) : 0≤nativeAdjacentGuardedTrueDebt n w := by
    unfold nativeAdjacentGuardedTrueDebt
    split
    · exact abs_nonneg _
    · exact le_rfl
  refine (finite_mean_threshold_bound Q _ hN _ hCut).trans ?_
  refine (div_le_div_of_nonneg_right hMean hCut.le).trans_eq ?_
  rw [mul_comm ε,←div_div,mul_div_assoc,←Real.rpow_sub hn₀]
  change 120*((n:ℝ)^(127/100-3/2:ℝ))/ε = 120/ε*(n:ℝ)^(-(23/100):ℝ)
  rw [show (127/100-3/2:ℝ)=-(23/100:ℝ) by norm_num]
  ring

theorem native_adjacent_keep_negligible :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=> !higherOffNativeKeep n w)) atTop (𝓝 0) :=
  higher_off_actual_native_keep_negligible

set_option maxHeartbeats 3500000 in
/-- Z is the remaining positive mass: actual passive-L1 debt, bounded
private-row rebase debt, and masked Gram debt. Its tail and the accepted
prefix guard tail is automatic; only the remaining debt tail is an input. -/
theorem native_adjacent_open_tail_of_remaining_debts
    (Z : (n : ℕ)→PrefixTrace (lowerCommonSteps n)→ℝ)
    (hZ : ∀ δ : ℝ,0<δ → Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (δ*(n:ℝ)^(3/2:ℝ)≤Z n w))) atTop (𝓝 0))
    (hBound : ∀ᶠ n : ℕ in atTop,∀ w : PrefixTrace (lowerCommonSteps n),
      higherOffNativeKeep n w=true →
      |cycleFold (nativeAdjacentOpenAllRim n (host (physicalCompleteGraph n) w))|≤
        4*(nativeAdjacentGenuineTransferDebt n w+Z n w))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (ε≤|prefixAdjacentOpenNormalized n (host (physicalCompleteGraph n) w)|)))
      atTop (𝓝 0) := by
  let α : ℝ := ε/2048
  have hα : 0<α := by unfold α; positivity
  have hLim := (native_adjacent_keep_negligible.add
    (native_adjacent_guarded_true_debt_tail α hα)).add (hZ α hα)
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · unfold prob
    exact Finset.sum_nonneg (fun h hh=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg h hh)
      (by unfold bit; split <;> norm_num))
  filter_upwards [hBound,eventually_higher_off_native_density_and_capacity,eventually_ge_atTop (1:ℕ)]
    with n hN hCap hn
  let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n)
  let E (w : PrefixTrace (lowerCommonSteps n)) := decide (ε≤
    |prefixAdjacentOpenNormalized n (host (physicalCompleteGraph n) w)|)
  let B (w : PrefixTrace (lowerCommonSteps n)) := !higherOffNativeKeep n w
  let X (w : PrefixTrace (lowerCommonSteps n)) :=
    decide (α*(n:ℝ)^(3/2:ℝ)≤nativeAdjacentGuardedTrueDebt n w)
  let Y (w : PrefixTrace (lowerCommonSteps n)) := decide (α*(n:ℝ)^(3/2:ℝ)≤Z n w)
  have hMono := prob_mono_on Q E (fun w=>(B w || X w) || Y w) (by
    intro w _ hw
    by_cases hGood : higherOffNativeKeep n w=true
    · have hPoint := hN w hGood
      let G := host (physicalCompleteGraph n) w
      have hForecast : higherOffActualForecastGood n G=true := by
        have hPulse := hGood
        simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hPulse
        exact hPulse.2
      have hG : Canonical G := by
        apply actual_accepted_prefix_host_canonical
        intro e he
        exact (completeInitial_mem n e.1 e.2).mp he |>.1
      obtain ⟨_,_,hCapW⟩ := hCap G hG hForecast
      have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have hDen : 0<8*nativeC4DensityCapacity n (nativePrefixMeanDensity n G) :=
        (by positivity : 0<(1/256:ℝ)*(n:ℝ)^(3/2:ℝ)).trans_le hCapW
      have hε' : ε≤|prefixAdjacentOpenNormalized n G| := of_decide_eq_true hw
      unfold prefixAdjacentOpenNormalized at hε'
      rw [abs_div,abs_of_pos hDen] at hε'
      have hLow := (le_div_iff₀ hDen).mp hε'
      have hScale := mul_le_mul_of_nonneg_left hCapW hε.le
      have hA : (ε/1024)*(n:ℝ)^(3/2:ℝ)≤nativeAdjacentGenuineTransferDebt n w+Z n w := by
        have h := hScale.trans (hLow.trans hPoint)
        nlinarith only [h]
      have hWhich : α*(n:ℝ)^(3/2:ℝ)≤nativeAdjacentGenuineTransferDebt n w ∨
          α*(n:ℝ)^(3/2:ℝ)≤Z n w := by
        by_cases hX : α*(n:ℝ)^(3/2:ℝ)≤nativeAdjacentGenuineTransferDebt n w
        · exact Or.inl hX
        · right
          unfold α at hX ⊢
          linarith only [hA,lt_of_not_ge hX]
      rcases hWhich with hX|hY
      · simp [B,X,hGood,nativeAdjacentGuardedTrueDebt,hX]
      · simp [Y,hY]
    · have hBad : higherOffNativeKeep n w=false := Bool.eq_false_of_not_eq_true hGood
      simp [B,hBad])
  refine hMono.trans ((finite_prob_or_bound Q (fun w=>B w || X w) Y).trans ?_)
  exact add_le_add_right (finite_prob_or_bound Q B X) _

#print axioms native_adjacent_open_tail_of_remaining_debts
end
end JSP960.TrueFourCycle
