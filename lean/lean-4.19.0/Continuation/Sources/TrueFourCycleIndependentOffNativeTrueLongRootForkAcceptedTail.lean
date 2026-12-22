module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkRootFibre
public import TrueFourCycleIndependentOffShortTrueRootForkAbsoluteTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

def offLongRootActualScore (L : ℕ) (base : Offer) (J depth : ℕ→ℕ→ℕ)
    (N i : ℕ) (G : Graph) (a : ℝ) : ℝ :=
  if actualCut (3/20 : ℝ) N≤ i then
    ∑ p∈offNativeRootForkLongLengths (J N i) L,
      offNativeRetainedDialScore N (depth N i) G
        (offNativeTrueLongRootForkRoster N (depth N i) L p.1 p.2 G base)
        (offShortReleaseActualGradient N base G) a
  else 0

theorem off_long_root_stopped_const_bound
    (T : Finset Offer) (good : ℕ→Graph→Prop) (p : ℝ) (hp : 0≤p) (j : ℕ) :
    ∀ i G,guardedHostMean T good (fun _=>p) j i G≤p := by
  induction j with
  | zero =>
    intro i G
    by_cases h : good i G <;> simp [guardedHostMean,h,hp]
  | succ j ih =>
    intro i G
    by_cases h : good i G
    · simp only [guardedHostMean,ite_eq_left h]
      calc
        _ ≤ (∑ _t∈liveProposals T G,p)/((liveProposals T G).card:ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum (fun t _=>ih (i+1) (removeOffer G t))) (by positivity)
        _ ≤ p := by
          rw [Finset.sum_const,nsmul_eq_mul]
          by_cases hz : ((liveProposals T G).card:ℝ)=0
          · simp [hz,hp]
          · field_simp [hz]
            exact le_rfl
    · simpa [guardedHostMean,h] using hp

/-- Stopping and dial integration for the original accepted grid,
with the actual whole signed root score as the field. The outstanding
per-host price must keep the sum over lengths inside the absolute value. -/
theorem off_long_root_actual_accepted_tail_of_price
    (L : ℕ) (base : Offer) (J depth : ℕ→ℕ→ℕ)
    (price : ℕ→ℕ→ℝ) (hPrice0 : ∀ N i,0≤price N i)
    (hPrice : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ G,
      offShortReleaseGood N i G → ∀ a∈Icc (0:ℝ) 1,
        |offLongRootActualScore L base J depth N i G a|≤price N i)
    (hSum : Tendsto (fun N=>(∑ i∈range (lowerCommonSteps N),price N i)/
      (N:ℝ)^(3/2:ℝ)) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
      (ε*(N:ℝ)^(3/2:ℝ) < |∑ i∈range (lowerCommonSteps N),∫ a in (0:ℝ)..1,(1-a)*
          offLongRootActualScore L base J depth N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w) a|)))
      atTop (𝓝 0) := by
  refine off_short_old_accepted_integrated_absolute_tail offShortReleaseGood
    (offLongRootActualScore L base J depth) price ?_ ?_ hSum
      off_short_release_actual_guard_failure ε hε
  · intro N i G
    unfold offLongRootActualScore
    split
    · apply continuous_finsetSum _
      intro p _
      let R := offNativeTrueLongRootForkRoster N (depth N i) L p.1 p.2 G base
      change Continuous (fun dial =>
        offNativeRetainedDialScore N (depth N i) G R (offShortReleaseActualGradient N base G) dial)
      simp only [offNativeRetainedDialScore,mul_div_assoc]
      exact (continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
        (off_native_retained_signed_dial_continuous N (depth N i) G R
          (offShortReleaseActualGradient N base G) 1)
    · exact continuous_const
  · filter_upwards [hPrice] with N hN
    intro i hi a ha
    refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
      (offShortReleaseGood N) _ (fun _=>price N i) 0 i (physicalCompleteGraph N)
      (fun G hg=>hN i hi G (by simpa using hg) a ha)).trans ?_
    -- Existing host-mass lemma caps this constant by its initial value.
    exact off_long_root_stopped_const_bound (physicalCompleteOffers N) (offShortReleaseGood N)
      (price N i) (hPrice0 N i) i 0 (physicalCompleteGraph N)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
