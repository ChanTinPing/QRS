module

public import TrueFourCycleIndependentOffNativeTrueLongRootForkNativeHarmonic
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- The genuine sharpened joint guard may be stronger than the old
short-sector guard; the accepted grid and score remain identical. -/
theorem off_long_root_native_harmonic_accepted_tail
    (L : ℕ) (base : Offer) (J depth : ℕ→ℕ→ℕ)
    (good : ℕ→ℕ→Graph→Prop) (C γ : ℝ) (hC : 0≤C) (hγ : 0<γ)
    (hGood : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (hPrice : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ G,good N i G →
      ∀ a∈Icc (0:ℝ) 1,|offLongRootActualScore L base J depth N i G a|≤
        offLongRootNativeHarmonic C γ N i)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun w=>decide
      (ε*(N:ℝ)^(3/2:ℝ) < |∑ i∈range (lowerCommonSteps N),∫ a in (0:ℝ)..1,(1-a)*
          offLongRootActualScore L base J depth N i
            (offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) w) a|)))
      atTop (𝓝 0) := by
  refine off_short_old_accepted_integrated_absolute_tail good
    (offLongRootActualScore L base J depth) (offLongRootNativeHarmonic C γ) ?_ ?_
      (off_long_root_native_harmonic_small C γ hC hγ) hGood ε hε
  · intro N i G
    unfold offLongRootActualScore
    split
    · apply continuous_finset_sum _
      intro p _
      let R := offNativeTrueLongRootForkRoster N (depth N i) L p.1 p.2 G base
      change Continuous (fun dial =>
        offNativeRetainedDialScore N (depth N i) G R (offShortReleaseActualGradient N base G) dial)
      simpa only [offNativeRetainedDialScore,mul_div_assoc] using
        ((continuous_const : Continuous (fun _ : ℝ => (2:ℝ))).mul
          (off_native_retained_signed_dial_continuous N (depth N i) G R
            (offShortReleaseActualGradient N base G) 1))
    · exact continuous_const
  · filter_upwards [hPrice,eventually_ge_atTop (12:ℕ)] with N hp hN
    intro i hi a ha
    have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
    obtain ⟨hm,_,_⟩ := integer_cut_log_and_edges sharedCutEta_lower_admissible.1.le
      (show sharedCutEta≤(1:ℝ)/2 by norm_num [sharedCutEta]) hN
    have hm' : 0<lowerCommonM₀ N-3*(lowerCommonSteps N:ℝ) :=
      (Real.rpow_pos_of_pos hN0 _).trans_le (by simpa [lowerCommonM₀,lowerCommonSteps] using hm)
    have hi' : (i:ℝ)≤lowerCommonSteps N := by exact_mod_cast hi.le
    have hP : 0≤offLongRootNativeHarmonic C γ N i := by
      unfold offLongRootNativeHarmonic
      exact div_nonneg (by positivity) (by linarith)
    refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
      (good N) _ (fun _=>offLongRootNativeHarmonic C γ N i) 0 i (physicalCompleteGraph N)
      (fun G hg=>hp i hi G (by simpa using hg) a ha)).trans ?_
    exact off_long_root_stopped_const_bound (physicalCompleteOffers N) (good N)
      (offLongRootNativeHarmonic C γ N i) hP i 0 (physicalCompleteGraph N)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
