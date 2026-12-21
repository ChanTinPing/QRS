module

public import TrueFourCycleLongInjectiveAcceptedHarmonic
public import TrueFourCycleIndependentOffShortNativeExactIntegratedTail
public import BookPrivateCavitySameMStaticTrueDegreeGateHostGoodMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDriftBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.BookPrivateCavity
open JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.TerminalInvariants
open scoped Classical BigOperators Topology Interval
noncomputable section

/-- End use on the exact original one-orientation score. The existing
score already doubles it; the physical six-role *ordered* comparison
does not introduce a second doubling. A local uniform harmonic
price suffices over the same accepted trace and same dial. -/
theorem longInjective_native_retained_harmonic_tail
    (good : ℕ→ℕ→Graph→Prop) (depth : ℕ→ℕ→ℕ)
    (A : ℕ→ℕ→Graph→Finset DegreeGateHostMarkedObject)
    (grad : ℕ→ℕ→Graph→Edge→ℝ) (budget : ℕ→ℝ) (hNN : ∀ N,0≤budget N)
    (hLimit : Tendsto (fun N=>budget N*Real.log (N:ℝ)) atTop (𝓝 0))
    (hLocal : ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ G,good N i G→∀ b∈Icc (0:ℝ) 1,
      |offNativeRetainedDialScore N (depth N i) G (A N i G) (grad N i G) b|≤
        budget N*(1/Real.sqrt (sharedBFLD N i)))
    (hGuard : Tendsto (fun N=>prob (independentOffPrefixLaw N)
      (fun w=>decide (¬traceGood (good N) 0 (physicalCompleteGraph N) w))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈range (lowerCommonSteps N), ∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (depth N i) G (A N i G) (grad N i G) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  let P (N i : ℕ) := budget N*(1/Real.sqrt (sharedBFLD N i))
  have hP (N i : ℕ) : 0≤P N i := mul_nonneg (hNN N) (one_div_nonneg.mpr (Real.sqrt_nonneg _))
  refine off_short_native_retained_lower_tail good depth A grad P ?_ ?_ hGuard ε hε
  · filter_upwards [hLocal] with N hN
    intro i hi b hb
    apply le_trans _ (degree_gate_guarded_mean_const_le (physicalCompleteOffers N)
      (good N) (P N i) (hP N i) i 0 (physicalCompleteGraph N))
    apply degree_gate_guarded_mean_mono_terminal
    intro G hG
    exact hN i hi G (by simpa only [zero_add] using hG) b hb
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hLimit
    · exact Filter.Eventually.of_forall (fun N=>div_nonneg
        (sum_nonneg (fun i _=>hP N i)) (Real.rpow_nonneg (by positivity) _))
    · filter_upwards [eventually_ge_atTop (12:ℕ)] with N hN
      have H := longInjective_accepted_harmonic N hN
      have hPos : 0<(N:ℝ)^(3/2:ℝ) := Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _
      refine (div_le_iff₀ hPos).mpr ?_
      unfold P
      rw [←Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left H (hNN N)).trans_eq (by ring)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
