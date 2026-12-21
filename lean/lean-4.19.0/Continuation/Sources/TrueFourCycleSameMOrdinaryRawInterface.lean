module

public import TrueFourCycleSameMNormalizedSectorFacade
public import TrueFourCycleHigherOffNativeAllBinsEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly
open scoped Topology Classical BigOperators
noncomputable section

def prefixIndependentOffOrdered (n : ℕ) (G : Graph) : ℝ :=
  cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n) G (nativePrefixMeanDensity n G))

theorem sameM_ordinary_off_ordered_normalization (n : ℕ) (G : Graph) :
    prefixIndependentOffNormalized n G =
      prefixIndependentOffOrdered n G/(8*nativeC4DensityCapacity n (nativePrefixMeanDensity n G)) :=
  rfl

/-- A convenient nonsymmetric raw target for the remaining ordinary
    sector. The lower capacity needed for conversion is from the
    previously checked true forecast guard at the very same cut. -/
theorem sameM_native_independent_off_lower_of_ordered_raw
    (hRaw : Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixIndependentOffOrdered n (host (physicalCompleteGraph n) w) <
        -((n:ℝ)^(3/2:ℝ)/512)))) atTop (𝓝 0)) :
    Tendsto (fun n=>prob
      (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixIndependentOffNormalized n (host (physicalCompleteGraph n) w)< -(1/2:ℝ))))
      atTop (𝓝 0) := by
  have hLim := hRaw.add higher_off_actual_native_keep_negligible
  rw [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall ?_) ?_ hLim
  · intro n
    unfold prob
    exact sum_nonneg fun w hw=>mul_nonneg ((prefixLaw _ _ _).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num)
  · filter_upwards [eventually_higher_off_native_density_and_capacity,eventually_ge_atTop (1:ℕ)] with n hC hn
    let g := physicalCompleteGraph n
    let Q := prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) g
    let F (w : PrefixTrace (lowerCommonSteps n)) :=
      decide (prefixIndependentOffOrdered n (host g w) < -((n:ℝ)^(3/2:ℝ)/512))
    let A (w : PrefixTrace (lowerCommonSteps n)) := !higherOffNativeKeep n w
    change prob Q _ ≤ prob Q F+prob Q A
    refine (prob_mono_on Q _ (fun w=>F w||A w) ?_).trans (finite_prob_or_bound Q F A)
    intro w _ hb
    have H : prefixIndependentOffNormalized n (host g w)< -(1/2:ℝ) := of_decide_eq_true hb
    by_cases hk : higherOffNativeKeep n w=true
    · have hKeep := hk
      simp only [higherOffNativeKeep,Bool.and_eq_true,decide_eq_true_eq] at hKeep
      have hCan : Canonical (host g w) := actual_accepted_prefix_host_canonical _ _
        (fun e he=>((completeInitial_mem n e.1 e.2).mp he).1)
      have hC' := (hC _ hCan hKeep.2).2.2
      have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      have hX : 0<(n:ℝ)^(3/2:ℝ) := Real.rpow_pos_of_pos hN _
      have hp : 0<8*nativeC4DensityCapacity n (nativePrefixMeanDensity n (host g w)) := by
        linarith only [hC',hX]
      rw [sameM_ordinary_off_ordered_normalization] at H
      have hR := (div_lt_iff₀ hp).mp H
      have hF : F w=true := decide_eq_true (by linarith only [hR,hC'])
      simp only [hF,Bool.true_or]
    · have hA : A w=true := by simp [A,Bool.eq_false_iff.mpr hk]
      simp only [hA,Bool.or_true]

theorem sameM_native_independent_off_raw_rank_law (n : ℕ) :
    prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>decide
      (cycleFold (nativeRimIndependentOff (n:=n) (physicalCompleteOffers n)
        (t4ActualPrefixHost n r) (nativeC4PrefixPredictedDensity n r)) < -((n:ℝ)^(3/2:ℝ)/512))) =
    prob (prefixLaw (physicalCompleteOffers n) (lowerCommonSteps n) (physicalCompleteGraph n))
      (fun w=>decide (prefixIndependentOffOrdered n (host (physicalCompleteGraph n) w) <
        -((n:ℝ)^(3/2:ℝ)/512))) :=
  rank_accepted_prefix_probability (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n) (completeInitial_nodup n)
    (fun w=>decide (prefixIndependentOffOrdered n (host (physicalCompleteGraph n) w) <
      -((n:ℝ)^(3/2:ℝ)/512)))

end
end JSP960.TrueFourCycle
