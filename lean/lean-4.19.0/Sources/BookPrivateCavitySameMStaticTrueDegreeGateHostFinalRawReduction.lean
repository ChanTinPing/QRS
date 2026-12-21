module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostAnnealedActual
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalNoiseRate
public import TerminalDegreeLateEnergyCriticalTail
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Real Finset Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.CriticalQuery JSP960.CriticalQuery.Predictable JSP960.CriticalQuery.FixedSample
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival JSP960.BookSingleSurvival.GlobalRankLaw JSP960.CodegreeMomentAssembly
open scoped Classical Topology BigOperators
noncomputable section

/-- The sole remaining stochastic-cavity input is the actual pointwise raw
generator, not an HQ variance assumption and not a host-probability proxy. -/
def degreeGatePointwiseRawRate (a ν : ℝ) (r : ℕ) : Prop :=
  ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ G,degreeGateStrongPrefix N r a i G →
    ∀ base : Offer,∀ e∈G.toFinset,
      |degreeGatePhysicalRawDrift N G base e|≤
      (N:ℝ)^ν*(√(sharedBFLD N i))⁻¹*
        (if i<nativeDegreeGridEarly N then 1 else nativeDegreeMovingStripe N i)

set_option maxHeartbeats 900000 in
theorem degree_gate_finish_prefix_from_pointwise_raw {a v : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) (hv : 0<v) (hvγ : v≤canonicalBFLGamma/1000000)
    (hRaw : ∀ r : ℕ,degreeGatePointwiseRawRate a (1000*v) r) (base : Offer) :
    Tendsto (fun n : ℕ=>lateDegreeNativePrefixTail a base n ((n:ℝ)^((3:ℝ)/2+1/40960)/4))
      atTop (𝓝 0) := by
  let ν := 1000*v
  let c := a/12
  have hc : 0<c := by dsimp [c]; linarith
  have hν : 0<ν := by dsimp [ν]; positivity
  have haη : a≤2*sharedCutEta := haγ.le.trans (by norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta])
  have hca : 6*c≤a := by dsimp [c]; linarith
  have hcm : 6*c≤1/2 := by
    have H : 2*sharedCutEta≤1/2 := by norm_num [sharedCutEta]
    exact hca.trans (haη.trans H)
  obtain ⟨r,hStrong⟩ := degree_gate_strong_prefix_base_loss hc hca (hca.trans haη) hcm 1 (by norm_num)
  have hNoise := degree_gate_actual_prefix_noise_rate_from_stripe ha hv
    (show a/4≤2*sharedCutEta by linarith [haη,ha]) (show v≤canonicalBFLGamma/10000 by
      exact hvγ.trans (by norm_num [canonicalBFLGamma,canonicalBFLM]))
  have hMean := degree_gate_actual_annealed_raw_rate hc hca haη hcm hν
  have hν16 : 16*v≤ν := by dsimp [ν]; linarith
  have hGridExp : 2*ν≤(1:ℝ)/1000000 := by
    dsimp [ν]
    norm_num [canonicalBFLGamma,canonicalBFLM] at hvγ
    linarith
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := ((tendsto_rpow_neg_atTop (show (0:ℝ)<1 by norm_num)).comp hCast).const_mul 2
  have h2 := (native_degree_grid_budget_small 100 (2*ν) (by norm_num) hGridExp).const_mul 4
  have hsum := h1.add h2
  simp only [mul_zero,add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum ?_ ?_
  · apply Eventually.of_forall
    intro n
    exact sum_nonneg fun r hr=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg r hr)
      (by unfold bit; split <;> norm_num)
  · filter_upwards [hStrong, hNoise,hMean,hRaw r,degree_gate_actual_schedule_physical ha,
      eventually_ge_atTop (12:ℕ)] with N hStrong hNoise hMean hRaw hSchedule hN
    let H := lowerCommonSteps N
    let T := physicalCompleteOffers N
    let G := physicalCompleteGraph N
    let A := degreeGateStrongPrefix N r a
    let C := (N:ℝ)^ν
    let B := (N:ℝ)^((3:ℝ)/2+1/40960)
    have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hC : 1≤C := Real.one_le_rpow hN1 hν.le
    have hB : 0<B := Real.rpow_pos_of_pos hN0 _
    have hBudget := hSchedule r base C hC
      (fun i hi g hg t ht=>(hNoise r i g hg base t ht).trans (by
        rw [mul_comm C]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hν16) (by positivity)))
      (fun i hi g hg e he=>by
        have H := hRaw i hi g hg base e he
        have hζ : nativeDegreeMovingStripe N i=nativeDegreeGridStripe N/(√(N:ℝ)*sharedBFLp N i) := by
          unfold nativeDegreeMovingStripe nativeDegreeGridStripe
          rw [degree_gate_moving_stripe_factor N canonicalBFLM i canonicalBFLGamma (by omega)
            (native_degree_grid_p_pos hN hi.le)]
          unfold sharedBFLD
          rw [sqrt_mul hN0.le,sqrt_sq (native_degree_grid_p_pos hN hi.le).le,mul_div_assoc]
        simpa only [hζ] using H)
      (fun i hi _=>hMean r i hi.le base)
    have hTail := degree_gate_strong_prefix_tail N r a base (B/4) (div_pos hB (by norm_num))
    have hLe := hTail.trans (add_le_add hStrong (div_le_div_of_nonneg_right hBudget
      (div_nonneg hB.le (by norm_num))))
    refine hLe.trans_eq ?_
    dsimp only [Function.comp_def]
    have hC' : 100*C^2=100*(N:ℝ)^(2*ν) := by
      unfold C
      rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]
      congr 2; norm_num; ring
    rw [hC']
    ring

theorem degree_gate_finish_actual_tuned_energy_from_pointwise_raw {a v : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) (hv : 0<v) (hvγ : v≤canonicalBFLGamma/1000000)
    (hRaw : ∀ r : ℕ,degreeGatePointwiseRawRate a (1000*v) r) (base : Offer) :
    Tendsto (fun n : ℕ=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n))
      atTop (𝓝 0) :=
  native_tuned_0795_energy_bad_from_high_prob_prefix ha haγ base
    (degree_gate_finish_prefix_from_pointwise_raw ha haγ hv hvγ hRaw base)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
