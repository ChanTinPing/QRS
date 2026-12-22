module

public import CriticalQueryActualLateNativeCriticalFromPrefixEnergy
@[expose] public section

/-! The same tuned theorem also controls the TV of the two individual
terminal-graph query kernels in probability, before any mixture. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.BookPrivateCavity
open scoped Classical Topology
noncomputable section

def nativeTunedConditionalTV (n : ℕ) (z : OriginalRank n) (t : ℝ) : ℝ :=
  halfMassL1 (nativeTunedActualKernel n z t) (nativeTunedReferenceKernel n z t)

def nativeTunedConditionalTVBad (t ε : ℝ) (n : ℕ) (z : OriginalRank n) : Bool :=
  decide (ε<nativeTunedConditionalTV n z t)

set_option maxHeartbeats 5200000 in
theorem native_0795_quenched_critical_tv_energy_bound (t ε γ : ℝ) (hε : 0<ε) (hγ : 0<γ) :
    ∀ᶠ n : ℕ in atTop,
      prob (nativeRankSampleLaw n) (nativeTunedConditionalTVBad t ε n)≤
        prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)+γ := by
  obtain ⟨b,hb,hTV⟩ := native_0795_density_tuned_labelled_tv_given_energy t ε hε
  filter_upwards [hTV,hb.eventually (eventually_le_nhds hγ),eventually_ge_atTop (1:ℕ)] with n hTV hbN hn
  let P := nativeRankSampleLaw n
  let E := nativeTunedEnergyBad (159/200) n
  let bad := fun z=>b n z || E z
  have hLoc (z : OriginalRank n) (hz : bad z=false) :
      nativeTunedConditionalTV n z t≤ε := by
    obtain ⟨hB,hE⟩ := Bool.or_eq_false_iff.mp hz
    let d : Fin n := ⟨0,hn⟩
    obtain ⟨hr,hq,h1,hh⟩ := hTV z hB hE d
    have hr' : nativeDensityTunedSize n z t≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hr
    let v : NativeTunedValidity n z t := ⟨hn,hr',hq,h1⟩
    have hX := eventTVBound_pushMass hh (nativeCanvasLift v.fits)
    unfold nativeTunedConditionalTV
    rw [nativeTunedActualKernel,nativeTunedReferenceKernel,dite_eq_left v,dite_eq_left v]
    rw [←native_er_uniform_relabel_is_same_TF_law]
    exact halfMassL1_le_of_EventTV _ _ _ hX
  have hSub : prob P (nativeTunedConditionalTVBad t ε n)≤prob P bad := by
    apply prob_mono_on
    intro z _ hz
    by_contra h
    exact (not_lt_of_ge (hLoc z (Bool.eq_false_of_not_eq_true h))) (of_decide_eq_true hz)
  exact hSub.trans ((finite_prob_or_bound P (b n) E).trans (by linarith only [hbN]))

theorem native_0795_quenched_critical_tv_given_energy (t ε : ℝ) (hε : 0<ε)
    (hU : Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)) atTop (𝓝 0)) :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedConditionalTVBad t ε n)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro γ hγ
  filter_upwards [native_0795_quenched_critical_tv_energy_bound t ε (γ/4) hε (by positivity),
    hU.eventually (eventually_le_nhds (show (0:ℝ)<γ/4 by positivity))] with n hT hU
  have hN : 0≤prob (nativeRankSampleLaw n) (nativeTunedConditionalTVBad t ε n) := by
    unfold prob
    exact sum_nonneg fun z hz=>mul_nonneg ((nativeRankSampleLaw n).weight_nonneg z hz)
      (by unfold bit; split <;> norm_num)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hN]
  linarith only [hT,hU,hγ]

theorem native_0795_quenched_critical_tv_given_prefix_tail (t ε : ℝ) (hε : 0<ε) {a : ℝ}
    (ha : 0<a) (haγ : a<canonicalBFLGamma) (base : Offer)
    (hEarly : Tendsto (fun n : ℕ=>lateDegreeNativePrefixTail a base n ((n:ℝ)^((3:ℝ)/2+1/40960)/4))
       atTop (𝓝 0)) :
    Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedConditionalTVBad t ε n)) atTop (𝓝 0) :=
  native_0795_quenched_critical_tv_given_energy t ε hε
    (native_tuned_0795_energy_bad_from_high_prob_prefix ha haγ base hEarly)

#print axioms native_0795_quenched_critical_tv_given_prefix_tail
end
end JSP960.CriticalQuery.FixedSample

