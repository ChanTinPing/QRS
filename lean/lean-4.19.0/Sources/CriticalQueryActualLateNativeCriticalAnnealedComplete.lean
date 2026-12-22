module

public import CriticalQueryActualLateNativeCriticalTunedComplete
@[expose] public section

/-! Actual rank law followed by a uniformly labelled retained sample.
At the same random sample size and measured host density, only one
probability limit remains: the terminal squared degree energy. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 4100000 in
theorem native_0795_annealed_critical_tv_energy_bound (t ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
      halfMassL1 (nativeTunedActualMixture n t) (nativeTunedReferenceMixture n t)≤
        prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)+ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_density_tuned_labelled_tv_given_energy t (ε/2) (by positivity)
  filter_upwards [hTV,hb.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity)),
    eventually_ge_atTop (1:ℕ)] with n hTV hbN hn
  let P := nativeRankSampleLaw n
  let A := fun z=>nativeTunedActualKernel n z t
  let B := fun z=>nativeTunedReferenceKernel n z t
  let E := nativeTunedEnergyBad (159/200) n
  let bad := fun z=>b n z || E z
  have hLoc (z : OriginalRank n) (hz : bad z=false) :
      EventTVBound (A z).mass (B z).mass ((fun _ : OriginalRank n=>(0:ℝ)) z+ε/2) := by
    obtain ⟨hB,hE⟩ := Bool.or_eq_false_iff.mp hz
    let d : Fin n := ⟨0,hn⟩
    obtain ⟨hr,hq,h1,hLoc⟩ := hTV z hB hE d
    have hr' : nativeDensityTunedSize n z t≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hr
    let v : NativeTunedValidity n z t := ⟨hn,hr',hq,h1⟩
    have hX := eventTVBound_pushMass hLoc (nativeCanvasLift v.fits)
    unfold A B
    rw [nativeTunedActualKernel,nativeTunedReferenceKernel,dite_eq_left v,dite_eq_left v]
    rw [←native_er_uniform_relabel_is_same_TF_law]
    simpa only [zero_add] using! hX
  have hMix := native_common_outer_risk P A B bad (fun _=>0) (ε/2) (fun _=>le_rfl) (by positivity) hLoc
  have hBad : prob P bad≤prob P (b n)+prob P E := finite_prob_or_bound P (b n) E
  have hMean : pathMean (nativeFiniteOutcomeLaw P) (fun _=>0)=0 := by simp [pathMean]
  rw [hMean,add_zero] at hMix
  have hL := halfMassL1_le_of_EventTV _ _ _ hMix
  exact hL.trans (by change prob P bad+ε/2≤prob P E+ε; linarith only [hBad,hbN])

theorem native_0795_annealed_critical_tv_given_only_energy (t : ℝ)
    (hU : Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)) atTop (𝓝 0)) :
    Tendsto (fun n=>halfMassL1 (nativeTunedActualMixture n t) (nativeTunedReferenceMixture n t))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [native_0795_annealed_critical_tv_energy_bound t (ε/4) (by positivity),
    hU.eventually (eventually_le_nhds (show (0:ℝ)<ε/4 by positivity))] with n hT hE
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (halfMassL1_nonneg _ _)]
  linarith only [hT,hE,hε]

#print axioms native_0795_annealed_critical_tv_energy_bound
#print axioms native_0795_annealed_critical_tv_given_only_energy
end
end JSP960.CriticalQuery.FixedSample

