module

public import CriticalQueryActualLateNativeCriticalCompactWindow
@[expose] public section

/-! Annealed labelled comparison for any selection of the integer
sample size inside the supported compact, density-tuned window. Its
membership probability is a separate input, so choosing a deterministic
nominal centre would still require a density-window theorem. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

def nativeAdaptiveWindowBad (u v : ℝ) (n : ℕ) (z : OriginalRank n) (k : ℕ) : Bool :=
  decide (k<nativeDensityTunedSize n z u ∨ nativeDensityTunedSize n z v<k)

def nativeAdaptiveActualKernel (n : ℕ) (z : OriginalRank n) (k : ℕ) :
    FiniteLaw (NativeQueryCanvas n) :=
  if h : 0<n ∧ k≤n then
    mapLaw (nativeHostHoleLabelledLaw (terminalSampleHost n z) univ k
      (by simpa only [card_univ,Fintype.card_fin] using h.2) ⟨0,h.1⟩) (nativeCanvasLift h.2)
  else nativeCanvasInvalid n

def nativeAdaptiveReferenceKernel (n : ℕ) (z : OriginalRank n) (k : ℕ) :
    FiniteLaw (NativeQueryCanvas n) :=
  if h : k≤n ∧ 0<nativeActualTerminalQ n z ∧ nativeActualTerminalQ n z<1 then
    mapLaw (nativeERResidualOrdinalLaw k (nativeActualTerminalQ n z) h.2.1 h.2.2)
      (nativeCanvasLift h.1)
  else nativeCanvasInvalid n

def nativeAdaptiveActualMixture (k : (n : ℕ)→OriginalRank n→ℕ) (n : ℕ) :
    FiniteLaw (NativeQueryCanvas n) :=
  applyFiniteRandomKernel (nativeFiniteOutcomeLaw (nativeRankSampleLaw n))
    (fun z=>nativeAdaptiveActualKernel n z (k n z))

def nativeAdaptiveReferenceMixture (k : (n : ℕ)→OriginalRank n→ℕ) (n : ℕ) :
    FiniteLaw (NativeQueryCanvas n) :=
  applyFiniteRandomKernel (nativeFiniteOutcomeLaw (nativeRankSampleLaw n))
    (fun z=>nativeAdaptiveReferenceKernel n z (k n z))

set_option maxHeartbeats 5300000 in
theorem native_0795_annealed_adaptive_window_tv_bound (u v ε : ℝ) (hε : 0<ε)
    (k : (n : ℕ)→OriginalRank n→ℕ) :
    ∀ᶠ n : ℕ in atTop,
    halfMassL1 (nativeAdaptiveActualMixture k n) (nativeAdaptiveReferenceMixture k n)≤
      prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)+
      prob (nativeRankSampleLaw n) (fun z=>nativeAdaptiveWindowBad u v n z (k n z))+ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_compact_tuned_window_tv_given_energy u v (ε/2) (by positivity)
  filter_upwards [hTV,hb.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity)),
    eventually_ge_atTop (1:ℕ)] with n hTV hbN hn
  let P := nativeRankSampleLaw n
  let A := fun z=>nativeAdaptiveActualKernel n z (k n z)
  let B := fun z=>nativeAdaptiveReferenceKernel n z (k n z)
  let E := nativeTunedEnergyBad (159/200) n
  let W := fun z=>nativeAdaptiveWindowBad u v n z (k n z)
  let bad := fun z=>b n z || (E z || W z)
  have hLoc (z : OriginalRank n) (hz : bad z=false) :
      EventTVBound (A z).mass (B z).mass ((fun _ : OriginalRank n=>(0:ℝ)) z+ε/2) := by
    obtain ⟨hB,hE,hW⟩ : b n z=false ∧ E z=false ∧ W z=false := by
      change (b n z || (E z || W z))=false at hz
      simpa only [Bool.or_eq_false_iff] using hz
    have hs : nativeDensityTunedSize n z u≤k n z ∧ k n z≤nativeDensityTunedSize n z v := by
      unfold W nativeAdaptiveWindowBad at hW
      simpa only [decide_eq_false_iff_not,not_or,not_lt] using hW
    let d : Fin n := ⟨0,hn⟩
    obtain ⟨hk,hq,h1,hLoc⟩ := hTV z hB hE d (k n z) hs.1 hs.2
    have hk' : k n z≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hk
    have hX := eventTVBound_pushMass hLoc (nativeCanvasLift hk')
    unfold A B
    rw [nativeAdaptiveActualKernel,nativeAdaptiveReferenceKernel,dite_eq_left ⟨hn,hk'⟩,dite_eq_left ⟨hk',hq,h1⟩]
    rw [←native_er_uniform_relabel_is_same_TF_law]
    simpa only [zero_add] using! hX
  have hMix := native_common_outer_risk P A B bad (fun _=>0) (ε/2) (fun _=>le_rfl) (by positivity) hLoc
  have hBad : prob P bad≤prob P (b n)+(prob P E+prob P W) :=
    (finite_prob_or_bound P (b n) (fun z=>E z || W z)).trans
      (add_le_add_right (finite_prob_or_bound P E W) _)
  have hMean : pathMean (nativeFiniteOutcomeLaw P) (fun _=>0)=0 := by simp [pathMean]
  rw [hMean,add_zero] at hMix
  have hL := halfMassL1_le_of_EventTV _ _ _ hMix
  exact hL.trans (by change prob P bad+ε/2≤prob P E+prob P W+ε; linarith only [hBad,hbN])

theorem native_0795_annealed_adaptive_window_tv (u v : ℝ)
    (k : (n : ℕ)→OriginalRank n→ℕ)
    (hU : Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)) atTop (𝓝 0))
    (hW : Tendsto (fun n=>prob (nativeRankSampleLaw n) (fun z=>nativeAdaptiveWindowBad u v n z (k n z))) atTop (𝓝 0)) :
    Tendsto (fun n=>halfMassL1 (nativeAdaptiveActualMixture k n) (nativeAdaptiveReferenceMixture k n))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [native_0795_annealed_adaptive_window_tv_bound u v (ε/4) (by positivity) k,
    hU.eventually (eventually_le_nhds (show (0:ℝ)<ε/4 by positivity)),
    hW.eventually (eventually_le_nhds (show (0:ℝ)<ε/4 by positivity))] with n hT hU hW
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (halfMassL1_nonneg _ _)]
  linarith only [hT,hU,hW,hε]

#print axioms native_0795_annealed_adaptive_window_tv
end
end JSP960.CriticalQuery.FixedSample

