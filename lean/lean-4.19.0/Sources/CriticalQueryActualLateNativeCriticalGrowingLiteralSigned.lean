module

public import CriticalQueryActualLateNativeCriticalGrowingPaddedSigned
public import CriticalQueryActualLateNativeCriticalNominalLiteral
@[expose] public section

/-! The same raw finite sample, averaged over the actual terminal law.
The pointwise premise permits arbitrary host-measurable selection of size. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

abbrev nativeGrowingNominalSampleCap (n : ℕ) : ℕ :=
  nativeNominalCriticalSize n ((n:ℝ)^(1/10240:ℝ)/8)

set_option maxHeartbeats 4300000 in
theorem native_0795_annealed_explicit_growing_padded_tv (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
    ∀ k : (m : ℕ)→OriginalRank m→ℕ,
    (∀ z : OriginalRank n,k n z≤nativeGrowingNominalSampleCap n) →
    halfMassL1 (nativeAdaptiveActualMixture k n) (nativeAdaptiveReferenceMixture k n)≤ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_uniform_explicit_growing_padded_tv (ε/2) (by positivity)
  filter_upwards [hTV,hb.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity)),
    eventually_ge_atTop (1:ℕ)] with n hTV hbN hn
  intro k hK
  let P := nativeRankSampleLaw n
  let A := fun z=>nativeAdaptiveActualKernel n z (k n z)
  let B := fun z=>nativeAdaptiveReferenceKernel n z (k n z)
  have hLoc (z : OriginalRank n) (hz : b n z=false) :
      EventTVBound (A z).mass (B z).mass ((fun _ : OriginalRank n=>(0:ℝ)) z+ε/2) := by
    let d : Fin n := ⟨0,hn⟩
    obtain ⟨hk,hq,h1,hLoc⟩ := hTV z hz d (k n z) (hK z)
    have hk' : k n z≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hk
    have hX := eventTVBound_pushMass hLoc (nativeCanvasLift hk')
    unfold A B
    rw [nativeAdaptiveActualKernel,nativeAdaptiveReferenceKernel,dite_eq_left ⟨hn,hk'⟩,dite_eq_left ⟨hk',hq,h1⟩]
    rw [←native_er_uniform_relabel_is_same_TF_law]
    simpa only [zero_add] using! hX
  have hMix := native_common_outer_risk P A B (b n) (fun _=>0) (ε/2)
    (fun _=>le_rfl) (by positivity) hLoc
  have hMean : pathMean (nativeFiniteOutcomeLaw P) (fun _=>0)=0 := by simp [pathMean]
  rw [hMean,add_zero] at hMix
  exact (halfMassL1_le_of_EventTV _ _ _ hMix).trans (by linarith only [hbN])

/-- Original literal process, uniform over all sizes below the growing
cap and all adjacency events. The reference edge rate is the actual host rate. -/
theorem native_0795_uniform_deletion_explicit_growing_padded (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,∀ k≤nativeGrowingNominalSampleCap n,∀ E : NativeQueryCanvas n→Prop,
      |nativeLiteralCanvasProbability n (fun g=>nativeLiteralFixedSizeActual n g k) E -
       nativeLiteralCanvasProbability n (fun g=>nativeLiteralFixedSizeReference n g k) E|≤ε := by
  filter_upwards [native_0795_annealed_explicit_growing_padded_tv ε hε] with n h
  intro k hk E
  let K := fun (m : ℕ) (_ : OriginalRank m)=>k
  unfold nativeLiteralCanvasProbability
  rw [←native_literal_terminal_canvas_event_exact,←native_literal_terminal_canvas_event_exact]
  simp_rw [native_literal_fixed_size_actual_exact,native_literal_fixed_size_reference_exact]
  change |eventProb (nativeAdaptiveActualMixture K n) E-eventProb (nativeAdaptiveReferenceMixture K n) E|≤_
  have hE := eventTV_of_halfMassL1 (nativeAdaptiveActualMixture K n) (nativeAdaptiveReferenceMixture K n)
    (univ.filter E)
  simpa only [eventProb,←sum_filter] using hE.trans (h K (fun _=>hk))

#print axioms native_0795_annealed_explicit_growing_padded_tv
#print axioms native_0795_uniform_deletion_explicit_growing_padded
end
end JSP960.CriticalQuery.FixedSample

