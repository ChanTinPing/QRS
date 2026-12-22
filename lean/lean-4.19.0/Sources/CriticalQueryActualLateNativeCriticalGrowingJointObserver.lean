module

public import CriticalQueryActualLateNativeCriticalGrowingLiteralSigned
public import CriticalQueryActualLateNativeQueryObservationScope
@[expose] public section

/-! One experiment compares the actual host together with its hidden-address
adjacency report. Any subsequent finite randomized decision rule, including an
adaptive query policy, inherits the same growing-cap TV bound. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization FIFO Reference JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

def nativeGrowingJointAdjacency (n : ℕ) (k : OriginalRank n→ℕ) (ref : Bool) :
    FiniteLaw (Finset (Fin n×Fin n) × NativeQueryCanvas n) :=
  applyFiniteRandomKernel (nativeFiniteOutcomeLaw (nativeRankSampleLaw n)) (fun z=>
    mapLaw ((if ref then nativeAdaptiveReferenceKernel else nativeAdaptiveActualKernel) n z (k z))
      (fun x=>(nativeFullTerminalPairs n z,x)))

set_option maxHeartbeats 4300000 in
theorem native_0795_growing_joint_actual_host_tv (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop,
    ∀ k : OriginalRank n→ℕ,
    (∀ z,k z≤nativeGrowingNominalSampleCap n) →
    halfMassL1 (nativeGrowingJointAdjacency n k false) (nativeGrowingJointAdjacency n k true)≤ε := by
  obtain ⟨b,hb,hTV⟩ := native_0795_uniform_explicit_growing_padded_tv (ε/2) (by positivity)
  filter_upwards [hTV,hb.eventually (eventually_le_nhds (show (0:ℝ)<ε/2 by positivity)),
    eventually_ge_atTop (1:ℕ)] with n hTV hbN hn
  intro k hK
  let P := nativeRankSampleLaw n
  let KA := fun z=>nativeAdaptiveActualKernel n z (k z)
  let KB := fun z=>nativeAdaptiveReferenceKernel n z (k z)
  let addHost := fun z (x : NativeQueryCanvas n)=>(nativeFullTerminalPairs n z,x)
  let A := fun z=>mapLaw (KA z) (addHost z)
  let B := fun z=>mapLaw (KB z) (addHost z)
  have hLoc (z : OriginalRank n) (hz : b n z=false) :
      EventTVBound (A z).mass (B z).mass ((fun _ : OriginalRank n=>(0:ℝ)) z+ε/2) := by
    let d : Fin n := ⟨0,hn⟩
    obtain ⟨hk,hq,h1,hLoc⟩ := hTV z hz d (k z) (hK z)
    have hk' : k z≤n := by simpa only [Finset.card_univ,Fintype.card_fin] using hk
    have hX := eventTVBound_pushMass hLoc (nativeCanvasLift hk')
    have hLocal : EventTVBound (KA z).mass (KB z).mass (ε/2) := by
      unfold KA KB
      rw [nativeAdaptiveActualKernel,nativeAdaptiveReferenceKernel,dite_eq_left ⟨hn,hk'⟩,dite_eq_left ⟨hk',hq,h1⟩]
      rw [←native_er_uniform_relabel_is_same_TF_law]
      exact hX
    simpa only [zero_add] using! eventTVBound_pushMass hLocal (addHost z)
  have hMix := native_common_outer_risk P A B (b n) (fun _=>0) (ε/2)
    (fun _=>le_rfl) (by positivity) hLoc
  have hMean : pathMean (nativeFiniteOutcomeLaw P) (fun _=>0)=0 := by simp [pathMean]
  rw [hMean,add_zero] at hMix
  exact (halfMassL1_le_of_EventTV _ _ _ hMix).trans (by linarith only [hbN])

theorem native_0795_growing_uniform_randomized_observer_tv (ε : ℝ) (hε : 0<ε)
    (Y : ℕ→Type*) [∀ n,Fintype (Y n)] [∀ n,DecidableEq (Y n)] :
    ∀ᶠ n : ℕ in atTop,∀ k : OriginalRank n→ℕ,
    (∀ z,k z≤nativeGrowingNominalSampleCap n) →
    ∀ K : (Finset (Fin n×Fin n) × NativeQueryCanvas n)→FiniteLaw (Y n),
    halfMassL1 (applyFiniteRandomKernel (nativeGrowingJointAdjacency n k false) K)
      (applyFiniteRandomKernel (nativeGrowingJointAdjacency n k true) K)≤ε := by
  filter_upwards [native_0795_growing_joint_actual_host_tv ε hε] with n h
  intro k hk K
  exact (mass_l1_common_random_kernel_contracts _ _ K).trans (h k hk)

#print axioms native_0795_growing_joint_actual_host_tv
#print axioms native_0795_growing_uniform_randomized_observer_tv
end
end JSP960.CriticalQuery.FixedSample

