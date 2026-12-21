module

public import CriticalQueryActualLateNativeCyclicPGWAveragePacket
public import CriticalQueryActualLateNativeCyclicPGWCleanPacketLaw
public import CriticalQueryExactMarkTV
@[expose] public section

/-! Compose the literal planted-tape law, the clean physical canvas,
and the canonical labelled PGW canvas. Rejected packets are paid
exactly once for this projection. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO Reference
open scoped Classical Topology
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem native_cyclic_canvas_bare_key {r : ℕ} (x : NativeQueryCanvas r) :
    (nativeCyclicCanvasOptionKey x).getD (nativeCycleKeyFromPairs r ∅)=nativeCyclicKeyOfCanvas x := by
  cases x <;> rfl

set_option maxHeartbeats 4500000 in
theorem native_clean_packet_raw_to_physical_key
    (G : SimpleGraph V) [DecidableRel G.Adj] (r H : ℕ) (hr : r≤Fintype.card V) (d : V)
    (a : Finset V→ℝ) (ha : ∀ C,0≤a C)
    (good : ForestCorePacket V→Prop) [DecidablePred good]
    (hg : ∀ w,good w→(nativePacketSeed w).card≤r) :
    let P := piLaw (fun C=>window (a C) (ha C) 2)
    ∀ hp : 0<eventProb P good,
    let Y := forestCorePlantedDecoratedTapeLaw G a ha r hr H
    let N := nativeCyclicPhysicalCanvas (nativeCyclicLawOnGood P good hp) G
      (fun w=>nativePacketSeed w.val) r H hr d
    EventTVBound (applyFiniteRandomKernel Y (nativeCyclicTapeKeyPlacement G r hr d H)).mass
      (mapLaw N nativeCyclicKeyOfCanvas).mass (eventProb P (fun w=>¬good w)) := by
  intro P hp Y N
  have h := native_labelled_planted_key_vs_legal_packet_canvas G r H hr d a ha good hg hp
  have hT : EventTVBound (applyFiniteRandomKernel Y (nativeCyclicTapeKeyPlacement G r hr d H)).mass _ _ :=
    fun B=>(eventTV_of_halfMassL1 _ _ B).trans h
  unfold N nativeCyclicPhysicalCanvas
  rw [native_prob_kernel_map_out]
  simp_rw [native_prob_kernel_map_out]
  exact hT

set_option maxHeartbeats 2700000 in
theorem native_ideal_canvas_option_to_bare_pgw
    {r W H L : ℕ} {μ : ℝ} {hμ : 0≤μ} {e : ℝ}
    (N : FiniteLaw (NativeQueryCanvas r))
    (h : EventTVBound (mapLaw N nativeCyclicCanvasOptionKey).mass
      (nativeCyclicCanonicalPgwWithFailure r W H L μ hμ).mass e) :
    EventTVBound (mapLaw N nativeCyclicKeyOfCanvas).mass
      (nativeCyclicCanonicalPgw r W H L μ hμ).mass e := by
  let f := fun x : Option (NativeLabelledCycleBlock r)=>x.getD (nativeCycleKeyFromPairs r ∅)
  have hP := eventTVBound_pushMass h f
  change EventTVBound (mapLaw (mapLaw N nativeCyclicCanvasOptionKey) f).mass
    (mapLaw (nativeCyclicCanonicalPgwWithFailure r W H L μ hμ) f).mass e at hP
  rw [mapLaw_composite] at hP
  have he : f ∘ nativeCyclicCanvasOptionKey=nativeCyclicKeyOfCanvas :=
    funext native_cyclic_canvas_bare_key
  exact he ▸ hP

#print axioms native_clean_packet_raw_to_physical_key
#print axioms native_ideal_canvas_option_to_bare_pgw
end
end JSP960.CriticalQuery.FixedSample

