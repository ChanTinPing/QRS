module

public import CriticalQueryActualLateNativeCliqueMaskRestriction
@[expose] public section

/-! A uniform o(1) bound for every smaller induced roster, including
ones much smaller than the original critical support. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
theorem native_reference_clique_restriction_two_replica_tv {r k : ℕ} (e : Fin k↪Fin r)
    (q R₀ : ℝ) (hq : 0<q) (h1 : q<1) (hR : 3≤R₀) (hr : (r:ℝ)≤2*R₀)
    (hpU : q≤2/R₀) (hLarge : 3072/R₀≤Real.exp (-128)/2) :
    EventTVBound (mapLaw (nativeERResidualOrdinalLaw r q hq h1) (readEnumerationPairs e)).mass
      (nativeERResidualOrdinalLaw k q hq h1).mass (Real.exp 128*√(22016/R₀)) := by
  let R : Finset (Fin r) := univ
  let S := (univ : Finset (Fin k)).map e
  let M := S.powersetCard 2
  let read := nativeCliqueMaskRead e
  let proj := fun x : Finset (Fin r)→Bool =>fun i : ↥M=>x i.val
  obtain ⟨hA,hTV⟩ := native_masked_reference_visible_tf_tv r M q R₀ hq h1 hR hr hpU hLarge
  have hL : mapLaw (mapLaw (criticalReferenceTFLaw R q hq h1) proj) read =
      mapLaw (nativeERResidualOrdinalLaw r q hq h1) (readEnumerationPairs e) := by
    unfold nativeERResidualOrdinalLaw
    rw [mapLaw_composite,mapLaw_composite]
    congr 1
    funext x
    exact native_clique_mask_read_exact e x R (subset_univ _)
  have hS : mapLaw (mapLaw (criticalReferenceTFLaw S q hq h1) proj) read =
      nativeERResidualOrdinalLaw k q hq h1 := by
    rw [mapLaw_composite,←native_reference_roster_law_in_any_enumeration S k e rfl q hq h1]
    congr 1
    funext x
    exact native_clique_mask_read_exact e x S Subset.rfl
  have hV := native_small_clique_visible_law S R (subset_univ S) q hq h1 hA
  have hC := eventTVBound_pushMass hTV read
  change EventTVBound
    (mapLaw (mapLaw (criticalReferenceTFLaw R q hq h1) proj) read).mass
    (mapLaw (nativeVetoNormalizedLaw (bitField (E:=↥M) q hq.le h1.le)
      (nativeVisibleMaskGood R M) hA) read).mass _ at hC
  rwa [hL,←hV,hS] at hC

set_option maxHeartbeats 1500000 in
theorem native_true_induced_padding_two_replica_tv {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k r : ℕ}
    (hk : k≤U.card) (hr : r≤U.card) (d : V) (e : Fin k↪Fin r)
    [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    [Fintype (Fin k↪↥U)] [Nonempty (Fin k↪↥U)]
    (q R₀ ε : ℝ) (hq : 0<q) (h1 : q<1) (hR : 3≤R₀) (hr₀ : (r:ℝ)≤2*R₀)
    (hpU : q≤2/R₀) (hLarge : 3072/R₀≤Real.exp (-128)/2)
    (h : EventTVBound (nativeHostHoleLabelledLaw G U r hr d).mass
      (nativeERResidualOrdinalLaw r q hq h1).mass ε) :
    EventTVBound (nativeHostHoleLabelledLaw G U k hk d).mass
      (nativeERResidualOrdinalLaw k q hq h1).mass (ε+Real.exp 128*√(22016/R₀)) := by
  have hRead := eventTVBound_pushMass h (readEnumerationPairs e)
  change EventTVBound (mapLaw (nativeHostHoleLabelledLaw G U r hr d) (readEnumerationPairs e)).mass
    (mapLaw (nativeERResidualOrdinalLaw r q hq h1) (readEnumerationPairs e)).mass ε at hRead
  rw [native_labelled_host_restriction_exact G U hk hr d e] at hRead
  exact eventTVBound_triangle hRead (native_reference_clique_restriction_two_replica_tv e q R₀ hq h1 hR hr₀ hpU hLarge)

#print axioms native_reference_clique_restriction_two_replica_tv
end
end JSP960.CriticalQuery.FixedSample

