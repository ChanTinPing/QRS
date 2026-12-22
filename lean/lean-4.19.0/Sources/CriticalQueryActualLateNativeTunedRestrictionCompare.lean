module

public import CriticalQueryActualLateNativeTunedRestrictionVeto
public import CriticalQueryActualLateNativeTunedRestriction
public import CriticalQueryActualLateNativeTFLabels
@[expose] public section

/-! Finite positional projection and honest reference veto error.
The retained set does not need to be random or independent of the
fixed host, but it is a predetermined set of ordinal output slots. -/
namespace JSP960.CriticalQuery.FixedSample
open Finset Predictable Poissonization Reference
open scoped Classical
noncomputable section

set_option maxHeartbeats 3000000 in
theorem native_reference_roster_restriction_tv {r k : ℕ} (e : Fin k↪Fin r)
    (q : ℝ) (hq : 0<q) (h1 : q<1) :
    let S := (univ : Finset (Fin k)).map e
    let _R := (univ : Finset (Fin r))
    let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
    EventTVBound
      (mapLaw (nativeERResidualOrdinalLaw r q hq h1) (readEnumerationPairs e)).mass
      (nativeERResidualOrdinalLaw k q hq h1).mass
      (((r-k:ℕ):ℝ)*(r.choose 2:ℝ)*q^3/eventProb P (erTriangleFree S)) := by
  intro S R P
  have hSS : S⊆R := subset_univ _
  have hS (i : Fin k) : e i∈S := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  let read (w : Finset (Fin r)→Bool) := readEnumerationPairs e
    (literalInducedPairs (referenceRosterGraph S w) S)
  have hPure : mapLaw (criticalReferenceTFLaw S q hq h1) read=nativeERResidualOrdinalLaw k q hq h1 :=
    native_reference_roster_law_in_any_enumeration S k e rfl q hq h1
  have hRestr : mapLaw (nativeERResidualOrdinalLaw r q hq h1) (readEnumerationPairs e)=
      mapLaw (criticalReferenceTFLaw R q hq h1) read := by
    unfold nativeERResidualOrdinalLaw
    rw [mapLaw_composite]
    congr 1
    funext w
    ext ij
    obtain ⟨i,j⟩ := ij
    simp only [read,readEnumerationPairs,mem_filter,mem_univ,true_and]
    simp only [literalInducedPairs,mem_filter,mem_product]
    simp [referenceRosterGraph,hS]
  have h := native_reference_nested_veto_tv S R hSS q hq h1
  dsimp only at h
  have hEdge : R.card.choose 2=r.choose 2 := by simp [R]
  have hD : (R\S).card=r-k := by rw [card_sdiff_of_subset hSS]; simp [R,S]
  rw [hEdge,hD] at h
  rw [hRestr,←hPure]
  intro E
  have hL := (eventTV_of_halfMassL1 (mapLaw (criticalReferenceTFLaw S q hq h1) read)
    (mapLaw (criticalReferenceTFLaw R q hq h1) read) E).trans
    ((halfMassL1_mapLaw_contraction _ _ read).trans h)
  rw [abs_sub_comm]
  exact hL

theorem native_query_tv_after_positional_restriction {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) {k r : ℕ}
    (hk : k≤U.card) (hr : r≤U.card) (d : V) (e : Fin k↪Fin r)
    [Fintype (Fin r↪↥U)] [Nonempty (Fin r↪↥U)]
    [Fintype (Fin k↪↥U)] [Nonempty (Fin k↪↥U)]
    (q : ℝ) (hq : 0<q) (h1 : q<1) (ε : ℝ)
    (h : EventTVBound (nativeHostHoleLabelledLaw G U r hr d).mass
      (nativeERResidualOrdinalLaw r q hq h1).mass ε) :
    let S := (univ : Finset (Fin k)).map e
    let P := bitField (E:=Finset (Fin r)) q hq.le h1.le
    EventTVBound (nativeHostHoleLabelledLaw G U k hk d).mass
      (nativeERResidualOrdinalLaw k q hq h1).mass
      (ε+((r-k:ℕ):ℝ)*(r.choose 2:ℝ)*q^3/eventProb P (erTriangleFree S)) := by
  have hR := eventTVBound_pushMass h (readEnumerationPairs e)
  change EventTVBound (mapLaw (nativeHostHoleLabelledLaw G U r hr d) (readEnumerationPairs e)).mass
    (mapLaw (nativeERResidualOrdinalLaw r q hq h1) (readEnumerationPairs e)).mass ε at hR
  rw [native_labelled_host_restriction_exact G U hk hr d e] at hR
  exact eventTVBound_triangle hR (native_reference_roster_restriction_tv e q hq h1)

#print axioms native_query_tv_after_positional_restriction
end
end JSP960.CriticalQuery.FixedSample

