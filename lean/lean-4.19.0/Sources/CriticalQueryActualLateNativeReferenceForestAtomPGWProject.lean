module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWProduction
public import CriticalQueryActualLateNativeWholeAdjacencyTV
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Reference
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 650000 in
theorem native_0795_reference_cyclic_vs_canonical_pgw_key (A ε : ℝ) (hA : 0<A) (hε : 0<ε)
    (hBig : 8192/A≤ε/4) :
    ∃ η>0, ∀ᶠ R : ℝ in atTop, ∀ (r M : ℕ) (q μ : ℝ) (hq : 0<q) (h1 : q<1) (hμ : 0≤μ),
      let c := (r:ℝ)*q
      let δ := R^(-41/200:ℝ)
      let L := M-3
      let T := nativePlantedHorizon0795 A R
      let W := ⌈2*R⌉₊
      let Q := nativeCyclicCanonicalPgwWithFailure r W T L μ hμ
      let K := nativePGWCatalog L
      R/2≤(r:ℝ) → R^(21/100:ℝ)≤(M:ℝ) →
      δ/128≤1-c → 1-c≤3*δ → δ/128≤1-μ → |μ-c|≤η*δ →
      (∀ C,NativePGWGoodKey K C→C.1.card≤T→
        Q.mass (some C)≤referencePGWWeight r C.1.card μ (referencePGWIntensity μ L)) →
      EventTVBound (nativeReferenceCycleKeyLaw r K q hq h1).mass
        (nativeCyclicCanonicalPgw r W T L μ hμ).mass ε := by
  obtain ⟨η,hη,hT⟩ := native_0795_reference_cyclic_vs_canonical_pgw A ε hA hε hBig
  refine ⟨η,hη,?_⟩
  filter_upwards [hT] with R hT
  intro r M q μ hq h1 hμ c δ L T W Q K hr hM hc hC hMμ hD hAtom
  let P := nativeReferenceCycleKeyLaw r K q hq h1
  let f := fun x : Option (NativeLabelledCycleBlock r)=>x.getD (nativeCycleKeyFromPairs r ∅)
  have h := eventTVBound_pushMass (hT r M q μ hq h1 hμ hr hM hc hC hMμ hD hAtom) f
  change EventTVBound (mapLaw (mapLaw P some) f).mass (nativeCyclicCanonicalPgw r W T L μ hμ).mass ε at h
  rw [mapLaw_composite] at h
  change EventTVBound (mapLaw P id).mass _ _ at h
  rw [native_mapLaw_id] at h
  exact h

#print axioms native_0795_reference_cyclic_vs_canonical_pgw_key
end
end JSP960.CriticalQuery.FixedSample
