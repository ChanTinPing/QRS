module

public import CriticalQueryActualLateNativeCyclicPGWSuccessfulAtom
public import CriticalQueryActualLateNativeReferenceForestAtomPGWExactBridge
public import CriticalQueryActualLateNativeReferenceForestAtomPGWProject
@[expose] public section

namespace JSP960.CriticalQuery.FixedSample
open Predictable Reference
open Filter
open scoped Classical Topology
noncomputable section

/-- Exact labelled cyclic-key marginal of the reference residual graph,
to the common finite Poisson--GW canvas, with no atom-bound premise. -/
theorem native_0795_reference_cyclic_canonical_complete (A ε : ℝ) (hA : 0<A) (hε : 0<ε)
    (hBig : 8192/A≤ε/4) :
    ∃ η>0, ∀ᶠ R : ℝ in atTop, ∀ (r M : ℕ) (q μ : ℝ) (hq : 0<q) (h1 : q<1) (hμ : 0≤μ),
      let c := (r:ℝ)*q
      let δ := R^(-41/200:ℝ)
      let L := M-3
      let T := nativePlantedHorizon0795 A R
      let W := ⌈2*R⌉₊
      R/2≤(r:ℝ) → R^(21/100:ℝ)≤(M:ℝ) →
      δ/128≤1-c → 1-c≤3*δ → δ/128≤1-μ → |μ-c|≤η*δ →
      EventTVBound (nativeReferenceCycleKeyLaw r (nativePGWCatalog L) q hq h1).mass
        (nativeCyclicCanonicalPgw r W T L μ hμ).mass ε := by
  obtain ⟨η,hη,h⟩ := native_0795_reference_cyclic_vs_canonical_pgw_key A ε hA hε hBig
  refine ⟨η,hη,?_⟩
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with R h hR
  intro r M q μ hq h1 hμ c δ L T W hr hM hc hC hMμ hD
  have hr' : 0<r := Nat.cast_pos.mp (show (0:ℝ)<r by linarith)
  exact h r M q μ hq h1 hμ hr hM hc hC hMμ hD
    (fun C _ _=>native_pgw_exact_atom_reference_upper μ hμ C
      (native_pgw_canonical_success_atom μ hμ hr' C))

#print axioms native_0795_reference_cyclic_canonical_complete
end
end JSP960.CriticalQuery.FixedSample
