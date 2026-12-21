module

public import CriticalQueryActualLateNativeReferenceForestAtomPGWOptionTV
public import CriticalQueryActualLateNativeReferenceForestAtomPGWSupport
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Reference
open scoped Topology Classical
noncomputable section

set_option maxHeartbeats 650000 in
theorem native_0795_reference_cyclic_vs_canonical_pgw (A ε : ℝ) (hA : 0<A) (hε : 0<ε)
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
      EventTVBound (mapLaw (nativeReferenceCycleKeyLaw r K q hq h1) some).mass Q.mass ε := by
  obtain ⟨η,hη,hTV⟩ := native_0795_reference_pgw_option_tv (A+1) ε (by linarith) hε
  refine ⟨η,hη,?_⟩
  have hF := native_0795_canonical_pgw_failure_small A (ε/2) hA (by positivity) (by linarith only [hBig])
  filter_upwards [hTV,hF,eventually_ge_atTop (1:ℝ)] with R hTV hF hR
  intro r M q μ hq h1 hμ c δ L T W Q K hr hM hc hC hMμ hD hAtom
  have hT : (T:ℝ)≤(A+1)*R^(41/100:ℝ) := by
    have hh := Nat.ceil_lt_add_one (show 0≤A*R^(41/100:ℝ) from by positivity)
    change (T:ℝ)<_ at hh
    nlinarith only [hh,Real.one_le_rpow hR (show (0:ℝ)≤41/100 by norm_num)]
  let good := fun C : NativeLabelledCycleBlock r=>NativePGWGoodKey K C ∧ C.1.card≤T
  apply hTV r M K q μ hq h1 hr hM hμ hc hC hMμ hD Q good
  · intro C hGC
    obtain ⟨hG,hSize⟩ := hGC
    exact ⟨hG,(Nat.cast_le.mpr hSize).trans hT,hAtom C hG hSize⟩
  · exact (native_cyclic_canonical_pgw_good_failure r W T L μ hμ).trans (hF r L μ hμ hr hMμ)

#print axioms native_0795_reference_cyclic_vs_canonical_pgw
end
end JSP960.CriticalQuery.FixedSample
