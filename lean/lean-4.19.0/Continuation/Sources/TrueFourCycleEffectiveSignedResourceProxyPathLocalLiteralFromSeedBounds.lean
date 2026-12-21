module

public import TrueFourCycleEffectiveSignedResourceProxyPathCatalogueActualSlots
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalEnvelope
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.PrefixMixture
open Set Filter Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

/-- All unbounded-time continuity and live-row issues in LocalSource
are accounted for. Its only remaining quantitative hypothesis is the
physical pointwise active and passive envelope for literal slots. -/
theorem effective_proxy_local_literal_from_seed_bounds :
    ∀ᶠ n : ℕ in atTop,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let T := liveProposals (physicalCompleteOffers n) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      let D := lowerCommonD n
      let Ξ := effectiveProxyLiteralCatalogueSources n h
      ∀ a : ℝ,0≤a→NativeTerminalEndpoint n a (physicalCompleteOffers n) g →
      ∀ A : ℝ,0≤A→(2*A)/D≤1/8 →
      (∀ q : CutFace T,∀ i : Fin 3,∀ t∈Icc (0:ℝ) 1,∀ s∈Icc 0 t,
        |rawProxyNativeΨ n q.val i h t s|≤A/D^2*effectiveProxySafeProfile D s) →
      (∀ q : CutFace T,∀ i : Fin 3,∀ s∈Icc (0:ℝ) 1,
        |rawProxyNativeC n q.val i h s|≤A/D^2) →
      EffectiveProxyLocalSource Γ D (6*A) Ξ.1 Ξ.2 := by
  classical
  filter_upwards [eventually_native_raw_proxy_source_slots_continuous,
    native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with n hC hNum hn
  intro h g T hw Γ D Ξ a ha hHost A hA hSmall hΨ hC₀
  have hD : 1≤D := hNum.1
  have hRows (e : CutEdge g) : ((Γ.offers e).card:ℝ)≤2*D := by
    unfold Γ
    rw [degree_gate_physical_offers_card_exact g T hw e]
    have hN : (1:ℝ)≤n := by exact_mod_cast hn
    have hδ : (n:ℝ)^(-a)≤1 := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hN (neg_nonpos.mpr ha)
    have H := (abs_le.mp (hHost.live e.val e.property)).2
    have HH := mul_le_mul_of_nonneg_right hδ (show 0≤D by linarith)
    change (↑(edgeHitChoices T e.val).card:ℝ)-D ≤ (n:ℝ)^(-a)*D at H
    linarith only [H,HH]
  let i (e : CutEdge g) (q : CutFace T) := effectiveProxyPhysicalSlotIndex g T hw e q
  have hψc (e : CutEdge g) (q : CutFace T) :=
    (hC q.val (i e q) h).1
  have hc (e : CutEdge g) (q : CutFace T) :=
    (hC q.val (i e q) h).2
  exact effective_proxy_local_from_physical_seed_envelope Γ hD hA hSmall hRows
    Ξ.1 Ξ.2 hψc hc
    (fun t ht s hs e q=>hΨ q (i e q) t ht s hs)
    (fun s hs e q=>hC₀ q (i e q) s hs)

#print axioms effective_proxy_local_literal_from_seed_bounds
end
end JSP960.TrueFourCycle
