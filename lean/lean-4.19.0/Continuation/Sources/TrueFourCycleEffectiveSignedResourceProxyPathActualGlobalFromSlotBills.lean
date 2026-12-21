module

public import TrueFourCycleEffectiveSignedResourceProxyPathCatalogueSignedRowExact
public import TrueFourCycleEffectiveSignedResourceProxyNativeWindow
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 300000 in
/-- Literal actual slots produce precisely the catalogue-global data
consumed by the finite conditional proxy solution. Only the three
whole-roster bills are inputs; no further randomness, cutoff or
continuity hypothesis is hidden in this adapter. -/
theorem eventually_effective_proxy_actual_global_from_slot_bills :
    ∀ᶠ n : ℕ in atTop,∀ (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      let T := liveProposals (physicalCompleteOffers n) g
      let hw : ∀ j∈T,Eligible g j := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      let e := rawProxyPhysicalIncidence g T hw
      let Ξ := effectiveProxyLiteralCatalogueSources n h
      let D := lowerCommonD n
      ∀ (hit : CutEdge g→CutFace T→ℝ→ℝ),
      0<D→EffectiveProxyPrivateData Γ hit D →
      ∀ {A B R : ℝ},0≤A→0≤B →
      (∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ s∈Set.Icc (0:ℝ) (effectiveLinkPhysicalTime D u),
        (∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h
          (effectiveLinkPhysicalTime D u) s|)≤A*D*effectiveProxySafeProfile D s) →
      (∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ s∈Set.Icc (0:ℝ) (effectiveLinkPhysicalTime D u),
        (∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h s|)≤B*D) →
      (∀ u∈Set.Icc 0 (degreeGateNormHorizon D),
        let t := effectiveLinkPhysicalTime D u
        let S := fun (q : CutFace T) i=>(Real.exp (2*u)/D)*
          ((rawProxyNativeΨ n q.val i h t t + Γ.omit hit (e q i) q t*
            rawProxyNativeC n q.val i h t) / Γ.survive hit (e q i) t)
        (∑ a,|rawProxySlotRow e S a|)≤R*Real.exp u) →
      EffectiveProxyGlobalSource g T hw hit D R (4*B) (A+2*B) Ξ.1 Ξ.2 := by
  filter_upwards [eventually_native_raw_proxy_source_slots_continuous] with n hN
  intro h g T hw Γ e Ξ D hit hD hData A B R hA hB hActive hNeutral hSigned
  have hComp (q : Offer) (i : Fin 3) (t : ℝ) :
      Continuous (fun s : ℝ => rawProxyNativeΨ n q i h t s) := by
    have hCont := (hN q i h).1.comp
      ((continuous_const (y:=t)).prodMk (continuous_id : Continuous (fun s : ℝ => s)))
    exact hCont
  have hψ (t : ℝ) (a : CutEdge g) (q : CutFace T) : Continuous (fun s=>Ξ.1 t s a q) := by
    change Continuous (fun s=>rawProxyNativeΨ n q.val (effectiveProxyPhysicalSlotIndex g T hw a q) h t s)
    exact hComp q.val (effectiveProxyPhysicalSlotIndex g T hw a q) t
  have hc (a : CutEdge g) (q : CutFace T) : Continuous (fun s=>Ξ.2 s a q) := by
    change Continuous (rawProxyNativeC n q.val (effectiveProxyPhysicalSlotIndex g T hw a q) h)
    exact (hN q.val (effectiveProxyPhysicalSlotIndex g T hw a q) h).2
  refine effective_proxy_global_from_roster g T hw hit hD hA hB Ξ.1 Ξ.2 hψ hc ?_ ?_ ?_ ?_ ?_
  · intro u hu _ _ a q
    exact ⟨((hData.bounds u hu a).2.2 q).2.2.1.le,((hData.bounds u hu a).2.2 q).2.2.2⟩
  · intro u hu _ _ a
    exact (hData.bounds u hu a).1
  · intro u hu s hs
    let t := effectiveLinkPhysicalTime D u
    refine le_trans (le_of_eq ((effective_proxy_physical_incidence_transpose g T hw
      (fun a q=>|Ξ.1 t s a q|)).symm.trans
      (effective_proxy_physical_slot_incidence_transpose g T hw (fun a q=>|Ξ.1 t s a q|)))) ?_
    refine le_trans (le_of_eq ?_) (hActive u hu s hs)
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i _
    exact congrArg abs (effective_proxy_literal_sources_at_slot n h t s q i).1
  · intro u hu s hs
    refine le_trans (le_of_eq ((effective_proxy_physical_incidence_transpose g T hw
      (fun a q=>|Ξ.2 s a q|)).symm.trans
      (effective_proxy_physical_slot_incidence_transpose g T hw (fun a q=>|Ξ.2 s a q|)))) ?_
    refine le_trans (le_of_eq ?_) (hNeutral u hu s hs)
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro i _
    exact congrArg abs (effective_proxy_literal_sources_at_slot n h s s q i).2
  · intro u hu _ t
    let S := fun (q : CutFace T) i=>(Real.exp (2*u)/D)*
      ((rawProxyNativeΨ n q.val i h t t+Γ.omit hit (e q i) q t*rawProxyNativeC n q.val i h t)/
        Γ.survive hit (e q i) t)
    have hExact (a : CutEdge g) :
        rawProxySlotRow e S a= ∑ q∈Γ.offers a,(Real.exp (2*u)/D)*
          ((Ξ.1 t t a q+Γ.omit hit a q t*Ξ.2 t a q)/Γ.survive hit a t) := by
      refine effective_proxy_catalogue_signed_slot_row_exact g T hw a (fun q =>
        (Real.exp (2*u)/D)*((Ξ.1 t t a q+Γ.omit hit a q t*Ξ.2 t a q)/Γ.survive hit a t)) S ?_
      intro q i hi
      have h := effective_proxy_literal_sources_at_slot n h t t q i
      change e q i=a at hi
      change Ξ.1 t t (e q i) q=_ ∧ Ξ.2 t (e q i) q=_ at h
      unfold S
      rw [←h.1,←h.2,hi]
    refine le_trans (le_of_eq ?_) (hSigned u hu)
    apply sum_congr rfl
    intro a _
    exact congrArg abs (hExact a).symm

#print axioms eventually_effective_proxy_actual_global_from_slot_bills
end
end JSP960.TrueFourCycle
