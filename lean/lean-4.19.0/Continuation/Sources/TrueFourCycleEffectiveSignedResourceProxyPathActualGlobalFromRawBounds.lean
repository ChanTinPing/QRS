module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedFinalRawSlots
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival.Timeline JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- Exact final carrier splice: a mixed absolute and an equal-time
signed grouping bill on the same actual slots suffice, with the
coarse mixed term never substituted for the signed term. -/
theorem eventually_effective_proxy_actual_global_from_raw_bounds :
    ∀ᶠ n : ℕ in atTop,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let T := liveProposals (physicalCompleteOffers n) g
      let hw : ∀ j∈T,Eligible g j := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      let Ξ := effectiveProxyLiteralCatalogueSources n h
      let D := lowerCommonD n
      ∀ (hit : CutEdge g→CutFace T→ℝ→ℝ),
      0<D→EffectiveProxyPrivateData Γ hit D →
      ∀ {A B R S : ℝ},0≤A→0≤B →
      (∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ s∈Set.Icc (0:ℝ) (effectiveLinkPhysicalTime D u),
        (∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h
          (effectiveLinkPhysicalTime D u) s|)≤A*D*effectiveProxySafeProfile D s) →
      (∀ u∈Set.Icc 0 (degreeGateNormHorizon D),∀ s∈Set.Icc (0:ℝ) (effectiveLinkPhysicalTime D u),
        (∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h s|)≤B*D) →
      (∀ u∈Set.Icc 0 (degreeGateNormHorizon D),
        let t := effectiveLinkPhysicalTime D u
        ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t t|)≤R*D*(Real.exp (-u))^2) ∧
        ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h t|)≤S*D*Real.exp (-u))) →
      EffectiveProxyGlobalSource g T hw hit D (2*R+4*S) (4*B) (A+2*B) Ξ.1 Ξ.2 := by
  classical
  filter_upwards [eventually_effective_proxy_actual_global_from_slot_bills] with n hGlobal
  intro h g T hw Γ Ξ D hit hD hPr A B R S hA hB hAct hNeu hSigned
  refine hGlobal h hit hD hPr hA hB hAct hNeu ?_
  intro u hu t S₀
  let e := rawProxyPhysicalIncidence g T hw
  let w (q : CutFace T) (i : Fin 3) := Γ.omit hit (e q i) q t
  let m (a : CutEdge g) := Γ.survive hit a t
  have hm (a : CutEdge g) : Real.exp (-u)/2 ≤ m a := (hPr.bounds u hu a).1
  have hw' (q : CutFace T) (i : Fin 3) : w q i∈Set.Icc 0 (2*Real.exp (-u)) :=
    ⟨((hPr.bounds u hu (e q i)).2.2 q).2.2.1.le,
      ((hPr.bounds u hu (e q i)).2.2 q).2.2.2⟩
  exact effective_proxy_signed_final_raw_slots e hD m w
    (fun q i=>rawProxyNativeΨ n q.val i h t t)
    (fun q i=>rawProxyNativeC n q.val i h t) hm hw'
    (hSigned u hu).1 (hSigned u hu).2

#print axioms eventually_effective_proxy_actual_global_from_raw_bounds
end
end JSP960.TrueFourCycle
