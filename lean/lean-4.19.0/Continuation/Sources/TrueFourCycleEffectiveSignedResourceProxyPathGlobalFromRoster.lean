module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedEnvelope
public import TrueFourCycleEffectiveSignedResourceProxyPathNeutralEnvelope
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped BigOperators Interval Classical
noncomputable section

/-- Exact transpose of the same incidence pairs, not an additional
three-fold count. Keep distinguished role weights inside f. -/
theorem effective_proxy_physical_incidence_transpose
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (f : CutEdge g→CutFace T→ℝ) :
    (∑ e,∑ q∈(physicalCatalog g T hw).offers e,f e q)=
      ∑ q,∑ e∈physicalFace g T hw q,f e q := by
  have H (e : CutEdge g) (q : CutFace T) :
      q∈(physicalCatalog g T hw).offers e ↔ e∈physicalFace g T hw q :=
    (mem_physicalCatalog g T hw q e).trans (mem_physicalFace g T hw q e).symm
  have hF (e : CutEdge g) :
      ((univ : Finset (CutFace T)).filter fun q=>e∈physicalFace g T hw q)=
        (physicalCatalog g T hw).offers e := by
    ext q
    simp only [mem_filter,Finset.mem_univ,true_and]
    exact (H e q).symm
  simp_rw [←hF,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun q _=>?_
  rw [←sum_filter]
  exact sum_congr (by ext e; simp only [mem_filter,Finset.mem_univ,true_and]) (fun _ _=>rfl)

/-- Local forcing is separate. In the global source only the signed
row sum remains explicit after the positive physical active/neutral
roster envelopes have been proved. This adapter does not claim those
envelopes for native arrays automatically. -/
theorem effective_proxy_global_from_roster
    (g : Graph) (T : Finset Offer) (hw : ∀ q∈T,Eligible g q)
    (hit : CutEdge g→CutFace T→ℝ→ℝ)
    {D A B R : ℝ} (hD : 0<D) (hA : 0≤A) (hB : 0≤B)
    (Ψ : ℝ→ℝ→CutEdge g→CutFace T→ℝ) (C : ℝ→CutEdge g→CutFace T→ℝ)
    (hψ : ∀ t e q,Continuous (fun s=>Ψ t s e q))
    (hc : ∀ e q,Continuous (fun s=>C s e q))
    (hBand : ∀ u∈Icc 0 (degreeGateNormHorizon D),let Γ := physicalCatalog g T hw
      let t := effectiveLinkPhysicalTime D u
      ∀ e q,0≤Γ.omit hit e q t ∧ Γ.omit hit e q t≤2*Real.exp (-u))
    (hSurvive : ∀ u∈Icc 0 (degreeGateNormHorizon D),let Γ := physicalCatalog g T hw
      let t := effectiveLinkPhysicalTime D u
      ∀ e,Real.exp (-u)/2≤Γ.survive hit e t)
    (hActive : ∀ u∈Icc 0 (degreeGateNormHorizon D),∀ s∈Icc (0:ℝ) (effectiveLinkPhysicalTime D u),
      (∑ q : CutFace T,∑ e∈physicalFace g T hw q,
        |Ψ (effectiveLinkPhysicalTime D u) s e q|)≤A*D*effectiveProxySafeProfile D s)
    (hNeutral : ∀ u∈Icc 0 (degreeGateNormHorizon D),∀ s∈Icc (0:ℝ) (effectiveLinkPhysicalTime D u),
      (∑ q : CutFace T,∑ e∈physicalFace g T hw q,|C s e q|)≤B*D)
    (hSigned : ∀ u∈Icc 0 (degreeGateNormHorizon D),let Γ := physicalCatalog g T hw
      let t := effectiveLinkPhysicalTime D u
      (∑ e,|∑ q∈Γ.offers e,(Real.exp (2*u)/D)*
        ((Ψ t t e q+Γ.omit hit e q t*C t e q)/Γ.survive hit e t)|)≤R*Real.exp u) :
    EffectiveProxyGlobalSource g T hw hit D R (4*B) (A+2*B) Ψ C := by
  refine ⟨hSigned,?_,?_⟩
  · intro u hu
    have ht : 0≤effectiveLinkPhysicalTime D u := by
      unfold effectiveLinkPhysicalTime
      exact div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by linarith [hu.1]))) (by positivity)
    apply effective_proxy_physical_neutral_from_row_mass g T hw hit hD C (hBand u hu) (hSurvive u hu)
    dsimp only
    rw [effective_proxy_physical_incidence_transpose g T hw
      (fun e q => |C (effectiveLinkPhysicalTime D u) e q|)]
    exact hNeutral u hu _ ⟨ht,le_rfl⟩
  · intro u hu
    exact effective_proxy_physical_mixed_from_roster g T hw hD hu.1 hA hB Ψ C
      (hψ _) hc (hActive u hu) (hNeutral u hu)

#print axioms effective_proxy_global_from_roster
end
end JSP960.TrueFourCycle
