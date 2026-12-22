module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualChordLength
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedWordHeadSplit
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section

/-- Charge actual missing-induction words of the selected long field to the
same true extra-edge envelope as the accepted-rank chord guard. -/
theorem effective_proxy_signed_actual_selected_chord
    {g : Graph} {D U κ : ℝ} (hD : 1≤D) (hU : U∈Icc 0 (degreeGateNormHorizon D))
    (hκ : 1≤κ) (hκ₂ : κ≤2) (N k d₀ d₁ d₂ : ℕ) (hDeq : D=lowerCommonD N)
    (hκL : κ^(2*(k+2)+1:ℕ)≤2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hVert : ∀ e∈g.toFinset,e.2<N) :
    let L := k+2
    let I (u : GraphVertex g) := effectivePhysicalSpoke g u
    let t := effectiveLinkPhysicalTime D U
    let F (u : GraphVertex g) (w : Fin (L+1)→I u) := effectiveProxySignedWordCut false d₀ d₁ d₂
      (fun _ : Fin L=>clockMeasure)
      (effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)) t t
    (∑ u : GraphVertex g,∑ x : I u,∑ y : I u,(D*effectivePhysicalLink g u D y x)*
      (∑ w : {w : Fin (L+1)→I u // w 0=x ∧ w (Fin.last L)=y},
        if Function.Injective w.val ∧ ¬effectiveProxyWordInduced u hSort w.val then |F u w.val| else 0))≤
      effectiveProxyActualChordEnvelope N k g := by
  classical
  intro L I t F
  let A := (univ : Finset (Fin (L+1))).filter (fun j=>¬effectiveProxySpokeIndexHead L d₀ d₂ j)
  let B := (univ : Finset (Fin L)).filter (fun j=>¬effectiveProxyFaceIndexHead L d₁ j)
  simpa only [F,effectiveProxySignedWordCut,Bool.false_eq_true,ite_false,A,B] using
    effective_proxy_signed_actual_chord_length hD hU hκ hκ₂ N k hDeq hκL law hQ hSort hVert A B

#print axioms effective_proxy_signed_actual_selected_chord
end
end JSP960.TrueFourCycle
