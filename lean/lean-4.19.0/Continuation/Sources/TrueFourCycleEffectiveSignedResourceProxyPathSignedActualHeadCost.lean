module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedShortPhysicalHead
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCutZero
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open scoped Classical BigOperators
noncomputable section

/-- Only fixed-size genuine occupied wheels are needed for the short head.
The actual selected short word is literally zero once its length reaches
the fixed support limit. -/
theorem effective_proxy_signed_short_selected_cost
    {g : Graph} {D U κ c : ℝ} (hD : 1≤D)
    (hU : U∈Icc 0 (degreeGateNormHorizon D)) (hκ : 1≤κ)
    (N k d₀ d₁ d₂ : ℕ) (hκL : κ^(2*(k+2)+1:ℕ)≤2)
    (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)]
    (hQ : ∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t)
    (hSort : ∀ e∈g.toFinset,e.1<e.2) (hBound : ∀ e∈g.toFinset,e.2<N)
    (hc : 0≤c) :
    let L := k+2
    let W := 2*max d₀ (max d₁ d₂)+3
    let μ := fun _ : Fin L=>clockMeasure
    let t := effectiveLinkPhysicalTime D U
    let H (v : GraphVertex g) (x y : effectivePhysicalSpoke g v) :=
      ∑ w : EffectiveProxyOccupiedWordFibre (D:=D) k v x y hSort,
        effectiveProxySignedWordCut true d₀ d₁ d₂ μ
          (effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g v law)) t t
    (L<W→effectiveCountOccupiedWheels N k g≤c*D^(k+3)) →
    (∑ v : GraphVertex g,effectiveOccupiedAbs
      (fun x y=>D*effectivePhysicalLink g v D x y) (H v))≤
      (if L<W then (2*(2*(L:ℝ)+1)*U^L+8)*c*D*Real.exp (-U) else 0) := by
  classical
  intro L W μ t H hShort
  by_cases hLW : L<W
  · rw [ite_eq_left hLW]
    let A := (univ : Finset (Fin (L+1))).filter (effectiveProxySpokeIndexHead L d₀ d₂)
    let B := (univ : Finset (Fin L)).filter (effectiveProxyFaceIndexHead L d₁)
    simpa only [H,effectiveProxySignedWordCut,ite_true,A,B] using
      (effective_proxy_signed_short_physical_head hD hU hκ N k hκL law hQ hSort hBound A B
        c hc (hShort hLW))
  · rw [ite_eq_right hLW]
    have hz (v : GraphVertex g) (x y : effectivePhysicalSpoke g v) : H v x y=0 := by
      unfold H
      apply sum_eq_zero
      intro w _
      exact (effective_proxy_signed_word_cut_zero (show 0<L by dsimp [L]; omega)
        d₀ d₁ d₂ 0 (by omega) (by omega) (by omega) μ
        (effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g v law))
        t t).1 (le_of_not_gt hLW)
    unfold effectiveOccupiedAbs
    simp [hz]

#print axioms effective_proxy_signed_short_selected_cost
end
end JSP960.TrueFourCycle
