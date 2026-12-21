module

public import TrueFourCycleEffectiveSignedResourceProxyPathNeutralSwapped
public import TrueFourCycleNativeConeCanonicalCell
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookJointSurvival JSP960.BookSingleSurvival.Catalog
open Set MeasureTheory JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookSingleSurvival.Actual
open scoped Classical
noncomputable section

/-- The mixed active vector does not change under the secondary
swap; the literal neutral vector has two distinct branches. -/
theorem effective_proxy_native_cone_horizon_abi {T : Offer} {L : ℕ}
    (roots : Fin 3→{e // e∈faceEdges T}) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (t s : ℝ) :
    nativeConeCanonicalHorizons roots ![t,s,s] v xs=![t,s,s] ∧
    nativeConeCanonicalHorizons roots ![s,s,0] v xs=
      (if (roots 1).val=coneSpoke v xs (Fin.last L) then ![s,s,0] else ![s,0,s]) := by
  have h₀ : swapSecondaryRoot 0=0 := by decide
  have h₁ : swapSecondaryRoot 1=2 := by decide
  have h₂ : swapSecondaryRoot 2=1 := by decide
  by_cases h : (roots 1).val=coneSpoke v xs (Fin.last L)
  · simp [nativeConeCanonicalHorizons,nativeConeComparisonOrder,h]
  · constructor
    · funext j
      fin_cases j <;>
        simp [nativeConeCanonicalHorizons,nativeConeComparisonOrder,h,h₀,h₁,h₂]
    · funext j
      fin_cases j <;>
        simp [nativeConeCanonicalHorizons,nativeConeComparisonOrder,h,h₀,h₁,h₂]

/-- At the equal-time neutral slot, a valid occupied core contributes
only when its opposite spoke is the second active resource. In that
branch the closure is the zero-time passive and has exactly unit
weight. The other orientation contributes zero, not an alternative
pair covariance. -/
theorem effective_proxy_native_neutral_canonical_core
    {g : Graph} {os : List Offer} {B L : ℕ} {T : Offer}
    (ban : Finset Offer) (d : ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (e : HostEdge g) (ν : EffectivePathLifeKey L→Measure ℝ)
    [∀ i,IsProbabilityMeasure (ν i)]
    (hEnd : ν (.inl (Fin.last L)) (Ioi (0:ℝ))=1) (s : ℝ) :
    let P := (Measure.pi (fun _ : Fin L=>clockMeasure)).prod (Measure.pi ν)
    let t := nativeConeCanonicalHorizons roots ![s,s,0] v xs
    effectivePassiveConeMoment (fun _=>clockMeasure) ν
      (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) (t 0) (t 1) (t 2) =
    if (roots 1).val=coneSpoke v xs (Fin.last L) then
      (∫ x,effectivePathLeftRead s x*effectivePathRightRead s x ∂P) -
        (∫ x,effectivePathLeftRead s x ∂P)*(∫ x,effectivePathRightRead s x ∂P)
    else 0 := by
  intro P t
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  have ht := (effective_proxy_native_cone_horizon_abi roots v xs s s).2
  change t=_ at ht
  by_cases h : (roots 1).val=coneSpoke v xs (Fin.last L)
  · simpa [P,ht,h] using effective_proxy_native_neutral_cone_is_pair
      (os:=os) (B:=B) ban e d (fun _ : Fin L=>clockMeasure) ν s
  · simpa [ht,h] using effective_proxy_neutral_on_opposite_spoke_zero ν hEnd
      (nativeEffectivePortLifeLaw (os:=os) (B:=B) ban d e) s s

#print axioms effective_proxy_native_cone_horizon_abi
#print axioms effective_proxy_native_neutral_canonical_core
end
end JSP960.TrueFourCycle
