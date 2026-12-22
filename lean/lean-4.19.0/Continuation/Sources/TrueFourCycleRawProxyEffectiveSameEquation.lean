module

-- Source-only: the slim raw proof consumes the same reference ODE,
-- not an independently postulated approximate solution.
public import TrueFourCycleRawProxyNativeReferenceRows
public import TrueFourCycleEffectiveSignedResourceProxyHistoryMask
public import TrueFourCycleEffectiveSignedResourceProxyMixedTime
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open Set MeasureTheory intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

theorem raw_proxy_ref_ordinary_mask_is_effective {E T : Type*}
    (row : E→Finset T) (l r : E→T→E) (P K Ψ C : ℝ→E→T→ℝ)
    (t : ℝ) (x : RawProxyRectangleState E T) :
    rawProxyRefMaskedField row l r P K Ψ C t x =
      effectiveProxyHistoryMask row (effectiveProxyOrdinaryField row l r P K Ψ C t x) := by
  apply Prod.ext
  · rfl
  · funext e q
    by_cases he : q ∈ row e
    · simp only [rawProxyRefMaskedField,effectiveProxyHistoryMask,effectiveProxyOrdinaryField,
        effectiveProxyRHS,rawProxyRefOrdinaryOmitted,effectiveProxyOrdinaryOmitted,ite_eq_left he]
    · simp only [rawProxyRefMaskedField,effectiveProxyHistoryMask,ite_eq_right he]

theorem native_raw_proxy_reference_field_is_effective (n : ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (t : ℝ) (x : RawProxyState n h) :
    let Γ := rawProxyRefCatalog n h
    rawProxyRefField n h t x =
      effectiveProxyHistoryMask Γ.offers (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right
        (effectiveProxyMixedSource (rawProxyRefΨ n h)) (effectiveProxyNeutralSource (rawProxyRefC n h))
        (fun t=>rawProxyRefΨ n h t t) (rawProxyRefC n h) t x) := by
  intro Γ
  exact raw_proxy_ref_ordinary_mask_is_effective Γ.offers Γ.left Γ.right
    (rawProxyRefMixedPrimitive (rawProxyRefΨ n h)) (rawProxyRefNeutralPrimitive (rawProxyRefC n h))
    (fun t=>rawProxyRefΨ n h t t) (rawProxyRefC n h) t x

#print axioms native_raw_proxy_reference_field_is_effective
end
end JSP960.TrueFourCycle
