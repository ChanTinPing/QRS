module

-- Source-only: exact same proxy existence witness through the slim raw ABI.
-- No extra solution, change of sources, or uniqueness theorem is used.
public import TrueFourCycleRawProxyNativeComparison
public import TrueFourCycleRawProxyEffectiveSameEquation
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set intervalIntegral
open scoped Classical BigOperators Interval
noncomputable section

/-- The slim raw slot mask, both source primitives, root and omitted caps,
and denominator all describe the same effective witness on the same
physical host. The ODE agreement is propositional to avoid rewriting two
independently elaborated finite incidence decision procedures. -/
theorem native_raw_proxy_window_of_same_effective (n : ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (D : ℝ) (x : ℝ→RawProxyState n h) :
    let Γ := rawProxyRefCatalog n h
    let Ψ := rawProxyRefΨ n h
    let C := rawProxyRefC n h
    let U := effectiveProxyMixedSource Ψ
    let V := effectiveProxyNeutralSource C
    x 0=(fun _=>1,fun _ _=>0) →
    ContinuousOn x (Icc (0:ℝ) 1) →
    (∀ t∈Ioo (0:ℝ) 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
      (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right U V
        (fun s=>Ψ s s) C t (x t))) t) →
    (∀ t∈Icc (0:ℝ) 1,∀ e,(x t).1 e∈Icc 0 (2*effectiveLinkPhysicalProfile D t)) →
    (∀ t∈Icc (0:ℝ) 1,∀ e j,
      effectiveProxyOrdinaryOmitted U V t (x t) e j∈Icc 0 (2*effectiveLinkPhysicalProfile D t)) →
    (∀ t∈Icc (0:ℝ) 1,∀ e j,1/2≤1-(x t).2 e j-V t e j) →
    RawProxyNativeWindow n h D x := by
  intro Γ Ψ C U V h0 hxc hODE hR hO hD
  refine ⟨h0,hxc,?_ ,?_ ,?_ ,?_⟩
  · intro t ht
    have hField : rawProxyRefField n h t (x t) =
        effectiveProxyHistoryMask Γ.offers
          (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right U V
            (fun s=>Ψ s s) C t (x t)) :=
      native_raw_proxy_reference_field_is_effective n h t (x t)
    rw [hField]
    exact hODE t ht
  · intro t ht e
    rw [raw_proxy_physical_profile_eq_reference ht]
    exact hR t ht e
  · intro t ht e j
    rw [raw_proxy_physical_profile_eq_reference ht]
    exact hO t ht e j
  · exact hD

#print axioms native_raw_proxy_window_of_same_effective
end
end JSP960.TrueFourCycle
