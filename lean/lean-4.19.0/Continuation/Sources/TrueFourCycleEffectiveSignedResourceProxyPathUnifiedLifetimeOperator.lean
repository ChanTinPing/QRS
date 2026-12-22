module

public import TrueFourCycleEffectiveSignedResourceProxyPathUnifiedOperatorField
public import TrueFourCycleEffectiveSignedResourceProxyPathSeedDisabledSameField
public import TrueFourCycleAdjacentOpenNativeLifetime
public import TrueFourCycleNativeTerminalRate
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix MeasureTheory Real Finset Filter Set
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical Topology BigOperators
noncomputable section

/-- A single measured unbanned field realizes exactly the derivative
and signed operator's K on the actual accepted prefix. Every lawful
seed-disabled trimmed half-depth port compares to that same field.
There is *no* extra finite-common→limiting error on the main proof. -/
theorem effective_proxy_actual_unified_lifetime_operator
    {a v c : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∃ J I : ℕ,∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g,
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      let all := physicalCompleteOffers n
      let os := suffixCatalog all g
      let D := lowerCommonD n
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      let q := nativeTerminalDepth n
      let d := q/2-1
      let δ := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
      ∃ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)) (P : CutEdge g→Measure ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        (∀ e,IsProbabilityMeasure (P e)) ∧
        (∀ e,Continuous (offLifetimeTail (P e))) ∧
        (∀ e t,t∈Set.Icc 0 1 → offLifetimeTail (P e) t=Γ.survive (extendMap K) e t) ∧
        (∀ e u,u∈Set.Icc 0 (degreeGateNormHorizon D) →
          offLifetimeTail (P e) (effectiveLinkPhysicalTime D u)=
            Real.exp (-u)*effectiveProxyPrivateClampedRatio Γ K D e u) ∧
        EffectiveProxyPhysicalOperatorPackage g D n J I (effectiveProxyPrivateClampedRatio Γ K D) ∧
        ∀ (T : Offer) (ban : Finset Offer),
          ((({T}:Finset Offer)∪ban).card:ℝ)≤c*(1+Real.log (n:ℝ))^2 →
          ∀ (e : HostEdge g) (t : ℝ),t∈Set.Icc 0 1 →
          |offLifetimeTail (nativeEffectivePortLifeLaw
              (os:=seedDisabledCatalog all g T) (B:=2*q) ban d e) t -
            offLifetimeTail (P e) t|≤δ*offLifetimeTail (P e) t := by
  obtain ⟨J,I,hDJ⟩:=effective_proxy_actual_suffix_operator_on_private_field ha haε hv hvε
  refine ⟨J,I,?_⟩
  filter_upwards [hDJ,effective_proxy_seed_disabled_same_field_relative ha haε hv hvε hc,
    native_terminal_integer_bounds] with n hOp hField hNum
  intro r g hg all os D Γ q d δ
  have hD : 0<D := zero_lt_one.trans_le hNum.1
  obtain ⟨K,hK,hPriv,hRel⟩:=hField r g hg
  obtain ⟨P,hP,hC,hE⟩:=adjacent_private_limit_lifetime_family Γ (extendMap K) hD hPriv
  refine ⟨K,P,hK,hPriv,hP,hC,hE,?_,hOp r g hg K hK,?_⟩
  · intro e u hu
    have ht : effectiveLinkPhysicalTime D u∈Set.Icc (0:ℝ) 1 :=
      effective_log_phase_is_physical hD hu
    rw [hE e _ ht]
    unfold effectiveProxyPrivateClampedRatio
    rw [degree_gate_windowClamp_eq hu,←mul_assoc,←Real.exp_add,neg_add_cancel,Real.exp_zero,one_mul]
  · intro T ban hB e t ht
    have hm := (effective_proxy_private_physical_bounds Γ (extendMap K) hD hPriv t ht e).1
    have H := hRel T ban hB e t ht
    rw [hE e t ht]
    let m := Γ.survive (extendMap K) e t
    let A := offLifetimeTail (nativeEffectivePortLifeLaw
      (os:=seedDisabledCatalog all g T) (B:=2*q) ban d e) t
    change |A-m|≤δ*m
    calc
      _ = |(A/m-1)*m| := by
        congr 1
        rw [sub_mul, div_mul_cancel₀ _ (show m ≠ 0 from hm.ne'), one_mul]
      _ = |A/m-1| * m := by rw [abs_mul,abs_of_pos hm]
      _ ≤ _ := mul_le_mul_of_nonneg_right H hm.le

#print axioms effective_proxy_actual_unified_lifetime_operator
end
end JSP960.TrueFourCycle
