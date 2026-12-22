module

public import TrueFourCycleEffectiveSignedResourceProxyPathSignedActualRepeatLength
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedCutZero
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalTerminalLaw JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators Topology
noncomputable section

/-- Repeated words in a live long selector have at least one mixing-length
loop. Dormant lengths need no mixing and contribute exactly zero. -/
theorem effective_proxy_signed_actual_selected_repeat {a c : ℝ} (ha : 0<a) (hc : 0≤c) :
    ∀ᶠ n : ℕ in atTop,∀ (g : Graph) (all : Finset Offer)
      (T : Type) [DecidableEq T] (Γ : Catalog (E:=CutEdge g) (T:=T))
      (K : C(ClockWindow,(CutEdge g×T)→ℝ)) (J s : ℕ),
      let D := lowerCommonD n
      1≤D→NativeTerminalEndpoint n a all g→
      EffectiveProxyPrivateData Γ (extendMap K) D →
      EffectiveProxyPhysicalOperatorPackage g D n J s (effectiveProxyPrivateClampedRatio Γ K D) →
      ∀ L : ℕ,0<L→(L:ℝ)+1≤c*(1+Real.log (n:ℝ))^2 →
      ∀ (d₀ d₁ d₂ : ℕ),2*s≤d₀→2*s≤d₁→2*s≤d₂→
      ∀ U∈Icc 0 (degreeGateNormHorizon D),∀ κ : ℝ,1≤κ→κ^(2*L+1:ℕ)≤2 →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t≤κ*effectiveProxySafeProfile D t) →
      let t := effectiveLinkPhysicalTime D U
      let F (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) :=
        effectiveProxySignedWordCut false d₀ d₁ d₂ (fun _ : Fin L=>clockMeasure)
          (effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)) t t
      let H := (((L+1:ℕ):ℝ)*(2*(U+U+U*U))+(L:ℝ)*(2*min U U)+4*D⁻¹)
      (∑ u : GraphVertex g,∑ x : effectivePhysicalSpoke g u,∑ y : effectivePhysicalSpoke g u,
        (D*effectivePhysicalLink g u D y x)*
        (∑ w : {w : Fin (L+1)→effectivePhysicalSpoke g u // w 0=x ∧ w (Fin.last L)=y},
          if ¬Function.Injective w.val then |F u w.val| else 0))≤
        ((n:ℝ)*H*((L:ℝ)+1)^2*(4*(1+(s:ℝ)*10^s)))*D*Real.exp (-U) := by
  classical
  filter_upwards [effective_proxy_signed_actual_repeat_length ha hc] with n hBase
  intro g all T hTI Γ K J s D hD hHost hPr hOp L hL hCut d₀ d₁ d₂ h₀ h₁ h₂
    U hU κ hκ hPower law hLawI hLaw t F H
  let : ∀ e, IsProbabilityMeasure (law e) := hLawI
  by_cases h : 2*s≤L+1
  · let A := (univ : Finset (Fin (L+1))).filter (fun j=>¬effectiveProxySpokeIndexHead L d₀ d₂ j)
    let B := (univ : Finset (Fin L)).filter (fun j=>¬effectiveProxyFaceIndexHead L d₁ j)
    simpa only [F,effectiveProxySignedWordCut,Bool.false_eq_true,ite_false,A,B] using
      hBase g all T Γ K J s hD hHost hPr hOp L hL h hCut U hU κ hκ hPower law hLaw A B
  · have hz (u : GraphVertex g) (w : Fin (L+1)→effectivePhysicalSpoke g u) : F u w=0 :=
      (effective_proxy_signed_word_cut_zero hL d₀ d₁ d₂ s h₀ h₁ h₂ _
        (effectiveLabelPathLifetimes w (fun e=>law e.val) (effectiveProxyFullRimLaw g u law))
        t t).2 (lt_of_not_ge h)
    have hH : 0≤H := by
      unfold H
      have := hU.1
      have := le_min hU.1 hU.1
      have : 0≤D⁻¹ := by positivity
      positivity
    simp only [hz,abs_zero,ite_self,sum_const_zero,mul_zero]
    positivity

#print axioms effective_proxy_signed_actual_selected_repeat
end
end JSP960.TrueFourCycle
