module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeWordReplace
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeConeReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 7000000 in
/-- Compare the literal original-core cell before any topology
extension. The horizons used in the error are exactly y.t, after
the owner's secondary-root permutation. -/
theorem effective_proxy_actual_cell_rebase
    (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n))
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hT : Eligible (host (physicalCompleteGraph n) h) T)
    (hValid : (OwnedMarkedCore.cone v L xs).valid T
      (host (physicalCompleteGraph n) h) (roots 0).val)
    (hLen : 4*L≤nativeTerminalDepth n) :
    let g := host (physicalCompleteGraph n) h
    let os := seedDisabledCatalog (physicalCompleteOffers n) g T
    let q := nativeTerminalDepth n
    let ban := nativeLongConeBan os (conePathCore v xs)
    ∀ y,canonicalNativeLongOrdinaryCfg n T L v xs
      (nativeConeCanonicalHorizons roots t v xs) h=some y →
    ∀ (u : GraphVertex g),u.val=v →
    ∀ (p : Fin (L+1)↪effectivePhysicalSpoke g u),
      (∀ j,offEndpoint u.val (p j).1.1=xs j) →
    ∀ (P : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (P e)]
      {δ : ℝ},0≤δ →
    (∀ j,y.t j∈Icc (0:ℝ) 1) →
    (∀ e z,z∈Icc (0:ℝ) 1→
      |offLifetimeTail (nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1) e) z-
        offLifetimeTail (P e) z|≤δ*offLifetimeTail (P e) z) →
    (1+δ)^(Fintype.card (EffectivePathLifeKey L))≤2 →
    let μ := fun _ : Fin L=>clockMeasure
    let A := fun j=>nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1)
      (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) j)
    let R := effectiveLabelPathLifetimes p (fun e=>P e.1) (effectiveProxyFullRimLaw g u P)
    let x := offLifetimeTail (P y.e₂) (y.t 2)
    let C := Fintype.card (EffectivePathLifeKey L)
    let K := 2*(C:ℝ)*δ*(1+δ)+2*δ
    |nativeConeCanonicalEffectiveCell n T v xs roots t h-
      x*effectiveProxyPathCovariance μ R (y.t 0) (y.t 1)|≤
      x*(((1+δ)*K+δ)*effectiveProxyPositiveMainBill μ R (y.t 0) (y.t 1)+
         (1+δ)*effectiveProxyIndepOverlapBill μ A (y.t 0) (y.t 1)+
         (1+2*δ)*effectiveProxyIndepOverlapBill μ R (y.t 0) (y.t 1)) := by
  intro g os q ban y hy u hu p hp P _ δ hδ ht hRel hPow μ A R x C K
  rw [effective_proxy_native_canonical_cone_readout n T v xs roots t h hGood hT hValid hLen y hy]
  exact effective_proxy_native_word_complete_rebase y u hu p hp P (q/2-1)
    (ht 0) (ht 1) (ht 2) hδ hRel hPow

#print axioms effective_proxy_actual_cell_rebase
end
end JSP960.TrueFourCycle
