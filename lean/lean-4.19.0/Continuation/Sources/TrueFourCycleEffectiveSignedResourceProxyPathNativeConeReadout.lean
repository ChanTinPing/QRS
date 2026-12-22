module

public import TrueFourCycleNativeConeCanonicalCell
public import TrueFourCycleEffectiveSignedResourceProxyPathNativePassivePacked
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section

/-- Literal canonical closed-cone cell, once its exact ordinary
configuration is selected. Both orientations keep the same native
horizon permutation (no time swap is hidden in this readout).
Long discarded cells are zero by the definition and are not rebased. -/
theorem effective_proxy_native_canonical_cone_readout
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
      nativeConeCanonicalEffectiveCell n T v xs roots t h =
      effectivePassiveConeMoment (fun _=>clockMeasure)
        (fun i=>nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1)
          (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) i))
        (nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1) y.e₂)
        (y.t 0) (y.t 1) (y.t 2) := by
  intro g os q ban y hy
  unfold nativeConeCanonicalEffectiveCell
  dsimp only
  rw [ite_eq_left ⟨hGood,hT,hValid⟩,hy]
  unfold NativeConeCfg.effectiveScore
  dsimp only
  rw [ite_eq_right (not_lt_of_ge hLen)]

#print axioms effective_proxy_native_canonical_cone_readout
end
end JSP960.TrueFourCycle
