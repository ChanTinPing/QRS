module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralCell
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeDepthSupport
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical
noncomputable section

/-- The second opposite branch of the literal neutral half-brace
vanishes as a cell. Even if the configuration selector returns
none, no assertion about an invented tape is needed. -/
theorem effective_proxy_native_neutral_other_zero
    (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (roots : Fin 3→{e // e∈faceEdges T})
    (s : ℝ) (h : PrefixTrace (lowerCommonSteps n))
    (hGood : traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h)
    (hT : Eligible (host (physicalCompleteGraph n) h) T)
    (hValid : (OwnedMarkedCore.cone v L xs).valid T
      (host (physicalCompleteGraph n) h) (roots 0).val)
    (hSide : (roots 1).val≠coneSpoke v xs (Fin.last L)) :
    nativeConeCanonicalEffectiveCell n T v xs roots ![s,s,0] h=0 := by
  classical
  by_cases hLang : 4*L≤nativeTerminalDepth n
  · let t := nativeConeCanonicalHorizons roots ![s,s,0] v xs
    cases hc : canonicalNativeLongOrdinaryCfg n T L v xs t h with
    | none =>
      unfold nativeConeCanonicalEffectiveCell
      dsimp only
      rw [ite_eq_left ⟨hGood,hT,hValid⟩]
      rw [hc]
    | some y =>
      have hy : y.t=t := by
        unfold canonicalNativeLongOrdinaryCfg at hc
        dsimp only at hc
        split at hc
        · split at hc
          · rename_i hsel
            have hy : hsel.choose=y := Option.some.inj hc
            exact hy ▸ hsel.choose_spec
          · cases hc
        · cases hc
      rw [effective_proxy_native_neutral_cell_exact n T v xs roots s h
        hGood hT hValid hLang y hc hy,ite_eq_right hSide]
  · exact effective_proxy_native_cone_effective_depth_zero n T v xs roots ![s,s,0] h (by omega)

#print axioms effective_proxy_native_neutral_other_zero
end
end JSP960.TrueFourCycle
