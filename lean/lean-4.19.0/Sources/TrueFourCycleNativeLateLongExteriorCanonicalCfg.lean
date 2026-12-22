module

public import TrueFourCycleNativeLateLongExteriorCanonicalSum
@[expose] public section

/-! Deterministic endpoint configuration: the only active
prefixes have the induced open cone and the common true
tracking data. Exact horizons are supplied by the caller. -/
namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture Filter
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

def canonicalNativeLongOrdinaryCfg (n : ℕ) (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ)
    (t : Fin 3→ℝ) : LongOrdinaryActualCfg n T L v vs := by
  classical
  intro h
  let g := host (physicalCompleteGraph n) h
  let os := seedDisabledCatalog (physicalCompleteOffers n) g T
  let q := nativeTerminalDepth n
  let seed := conePathCore v vs
  let seen := conePathVertices v vs
  let ban := nativeLongConeBan os seed
  let C := LongAnchoredPrefixHost Unit g os (2*q) q n (sharedUpperRows n) L v vs
    seed seen ban (lowerCommonD n)
  exact if 3≤L ∧ (∀ i,v≠vs i) ∧
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g ∧
      faceEdges T=conePathSeed v vs ∧ within seen g.toFinset=seed then
    if hw : ∃ cfg : C,cfg.t=t then some hw.choose else none
  else none

theorem eventually_canonical_native_long_ordinary_cfg_is_actual :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (vs : Fin (L+1)↪ℕ) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      3≤L → (∀ i,v≠vs i) →
      NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g →
      faceEdges T=conePathSeed v vs → within (conePathVertices v vs) g.toFinset=conePathCore v vs →
      ∃ X,canonicalNativeLongOrdinaryCfg n T L v vs t h=some X ∧ X.t=t := by
  classical
  filter_upwards [eventually_real_integer_anchored_long_ordinary_host] with n hC
  intro T L v vs t h g hL hv hG hT hAll
  have h := hC g T vs hv hL hG hT hAll t
  unfold canonicalNativeLongOrdinaryCfg
  dsimp only
  rw [ite_eq_left ⟨hL,hv,hG,hT,hAll⟩,dite_eq_left h]
  exact ⟨h.choose,rfl,h.choose_spec⟩

end
end JSP960.TrueFourCycle

