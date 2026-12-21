module

public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeActive
public import TrueFourCycleEffectiveSignedResourceProxyTetraNativeTimeZero
public import TrueFourCycleNativeTetraCanonicalCell
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open MeasureTheory Set Filter
open scoped BigOperators ENNReal Topology Classical
noncomputable section

/-- Exact physical port-law input at a tetra cell of the native source.
The chosen label permutation in that cell is retained literally. -/
structure EffectiveProxyTetraCellBand (n : ℕ) (T : Offer) (z : ℕ)
    (h : PrefixTrace (lowerCommonSteps n)) (D : ℝ) : Prop where
  band : let G := host (physicalCompleteGraph n) h
    let os := seedDisabledCatalog (physicalCompleteOffers n) G T
    let q := nativeTerminalDepth n
    let ban := tetraNamedBan (tetraNamedSeed (insert z (faceVerts T))) os
    let P (e : HostEdge G) := nativeEffectivePortLifeLaw (os:=os) (B:=2*q) ban (q/2-1) e
    ∀ e,ContinuousOn (offLifetimeTail (P e)) (Icc 0 1) ∧
      ∀ s∈Icc (0:ℝ) 1,0<offLifetimeTail (P e) s ∧
        offLifetimeTail (P e) s≤2*effectiveProxySafeProfile D s

theorem effective_proxy_tetra_actual_cell_phase
    (n : ℕ) (T : Offer) (z : ℕ) (roots : Fin 3→{e // e∈faceEdges T})
    (hRoots : Function.Injective roots) (h : PrefixTrace (lowerCommonSteps n))
    {D u v : ℝ} (hD : 0<D) (hu : 0≤u) (hv : 0≤v) (hvu : v≤u)
    (ht : effectiveLinkPhysicalTime D u∈Icc (0:ℝ) 1)
    (hs : effectiveLinkPhysicalTime D v∈Icc (0:ℝ) 1)
    (hPort : EffectiveProxyTetraCellBand n T z h D) :
    |nativeTetraCanonicalEffectiveCell n T z roots hRoots
      ![effectiveLinkPhysicalTime D u,effectiveLinkPhysicalTime D v,effectiveLinkPhysicalTime D v] h|≤
      (1792/D^2)*Real.exp (-u)*(Real.exp (-v))^2*Real.exp u ∧
    |nativeTetraCanonicalEffectiveCell n T z roots hRoots
      ![effectiveLinkPhysicalTime D v,effectiveLinkPhysicalTime D v,0] h|≤
      (512/D^2)*Real.exp (-v) := by
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  obtain ⟨hP⟩ := hPort
  constructor
  · unfold nativeTetraCanonicalEffectiveCell
    dsimp only
    split
    · split
      · exact effective_tetra_native_packed_active_phase _ (nativeTetraOriginalRootPerm roots hRoots)
          hD hu hv hvu ht hs (fun e=>(hP _).1) (fun e=>(hP _).2)
      · simp only [abs_zero]
        positivity
    · simp only [abs_zero]
      positivity
  · unfold nativeTetraCanonicalEffectiveCell
    dsimp only
    split
    · split
      · exact effective_tetra_native_packed_neutral_phase _ (nativeTetraOriginalRootPerm roots hRoots)
          hD hv hs (effective_tetra_native_life_on_timezero _ _ _)
          (fun e=>(hP _).1) (fun e=>(hP _).2)
      · simp only [abs_zero]
        positivity
    · simp only [abs_zero]
      positivity

#print axioms effective_proxy_tetra_actual_cell_phase
end
end JSP960.TrueFourCycle

