module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeSignedRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators
noncomputable section

/-- There is an exact depth support for the *effective* cell only:
this does not prune either the native physical or ownership reads.
Beyond q/4 the cell definition itself is zero, even if the graph
has a valid literal long cone and a selected canonical config. -/
theorem effective_proxy_native_cone_effective_depth_zero
    (n : ℕ) (T : Offer) {L : ℕ} (v : ℕ) (xs : Fin (L+1)↪ℕ)
    (roots : Fin 3→{e // e∈faceEdges T})
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n))
    (hDepth : nativeTerminalDepth n<4*L) :
    nativeConeCanonicalEffectiveCell n T v xs roots t h=0 := by
  classical
  unfold nativeConeCanonicalEffectiveCell
  dsimp only
  split
  · split
    · rfl
    · unfold NativeConeCfg.effectiveScore
      exact ite_eq_left hDepth
  · rfl

/-- The signed effective roster's legal length cut precedes phase
stabilization. Large length cells of the genuine source are still
charged by the separate raw-to-effective transfer. -/
theorem effective_proxy_native_effective_exact_depth_roster
    (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (hRoots : Function.Injective roots)
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) :
    let g := host (physicalCompleteGraph n) h
    let q := nativeTerminalDepth n
    (∑ C∈nativeOwnedCoreRoster n q,nativeEffectiveHalfBraceAtPrefix n T roots hRoots t h C) =
      (∑ i : Fin 2,∑ L∈range (q/4+1),∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
        if (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val ∧
          coneSpoke v xs (Fin.last L)=(roots i.succ).val
        then nativeConeCanonicalEffectiveCell n T v xs roots t h else 0) +
      (∑ z∈range n,nativeTetraCanonicalEffectiveCell n T z roots hRoots t h) := by
  classical
  intro g q
  rw [effective_proxy_native_half_brace_roster_by_opposite]
  congr 1
  apply sum_congr rfl
  intro i _
  symm
  apply sum_subset
  · intro L hL
    rw [mem_range] at hL ⊢
    omega
  · intro L _ hL
    have hn : q<4*L := by
      simp only [mem_range] at hL
      omega
    apply sum_eq_zero
    intro v _
    apply sum_eq_zero
    intro xs _
    simp only [effective_proxy_native_cone_effective_depth_zero n T v xs roots t h hn,ite_self]

#print axioms effective_proxy_native_effective_exact_depth_roster
end
end JSP960.TrueFourCycle
