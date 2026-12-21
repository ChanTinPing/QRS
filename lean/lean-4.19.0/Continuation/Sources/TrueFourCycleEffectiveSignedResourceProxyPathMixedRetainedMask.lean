module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeLongRosterMask
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActiveBranchSum
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline
open scoped Classical BigOperators
noncomputable section

/-- The exact native-remainder mask, including the definitionally
zero lengths. The tetra term is not part of the cone exclusion. -/
def effectiveProxyMixedRetainedLengths (n : ℕ) : Finset ℕ :=
  ((range (2*nativeTerminalDepth n+1)).filter (fun L=>
    3≤L ∧ 4*L≤nativeTerminalDepth n ∧ L/2<effectiveProxyNativeLongRosterStart n))

set_option maxHeartbeats 1200000 in
theorem effective_proxy_mixed_retained_mask_roster
    (n : ℕ) (T : Offer) (roots : Fin 3→{e // e∈faceEdges T})
    (hRoots : Function.Injective roots) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) :
    let g := host (physicalCompleteGraph n) h
    let S := nativeOwnedCoreRoster n (nativeTerminalDepth n)
    let f := nativeEffectiveHalfBraceAtPrefix n T roots hRoots t h
    (∑ C∈S.filter (fun C=>¬effectiveProxyLongEffectiveMask n C),f C) =
      (∑ j : Fin 2,∑ L∈effectiveProxyMixedRetainedLengths n,∑ v∈range n,
        ∑ xs∈nativeBoundedConeWords n L,
          if (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val ∧
            coneSpoke v xs (Fin.last L)=(roots j.succ).val
          then nativeConeCanonicalEffectiveCell n T v xs roots t h else 0) +
      (∑ z∈range n,nativeTetraCanonicalEffectiveCell n T z roots hRoots t h) := by
  classical
  intro g S f
  rw [sum_filter,effective_proxy_actual_roster_sum]
  let H := range (2*nativeTerminalDepth n+1)
  let R := effectiveProxyMixedRetainedLengths n
  let A (L v : ℕ) (xs : Fin (L+1)↪ℕ) :=
    nativeConeCanonicalEffectiveCell n T v xs roots t h
  change
    ((∑ L∈H,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
      if ¬effectiveProxyLongEffectiveMask n (.cone v L xs) then f (.cone v L xs) else 0) +
    (∑ z∈range n,if ¬effectiveProxyLongEffectiveMask n (.tetra z) then f (.tetra z) else 0))=_
  simp only [effectiveProxyLongEffectiveMask,not_false_eq_true,ite_true]
  congr 1
  have hA (L v : ℕ) (xs : Fin (L+1)↪ℕ) :
      f (.cone v L xs)= if (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val
        then A L v xs else 0 := by
    by_cases hv : (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val
    · rw [if_pos hv]
      rfl
    · rw [if_neg hv]
      change A L v xs=0
      unfold A nativeConeCanonicalEffectiveCell
      dsimp only
      exact if_neg (fun ha=>hv ha.2.2)
  have hCut :
      (∑ L∈H,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
        if ¬(3≤L ∧ 4*L≤nativeTerminalDepth n ∧ effectiveProxyNativeLongRosterStart n≤L/2)
        then f (.cone v L xs) else 0) =
      ∑ L∈R,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,f (.cone v L xs) := by
    unfold R effectiveProxyMixedRetainedLengths
    rw [sum_filter]
    refine sum_congr rfl fun L _=>?_
    by_cases hR : 3≤L ∧ 4*L≤nativeTerminalDepth n ∧ L/2<effectiveProxyNativeLongRosterStart n
    · have hNot : ¬(3≤L ∧ 4*L≤nativeTerminalDepth n ∧ effectiveProxyNativeLongRosterStart n≤L/2) :=
        fun hn=>Nat.not_le_of_gt hR.2.2 hn.2.2
      rw [if_pos hR]
      simp only [if_pos hNot]
    · rw [if_neg hR]
      apply sum_eq_zero
      intro v _
      apply sum_eq_zero
      intro xs _
      by_cases hLong : 3≤L ∧ 4*L≤nativeTerminalDepth n ∧ effectiveProxyNativeLongRosterStart n≤L/2
      · exact if_neg (not_not_intro hLong)
      · rw [if_pos hLong,hA]
        by_cases hv : (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val
        · rw [if_pos hv]
          have h₃ : 3≤L := hv.1
          have hD : nativeTerminalDepth n<4*L := by omega
          exact effective_proxy_native_cone_effective_depth_zero n T v xs roots t h hD
        · exact if_neg hv
  refine Eq.trans ?_ (hCut.trans ?_)
  · refine sum_congr rfl fun L _=>sum_congr rfl fun v _=>sum_congr rfl fun xs _=>?_
    by_cases hX : ¬(3≤L ∧ 4*L≤nativeTerminalDepth n ∧ effectiveProxyNativeLongRosterStart n≤L/2)
    · rw [if_pos hX,if_pos hX]
    · rw [if_neg hX,if_neg hX]
  simp only [hA]
  exact effective_proxy_native_opposite_partition_all_lengths (g:=g) n R roots hRoots A

#print axioms effective_proxy_mixed_retained_mask_roster
end
end JSP960.TrueFourCycle
