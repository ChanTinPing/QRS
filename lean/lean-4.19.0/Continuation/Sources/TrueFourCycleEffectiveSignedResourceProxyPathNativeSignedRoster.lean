module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRosterSum
public import TrueFourCycleEffectiveSignedResourceProxyPathOccupiedOppositeSum
public import TrueFourCycleNativeEffectiveSourceAssembly
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 6000000 in
/-- Exact signed roster for the pre-existing native source, with its
original horizon vector. The outer opposite branch partitions full
sums; tetra remains on its own native law. -/
theorem effective_proxy_native_half_brace_roster_by_opposite
    (n : ℕ) (T : Offer)
    (roots : Fin 3→{e // e∈faceEdges T}) (hRoots : Function.Injective roots)
    (t : Fin 3→ℝ) (h : PrefixTrace (lowerCommonSteps n)) :
    let g := host (physicalCompleteGraph n) h
    let H := range (2*nativeTerminalDepth n+1)
    let f := nativeEffectiveHalfBraceAtPrefix n T roots hRoots t h
    (∑ C∈nativeOwnedCoreRoster n (nativeTerminalDepth n),f C) =
      (∑ i : Fin 2,∑ L∈H,∑ v∈range n,∑ xs∈nativeBoundedConeWords n L,
        if (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val ∧
          coneSpoke v xs (Fin.last L)=(roots i.succ).val
        then nativeConeCanonicalEffectiveCell n T v xs roots t h else 0) +
      (∑ z∈range n,nativeTetraCanonicalEffectiveCell n T z roots hRoots t h) := by
  classical
  intro g H f
  rw [effective_proxy_actual_roster_sum]
  congr 1
  let A := fun (L v : ℕ) (xs : Fin (L+1)↪ℕ) =>
    nativeConeCanonicalEffectiveCell n T v xs roots t h
  have hA (L v : ℕ) (xs : Fin (L+1)↪ℕ) :
      f (.cone v L xs)=
        if (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val then A L v xs else 0 := by
    by_cases hv : (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val
    · rw [ite_eq_left hv]
      rfl
    · rw [ite_eq_right hv]
      change A L v xs=0
      unfold A nativeConeCanonicalEffectiveCell
      dsimp only
      exact ite_eq_right (fun ha=>hv ha.2.2)
  simp only [hA]
  exact effective_proxy_native_opposite_partition_all_lengths n H roots hRoots A

#print axioms effective_proxy_native_half_brace_roster_by_opposite
end
end JSP960.TrueFourCycle
