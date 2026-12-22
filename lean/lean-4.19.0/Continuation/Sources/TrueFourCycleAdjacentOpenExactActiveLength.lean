module

-- Source only. There are no actual effective cells beyond the shrinking-depth range.
public import TrueFourCycleAdjacentNativeRoster
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.PrefixMixture
open scoped Classical BigOperators
noncomputable section
local instance (n L v a c : ℕ) : Fintype (ValidAnchoredInitialLink n L v a c) := Fintype.ofFinite _

theorem adjacent_open_literal_effective_zero_above_depth (n : ℕ) (T : Offer) {L : ℕ}
    (v : ℕ) (xs : Fin (L+1)↪ℕ) (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
    (h : PrefixTrace (lowerCommonSteps n)) (hLong : nativeTerminalDepth n<4*L) :
    nativeOpenWedgeCanonicalEffectiveCell n T v xs roots t h=0 := by
  unfold nativeOpenWedgeCanonicalEffectiveCell
  dsimp only
  split
  · split
    · rfl
    · rename_i y _
      exact ite_eq_left hLong
  · rfl

/-- The comparison against the effective roster only reaches the cells
where its private depth is at least half the nominal depth. Above that
range no stochastic/factorial estimate of an effective cell is needed;
the actual-to-effective error is paid in its separately owned raw tail. -/
theorem adjacent_open_effective_by_key_active_lengths {n : ℕ} (w : AdjacentWedgeKey n)
    (h : PrefixTrace (lowerCommonSteps n)) :
    nativeAdjacentEffectiveByKey w h =
      ∑ L∈(range (2*nativeTerminalDepth n+1)).filter (fun L=>2≤L ∧ 4*L≤nativeTerminalDepth n),
        ∑ x : ValidAnchoredInitialLink n L w.v.val w.a.val w.c.val,
          nativeOpenWedgeCanonicalEffectiveCell n w.triangle w.v.val x.val.val w.roots (fun _=>1) h := by
  unfold nativeAdjacentEffectiveByKey nativeOpenWedgeEffectiveAtPrefix
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro L _
  by_cases hL : 2≤L
  · by_cases hCap : 4*L≤nativeTerminalDepth n
    · have hBoth : 2 ≤ L ∧ 4*L ≤ nativeTerminalDepth n := ⟨hL, hCap⟩
      rw [ite_eq_left hL, ite_eq_left hBoth]
    · rw [ite_eq_left hL,ite_eq_right (show ¬(2 ≤ L ∧ 4*L ≤ nativeTerminalDepth n) from fun h => hCap h.2)]
      apply Finset.sum_eq_zero
      intro x _
      exact adjacent_open_literal_effective_zero_above_depth n w.triangle _ _ _ _ h (lt_of_not_ge hCap)
  · rw [ite_eq_right hL,ite_eq_right (show ¬(2 ≤ L ∧ 4*L ≤ nativeTerminalDepth n) from fun h => hL h.1)]

#print axioms adjacent_open_effective_by_key_active_lengths
end
end JSP960.TrueFourCycle
