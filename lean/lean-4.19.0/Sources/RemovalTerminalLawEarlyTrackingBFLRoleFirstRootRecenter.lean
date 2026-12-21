module

public import RemovalTerminalLawEarlyTrackingBFLRoleTerminalRecenter
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival

theorem bflPairLadder_true_firstRoot_recenter {N : ℕ}
    (a b : Fin N) (hab : a≠b) (T : Finset Offer) (g : Graph)
    (hT : ∀ t,t∈T ↔ faceVerts t⊆Finset.range N) (hg : ∀ e∈g,e.1<e.2)
    (κ q : ℝ) :
    let W := (bflRootedCopies bflPairLadder (by decide) N a b g:ℝ)
    let child := (bflRootedCopies (ladderAppend bflPairLadder (some 1)) (by decide) N b a g:ℝ)
    |bflRoleNumerator bflPairLadder (by decide) N a b T g (0,2)-κ*W-(child-q*W)|
      ≤ 3*W+W*|κ-q| := by
  have H := bflPairLadder_true_firstRoot_feedback a b hab T g hT hg κ
  dsimp only at H ⊢
  have H' := bflRole_feedback_recenter _ _ _ _ κ q 1 _ (by norm_num) (Nat.cast_nonneg _)
    (by simpa only [one_mul] using H)
  simpa only [one_mul] using H'

end JSP960.RemovalTerminalLaw
