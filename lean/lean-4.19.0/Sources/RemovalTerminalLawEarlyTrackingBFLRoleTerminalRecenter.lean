module

public import RemovalTerminalLawEarlyTrackingBFLRoleTerminal
public import RemovalTerminalLawEarlyTrackingBFLRoleRootSwap
public import RemovalTerminalLawEarlyTrackingBFLRoleFeedbackBudget
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess BookJointSurvival
open scoped BigOperators

theorem bflRole_feedback_recenter (R W A V κ q ℓ E : ℝ)
    (hℓ : 0≤ℓ) (hV : 0≤V)
    (h : |R-κ*W-ℓ*(A-κ*V)|≤E) :
    |R-κ*W-ℓ*(A-q*V)|≤E+ℓ*V*|κ-q| := by
  rw [show R-κ*W-ℓ*(A-q*V)=
    (R-κ*W-ℓ*(A-κ*V))-ℓ*V*(κ-q) by ring]
  exact (abs_sub _ _).trans (by
    rw [abs_mul,abs_of_nonneg (mul_nonneg hℓ hV)]
    exact add_le_add h le_rfl)

theorem bflRole_feedback_recenter_matched (R W A V κ q E : ℝ)
    (hW : 0≤W) (hV : 0<V)
    (h : |R-κ*W-(W/V)*(A-κ*V)|≤E) :
    |R-κ*W-(W/V)*(A-q*V)|≤E+W*|κ-q| := by
  have H := bflRole_feedback_recenter R W A V κ q (W/V) E (div_nonneg hW hV.le) hV.le h
  rwa [div_mul_cancel₀ W hV.ne'] at H

/-- Ordinary true children, with their signed error taken about the
deterministic n p² and the physical triangle-rate normalisation kept
in the actual drift coefficient. -/
theorem bflRole_actual_terminal_child_recenter
    (s t : LadderState) (hs : LadderGood s) (c : LadderLetter)
    (hc : ladderStep s c=some t)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈g,e.1<e.2)
    (x : ℕ) (he : (x,s.last)∈s.edges)
    (hchild : t=ladderAppend s (some x)) (κ q : ℝ) :
    let ht := (ladderStep_good_count s t c hs hc).1
    let W := (bflRootedCopies s hs.1 N a b g:ℝ)
    let X' := (bflRootedCopies t ht.1 N a b g:ℝ)-q*W
    |bflRoleNumerator s hs.1 N a b T g (x,s.last)-κ*W-X'|≤(s.last+1:ℝ)*W+W*|κ-q| := by
  have H := bflRole_actual_terminal_child s t hs c hc N a b T g hT hg x he hchild κ
  dsimp only at H ⊢
  have H' := bflRole_feedback_recenter _ _ _ _ κ q 1 _ (by norm_num) (Nat.cast_nonneg _)
    (by simpa only [one_mul] using H)
  simpa only [one_mul] using H'

end JSP960.RemovalTerminalLaw
