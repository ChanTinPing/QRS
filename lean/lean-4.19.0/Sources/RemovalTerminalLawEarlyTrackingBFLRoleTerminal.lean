module

public import RemovalTerminalLawEarlyTrackingBFLRoleWord
public import RemovalTerminalLawEarlyTrackingBFLSignedTriangle
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess JSP960.BookJointSurvival

set_option maxHeartbeats 1400000 in
/-- A live final edge that has an ordinary tracker child has the child's
signed error as feedback, up to the actual collision of a new vertex
with an earlier image. -/
theorem bflRole_actual_terminal_child
    (s t : LadderState) (hs : LadderGood s) (c : LadderLetter)
    (hc : ladderStep s c=some t)
    (N : ℕ) (a b : Fin N) (T : Finset Offer) (g : Graph)
    (hT : ∀ u,u∈T ↔ faceVerts u⊆Finset.range N) (hg : ∀ e∈g,e.1<e.2)
    (x : ℕ) (he : (x,s.last)∈s.edges)
    (hchild : t=ladderAppend s (some x)) (κ : ℝ) :
    let ht := (ladderStep_good_count s t c hs hc).1
    let W := (bflRootedCopies s hs.1 N a b g:ℝ)
    let X' := (bflRootedCopies t ht.1 N a b g:ℝ)-κ*W
    |bflRoleNumerator s hs.1 N a b T g (x,s.last)-κ*W-X'|≤(s.last+1:ℝ)*W := by
  subst t
  have H := bflRole_terminal_feedback s hs N a b T g hT hg x he 0 0 κ
  dsimp only at H ⊢
  simp only [mul_zero,sub_zero] at H
  have hW : 0≤(s.last+1:ℝ)*(bflRootedCopies s hs.1 N a b g:ℝ) := by positivity
  apply abs_le.mpr
  constructor <;> linarith only [H.1,H.2,hW]

theorem bflRole_ordinary_adjacent_child
    (s : LadderState) (w : List LadderLetter) (hs : ladderRun emptyLadder w=some s) :
    ladderRun emptyLadder (w++[.one])=some (ladderAppend s (some (s.last-1))) := by
  rw [ladderRun_append,hs]
  rfl

theorem bflRole_ordinary_nonadjacent_child
    (s : LadderState) (w : List LadderLetter) (hs : ladderRun emptyLadder w=some s)
    (x : ℕ) (hx : s.other=some x) (hL : 3≤s.last) :
    ladderRun emptyLadder (w++[.zero])=some (ladderAppend s (some x)) := by
  rw [ladderRun_append,hs]
  simp [ladderRun,ladderStep,hL,hx]

end JSP960.RemovalTerminalLaw
