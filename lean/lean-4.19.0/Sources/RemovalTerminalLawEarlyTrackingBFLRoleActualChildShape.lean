module

public import RemovalTerminalLawEarlyTrackingBFLRoleClassify
public import RemovalTerminalLawEarlyTrackingBFLRoleStateChildren
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bflRole_actual_one_face_step
    (s : LadderState) (x : ℕ) (hx : x+1=s.last) :
    ladderStep s .one=some (ladderAppend s (some x)) := by
  simp [ladderStep,show s.last-1=x by omega]

theorem bflRole_actual_zero_face_step
    (M : ℕ) (hM : 3≤M) (w : List LadderLetter) (s : LadderState) (x : ℕ)
    (hW : BFLBoundedWord M w) (hr : ladderRun emptyLadder w=some s)
    (hE : (x,s.last)∈s.edges) (hx : x+2≤s.last) (hx' : 0<x) :
    ladderStep s .zero=some (ladderAppend s (some x)) := by
  have hSL : 3≤s.last := by omega
  have hInc := bfl_marked_incoming M hM w s hr hW s.last (by omega) le_rfl
  have hOther : olderLadderPred? w s.last=s.other := by
    unfold olderLadderPred?
    have hLen := (ladder_count_exponents s w hr).1
    rw [show s.last-1=w.length by omega,List.take_length,hr]
    rfl
  rcases (hInc.1 x).mp hE with hadj|hold
  · omega
  · rw [hOther] at hold
    simp [ladderStep,hSL,hold]

end JSP960.RemovalTerminalLaw
