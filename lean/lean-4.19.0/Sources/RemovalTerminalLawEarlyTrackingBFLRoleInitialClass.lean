module

public import RemovalTerminalLawEarlyTrackingBFLRoleFan
public import RemovalTerminalLawEarlyTrackingBFLRoleInitialProxy
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bflRole_marked_last_of_prefix
    (p w : List LadderLetter) (hp : 0<p.length)
    (h : (p++w)[p.length-1]?=some .escape) :
    ∃ u,p=u++[.escape] := by
  have hI : p.length-1<p.length := by omega
  rw [List.getElem?_append_left hI,List.getElem?_eq_getElem hI,Option.some.injEq] at h
  have H := List.take_succ_eq_append_getElem hI
  rw [show p.length-1+1=p.length by omega,List.take_length,h] at H
  exact ⟨p.take (p.length-1), H⟩

/-- A nonadjacent initial role following its marked cut cannot persist
past the next vertex: a third step doing so would use the forbidden e10. -/
theorem bflRole_initial_nonadjacent_class
    (w : List LadderLetter) (s : LadderState) (y : ℕ)
    (hw : LadderWordAllowed w) (hr : ladderRun emptyLadder w=some s)
    (hy : 0<y) (ho : s.other=some y) (he : w[y-1]?=some .escape) :
    ∃ u, w=u++[.escape,.one] ∧ u.length+1=y ∧ s.last=y+2 := by
  obtain ⟨p,k,hp,hY,hS⟩ := ladder_tail_of_present_other w s y hr ho
  rw [hp,hY] at he
  obtain ⟨u,hU⟩ := bflRole_marked_last_of_prefix p ([.one]++List.replicate k .zero)
    (by omega) (by simpa only [←List.append_assoc] using he)
  have hz : k=0 := by
    by_contra! hz
    obtain ⟨j,rfl⟩ : ∃ j,k=j+1 := ⟨k-1,by omega⟩
    apply hw.2.2.2.1
    refine ⟨u,List.replicate j .zero,?_⟩
    rw [hp,hU,List.replicate_succ]
    simp [List.append_assoc]
  have hUL := congrArg List.length hU
  simp at hUL
  exact ⟨u,by rw [hp,hU,hz]; simp [List.append_assoc],by omega,by omega⟩

end JSP960.RemovalTerminalLaw
