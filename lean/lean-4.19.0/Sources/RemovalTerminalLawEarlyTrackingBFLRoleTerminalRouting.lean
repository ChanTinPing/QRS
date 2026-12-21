module

public import RemovalTerminalLawEarlyTrackingBFLRoleActualChildShape
public import RemovalTerminalLawEarlyTrackingBFLRoleRootSwap
@[expose] public section

namespace JSP960.RemovalTerminalLaw
open TerminalInvariants RemovalProcess

theorem bflRole_new_edge_terminal (s t : LadderState) (c : LadderLetter)
    (hc : ladderStep s c=some t) (e : Edge) (he : e∈t.edges\s.edges) :
    e.2=t.last := by
  have hA : ∃ j, t=ladderAppend s j := by
    cases c with
    | one => exact ⟨some (s.last-1),(Option.some.inj hc).symm⟩
    | escape => exact ⟨none,(Option.some.inj hc).symm⟩
    | zero =>
      change (if 3≤s.last then s.other.map (fun x => ladderAppend s (some x)) else none)=some t at hc
      split at hc
      · cases h : s.other with
        | none => simp [h] at hc
        | some j => exact ⟨some j, (Option.some.inj (by simpa [h] using hc)).symm⟩
      · simp at hc
  obtain ⟨j,rfl⟩ := hA
  obtain ⟨hU,hD⟩ := Finset.mem_sdiff.mp he
  cases j <;> simp only [ladderAppend,Finset.mem_insert] at hU ⊢
  · rcases hU with H|H
    · exact congrArg Prod.snd H
    · exact (hD H).elim
  · rcases hU with H|H|H
    · exact congrArg Prod.snd H
    · exact congrArg Prod.snd H
    · exact (hD H).elim

theorem bflRole_first_root_word_geometry (w : List LadderLetter) (t : LadderState)
    (hw : LadderWordAllowed w) (hr : ladderRun emptyLadder w=some t)
    (hW : w.length=1) (he : (0,2)∈t.edges) :
    w=[.one] ∧ t=bflPairLadder := by
  obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp hW
  cases c with
  | one => exact ⟨rfl,(Option.some.inj hr).symm⟩
  | zero =>
    have H : initialZero [LadderLetter.zero] := ⟨[],[],by simp,by simp⟩
    exact (hw.1 H).elim
  | escape =>
    have H : t=ladderAppend emptyLadder none := (Option.some.inj hr).symm
    subst t
    simp [ladderAppend,emptyLadder] at he

end JSP960.RemovalTerminalLaw
