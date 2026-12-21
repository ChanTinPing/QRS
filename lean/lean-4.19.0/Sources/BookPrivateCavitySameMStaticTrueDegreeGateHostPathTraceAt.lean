module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPathTrace
public import BookPrivateCavitySameMStaticTrueDegreeGateHostOrientedFork
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_oriented_trace_word_at (e : ℕ×ℕ) (W : DegreeGateWord) (i : Fin W.length) :
    (degreeGateOrientedTrace e (degreeGateOrientedWords e W))[i.val]? =
      let F := degreeGateOrientedEnd e (W.take i.val)
      some (F,degreeGateThird (degreeGateOrderedState F) W[i.val].1) := by
  induction W generalizing e with
  | nil => exact Fin.elim0 i
  | cons z W ih =>
    refine Fin.cases ?_ (fun j=>?_) i
    · rfl
    · let q := degreeGateOrientedNext e (degreeGateOrientedLabel e z)
      refine ih q j

theorem degree_gate_oriented_shared_birth (e : ℕ×ℕ) (V W : DegreeGateWord) (i : ℕ)
    (h : DegreeGateSharedIndex V W i) :
    (degreeGateOrientedTrace e (degreeGateOrientedWords e V))[i]? =
      (degreeGateOrientedTrace e (degreeGateOrientedWords e W))[i]? := by
  obtain ⟨hv,hw,H⟩ := h
  have hTk : V.take i=W.take i := congrArg Prod.fst H
  have hType : V[i].1=W[i].1 := congrArg Prod.snd H
  rw [degree_gate_oriented_trace_word_at e V ⟨i,hv⟩,
    degree_gate_oriented_trace_word_at e W ⟨i,hw⟩]
  dsimp only
  rw [hTk,hType]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
