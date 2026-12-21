module

public import BookPrivateCavitySameMStaticTrueDegreeGateActualBlockOwner
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

theorem degree_gate_prefix_roster_exact (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (W : DegreeGateWord) (hW : degreeGateAllowedWord T e p W)
    (z : DegreeGateWordOffer) :
    degreeGatePrependCandidate W z∈degreeGateDirectRoster T d e p ↔
      z∈degreeGateDirectRoster T (d-W.length) (degreeGateWordEnd e W) (degreeGateWordLast p W) := by
  rcases z with ⟨v,t⟩
  change (W++v,t)∈degreeGateDirectRoster T d e p ↔ _
  rw [degree_gate_direct_roster_spec,degree_gate_direct_roster_spec]
  unfold DegreeGatePrivateWordOfferOK
  rw [degree_gate_allowed_append,degree_gate_word_end_append,degree_gate_word_last_append,List.length_append]
  have hLen : W.length+v.length<d ↔ v.length<d-W.length := by omega
  simp [hW,hLen]

def degreeGatePrefixRosterEquiv (T : Finset Offer) (d : ℕ) (e : Edge) (p : Option Offer)
    (W : DegreeGateWord) (hW : degreeGateAllowedWord T e p W) :
    {z // z∈degreeGateDirectRoster T (d-W.length) (degreeGateWordEnd e W) (degreeGateWordLast p W)} ≃
    {z // z∈degreeGateDirectRoster T d e p ∧ List.IsPrefix W z.1} := by
  let go (z : {z // z∈degreeGateDirectRoster T (d-W.length) (degreeGateWordEnd e W) (degreeGateWordLast p W)}) :
     {z // z∈degreeGateDirectRoster T d e p ∧ List.IsPrefix W z.1} :=
    ⟨degreeGatePrependCandidate W z.1,(degree_gate_prefix_roster_exact T d e p W hW _).mpr z.2,
      List.prefix_append _ _⟩
  refine Equiv.ofBijective go ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    have hEq := congrArg Subtype.val h
    change (W ++ x.1.1, x.1.2) = (W ++ y.1.1, y.1.2) at hEq
    have hfst : W ++ x.1.1 = W ++ y.1.1 := congrArg Prod.fst hEq
    have hsnd := congrArg (fun (w : DegreeGateWordOffer) => w.2) hEq
    exact Prod.ext (List.append_cancel_left hfst) hsnd
  · intro z
    obtain ⟨v,hv⟩ := z.2.2
    have hq : degreeGatePrependCandidate W (v,z.1.2)=z.1 := Prod.ext hv rfl
    have hm := (degree_gate_prefix_roster_exact T d e p W hW (v,z.1.2)).mp (hq ▸ z.2.1)
    exact ⟨⟨(v,z.1.2),hm⟩,Subtype.ext hq⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
