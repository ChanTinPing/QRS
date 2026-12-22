module

public import BookPrivateCavitySameMStaticTrueDegreeAuxProduct
public import BookJointSurvivalCanonicalGuard
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped BigOperators Classical
noncomputable section

def degreeAuxGeometry (N i : ℕ) (z : DegreeAuxState) : Prop :=
  z.graph.Nodup ∧ z.graph.toFinset.card+3*i=N.choose 2 ∧
    (z.switched=false→CompleteAcceptedAt N i z.graph)

theorem degreeAuxGeometry_start (N : ℕ) :
    degreeAuxGeometry N 0 ⟨physicalCompleteGraph N,false⟩ := by
  have h := CompleteAcceptedAt.start (n:=N)
  exact ⟨h.1,h.2.1,fun _=>h⟩

theorem degreeAuxGeometry_next (N i : ℕ) (z : DegreeAuxState) (hz : degreeAuxGeometry N i z)
    (good : ℕ→Graph→Prop) (t : DegreeAuxMove)
    (ht : t∈degreeAuxRoster (physicalCompleteOffers N) good i z) :
    degreeAuxGeometry N (i+1) (degreeAuxAdvance z t) := by
  classical
  by_cases hTrue : degreeAuxTrue (physicalCompleteOffers N) good i z
  · unfold degreeAuxRoster at ht
    rw [ite_eq_left hTrue] at ht
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
    have ha := (hz.2.2 hTrue.1).step ((mem_filter.mp hu).2)
    exact ⟨ha.1,ha.2.1,fun _=>ha⟩
  · unfold degreeAuxRoster at ht
    rw [ite_eq_right hTrue] at ht
    obtain ⟨u,hu,rfl⟩ := mem_map.mp ht
    have hn := uniform_three_delete_nodup z.graph u hz.1
    have hc := uniform_three_delete_length z.graph u hz.1 hu
    have h3 : 3≤z.graph.length := by
      have h := card_le_card (mem_powersetCard.mp hu).1
      rw [(mem_powersetCard.mp hu).2,List.toFinset_card_of_nodup hz.1] at h
      exact h
    have hM := hz.2.1
    rw [List.toFinset_card_of_nodup hz.1] at hM
    change (uniformThreeDelete z.graph u).Nodup ∧
      (uniformThreeDelete z.graph u).toFinset.card+3*(i+1)=N.choose 2 ∧
      (true=false→CompleteAcceptedAt N (i+1) (uniformThreeDelete z.graph u))
    refine ⟨hn,?_,by simp⟩
    rw [List.toFinset_card_of_nodup hn,hc]
    omega

theorem degreeAuxGeometry_roster_nonempty (N i : ℕ) (z : DegreeAuxState)
    (hz : degreeAuxGeometry N i z) (hSize : 3≤N.choose 2-3*i)
    (good : ℕ→Graph→Prop) :
    (degreeAuxRoster (physicalCompleteOffers N) good i z).Nonempty := by
  unfold degreeAuxRoster
  split
  · exact (‹degreeAuxTrue _ _ _ _›.2.2).map
  · apply Finset.Nonempty.map
    unfold uniformThreeRoster
    apply card_pos.mp
    rw [card_powersetCard]
    exact Nat.choose_pos (by have := hz.2.1; omega)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
