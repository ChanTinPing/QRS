module

public import BookPrivateCavitySameMStaticTrueDegreeGateArbitraryPrefixRoster
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical
noncomputable section

def degreeGateFiniteConeFailure (T : Finset Offer) (d : ℕ) (e : Edge)
    (C : DegreeGateWordOffer → ℝ) (s : ℝ) (p : DegreeGateWordOffer) : Prop :=
  degreeGateGlobalCandidateFailure T (d - p.1.length - 1) e C s p

/-- Finite-depth failure really is measurable on the restricted cone;
after descending along the prefix there are only d-|W|-1 child levels. -/
theorem degree_gate_finite_cone_failure_congr (T : Finset Offer) (d : ℕ) (e : Edge)
    (o : Option Offer) (C D : DegreeGateWordOffer → ℝ) (s : ℝ)
    (p : DegreeGateWordOffer) (hp : p∈degreeGateDirectRoster T d e o)
    (H : ∀ q∈degreeGateDirectRoster T d e o, DegreeGateClockCone p q → C q=D q) :
    degreeGateFiniteConeFailure T d e C s p ↔ degreeGateFiniteConeFailure T d e D s p := by
  obtain ⟨W,t⟩ := p
  have hSpec := (degree_gate_direct_roster_spec T d e o W t).mp hp
  have hW := hSpec.1
  have hlen : W.length < d := hSpec.2.1
  have hlen' : d-W.length = (d-W.length-1)+1 := by omega
  have hTop : t ∈ degreeGateFirstOffers T (degreeGateWordEnd e W) (degreeGateWordLast o W) :=
    mem_filter.mpr ⟨hSpec.2.2.1,hSpec.2.2.2⟩
  unfold degreeGateFiniteConeFailure degreeGateGlobalCandidateFailure degreeGateCandidateFailure
  simp only [Function.comp_apply,Prod.fst,Prod.snd]
  have hSelf : C (degreeGatePrependCandidate W ([],t)) =
      D (degreeGatePrependCandidate W ([],t)) := by
    change C (W++[],t)=D (W++[],t)
    rw [List.append_nil]
    exact H _ hp (Or.inl rfl)
  rw [hSelf]
  apply not_congr
  apply or_congr Iff.rfl
  apply and_congr Iff.rfl
  apply and_congr Iff.rfl
  apply forall₂_congr
  intro r hr
  apply degree_gate_direct_survives_congr
  intro q hq
  change C (W ++ ([(t,r)] ++ q.1),q.2)=D (W ++ ([(t,r)] ++ q.1),q.2)
  apply H
  · change degreeGatePrependCandidate W (degreeGateWordPrepend (t,r) q) ∈ _
    rw [degree_gate_prefix_roster_exact T d e o W hW,hlen']
    exact (degree_gate_direct_child_roster T (d-W.length-1) _ _ t r hTop hr q).mpr hq
  · exact Or.inr ⟨r,q.1,List.append_assoc _ _ _⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
