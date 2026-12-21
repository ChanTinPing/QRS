module

public import TrueFourCycleIndependentOffShortSoleAliasActualFreshRootRelaxation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators Topology
noncomputable section

/-- The same full rejected bank per literal ordered port, indexed only
by true depth. Endpoints are forgetful, not independent copies. -/
def offShortFreshActualPortBadBank
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (s : OffFreshBackwardState G) (k : ℕ) :=
  (univ : Finset (CutEdge G)).biUnion fun e =>
    (offShortTrueBackToRoot hw e k s).filter (fun W=>∃ j<k,offFreshActualBadLabelAt s W j)

theorem off_short_fresh_actual_port_bad_bank_payment
    (N i M J a b : ℕ) (G : Graph) (hg : offDeepWheelGood N i G)
    (s : OffFreshBackwardState G) (hCap : s.2.card+J≤M) :
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let δ := (N:ℝ)^(-offDeepA)
    let S := degreeGateNormHorizon h
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
    1≤h → δ≤1 → 2*δ*S≤1 → 2*S=Real.log (1+2*h) →
    (∑ k∈range (J+1),((offShortFreshActualPortBadBank hw s k).card:ℝ)*
      degreeGateForkMass h a b (k+1) 1) ≤
      (((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b))*((12*Real.exp 1)*(M:ℝ)*S) := by
  intro h δ S T hw hh hδ hδS hClock
  apply off_short_actual_rejected_port_fork_debt N i G hg M J a b s hCap
    hh hδ hδS hClock
  intro k _ W hW
  obtain ⟨e,_,hW⟩ := mem_biUnion.mp hW
  obtain ⟨hNative,hOld⟩ := mem_filter.mp hW
  exact ⟨(off_short_true_back_to_root_legal hw e k s W hNative).1,
    (off_short_true_back_to_root_legal hw e k s W hNative).2.1,hOld⟩

theorem off_short_fresh_actual_port_bad_bank_card
    {G : Graph} {T : Finset Offer} (hw : ∀ τ∈T,Eligible G τ)
    (s : OffFreshBackwardState G) (k : ℕ) :
    (∑ e : CutEdge G,((offShortTrueBackToRoot hw e k s).filter
      (fun W=>∃ j<k,offFreshActualBadLabelAt s W j)).card) =
      (offShortFreshActualPortBadBank hw s k).card := by
  unfold offShortFreshActualPortBadBank
  symm
  apply Finset.card_biUnion
  intro e _ f _ hef
  apply Finset.disjoint_left.mpr
  intro W he hf
  obtain ⟨A,hA,_⟩ := off_short_true_back_to_root_decorates_uniquely hw e s k W
    (mem_filter.mp he).1
  obtain ⟨B,hB,_⟩ := off_short_true_back_to_root_decorates_uniquely hw f s k W
    (mem_filter.mp hf).1
  have hEa := off_short_decorated_moves_endpoint hw A.val s e A.property.2
  have hEb := off_short_decorated_moves_endpoint hw B.val s f B.property.2
  rw [hA] at hEa
  rw [hB] at hEb
  exact hef (hEa.symm.trans hEb)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
