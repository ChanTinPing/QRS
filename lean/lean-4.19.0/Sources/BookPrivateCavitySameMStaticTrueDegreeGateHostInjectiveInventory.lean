module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostFullPaidOrdered
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter
open scoped Classical BigOperators Topology
noncomputable section

def degreeGateHostInjectiveInventory (N s : ℕ) (A : Finset Offer)
    (P : ℕ → Option (ℕ×Bool)) (x : Edge) (ends : DegreeGatePlanLabels N s → Edge×Edge) (G : Graph) :=
  (degreeGatePaidPrefixRoster (N:=N) (s:=s) P x G).biUnion fun f =>
    let E := ends f
    if E.1=E.2 then ∅
    else ((liveProposals A G).filter fun t => E.1∈t.edges ∧ E.2∈t.edges).image fun t => (f,t)

theorem degree_gate_host_injective_inventory_le (N s : ℕ) (A : Finset Offer)
    (P : ℕ → Option (ℕ×Bool)) (x : Edge) (ends : DegreeGatePlanLabels N s → Edge×Edge) (G : Graph) :
    (degreeGateHostInjectiveInventory N s A P x ends G).card ≤
      (degreeGatePaidPrefixRoster (N:=N) (s:=s) P x G).card := by
  unfold degreeGateHostInjectiveInventory
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro a ha
    obtain ⟨f,hf,ha⟩ := mem_biUnion.mp ha
    dsimp only at ha
    split_ifs at ha
    · simp at ha
    · obtain ⟨t,_,rfl⟩ := mem_image.mp ha
      exact hf
  · intro a ha b hb hEq
    obtain ⟨f,_,ha⟩ := mem_biUnion.mp ha
    obtain ⟨g,_,hb⟩ := mem_biUnion.mp hb
    dsimp only at ha hb
    split_ifs at ha hb with hF hG <;> try contradiction
    obtain ⟨t,ht,rfl⟩ := mem_image.mp ha
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hb
    change f=g at hEq
    subst g
    exact Prod.ext rfl ((card_le_one.mp (degree_gate_two_distinct_focus_type_card _ _ _ hF)) t ht u hu)

theorem degree_gate_host_actual_injective_inventory_mean {a c : ℝ}
    (hc : 0<c) (hca : 6*c≤a) (hcw : 6*c≤2*sharedCutEta) (hcm : 6*c≤1/2) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h ≤ lowerCommonSteps N, ∀ s : ℕ,∀ P : ℕ→Option (ℕ×Bool),
      ∀ x : Edge, x.1<x.2 → x.2<s+2 → x∉degreeGateSlotTemplate (degreeGateSymbolicParents P s) →
      (2+2*(s:ℝ))≤K*(Real.log (N:ℝ))^2 →
      ∀ ends : DegreeGatePlanLabels N s→Edge×Edge,
      let p := degreeAuxMass N h/degreeAuxMass N 0
      guardedHostMean (physicalCompleteOffers N) (t4ActualGood N a)
        (fun G => ((degreeGateHostInjectiveInventory N s (physicalCompleteOffers N) P x ends G).card:ℝ))
        h 0 (physicalCompleteGraph N) ≤
          (1+2*(N:ℝ)^(-c))*(N:ℝ)^2*p^2*((N:ℝ)*p^2)^s := by
  filter_upwards [degree_gate_host_actual_plan_mean hc hca hcw hcm K] with N hM
  intro h hh s P x hx hX hAbsent hSize ends p
  refine (degree_gate_guarded_mean_mono_terminal (physicalCompleteOffers N) (t4ActualGood N a)
    (fun G => ((degreeGateHostInjectiveInventory N s (physicalCompleteOffers N) P x ends G).card:ℝ))
    (fun G => ((degreeGatePaidPrefixRoster (N:=N) (s:=s) P x G).card:ℝ))
    h 0 (physicalCompleteGraph N) (fun G _ => ?_)).trans (hM h hh s P x hx hX hAbsent hSize)
  dsimp only
  exact_mod_cast degree_gate_host_injective_inventory_le N s (physicalCompleteOffers N) P x ends G

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
