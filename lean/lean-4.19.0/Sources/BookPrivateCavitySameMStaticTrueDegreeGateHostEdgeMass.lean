module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPhysicalDriftBudget
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def degreeGateEdgeMassScore (N : ℕ) (base : Offer) (G : Graph) : ℝ :=
  ∑ e∈G.toFinset,
    degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) G

theorem degree_gate_edge_mass_difference (N : ℕ) (base : Offer) (G : Graph) (q : Offer)
    (hCanon : ∀ e∈G,canonicalEdge e.1 e.2=e) :
    degreeGateEdgeMassScore N base (removeOffer G q)-degreeGateEdgeMassScore N base G=
      ∑ e∈G.toFinset,
        (degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) (removeOffer G q)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) G) := by
  unfold degreeGateEdgeMassScore
  rw [sum_sub_distrib]
  congr 1
  apply sum_subset
  · intro e he
    exact List.mem_toFinset.mpr (mem_of_mem_remove (List.mem_toFinset.mp he))
  · intro e he hn
    have hN : e∉removeOffer G q := fun hev=>hn (List.mem_toFinset.mpr hev)
    unfold degreeGatePhysicalRootPay
    rw [hCanon e (List.mem_toFinset.mp he),ite_eq_right hN]

def degreeGateEdgeMassCentered (N : ℕ) (base : Offer) (G : Graph) (_ : Unit) : ℝ :=
  degreeGateEdgeMassScore N base G-degreeGateEdgeMassScore N base (physicalCompleteGraph N)

theorem degree_gate_edge_mass_jump (N : ℕ) (base : Offer) (G : Graph) (i : ℕ) (q : Offer)
    (hCanon : ∀ e∈G,canonicalEdge e.1 e.2=e) :
    degreeGatePhysicalPredictorStep (degreeGateEdgeMassCentered N base) i G q ()=
      ∑ e∈G.toFinset,
        (degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) (removeOffer G q)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) G) := by
  unfold degreeGatePhysicalPredictorStep degreeGateEdgeMassCentered
  rw [sub_sub_sub_cancel_right,degree_gate_edge_mass_difference N base G q hCanon]

theorem degree_gate_edge_mass_mean (N : ℕ) (base : Offer) (G : Graph) (i : ℕ)
    (hCanon : ∀ e∈G,canonicalEdge e.1 e.2=e) :
    let A := liveProposals (physicalCompleteOffers N) G
    degreeGateMeanStep A (degreeGatePhysicalPredictorStep (degreeGateEdgeMassCentered N base) i G) ()=
      (∑ e∈G.toFinset,degreeGatePhysicalRawDrift N G base e)/(A.card:ℝ) := by
  intro A
  unfold degreeGateMeanStep
  simp_rw [degree_gate_edge_mass_jump N base G i _ hCanon]
  rw [sum_comm]
  rfl

theorem degree_gate_one_dimensional_energy (f : Unit → ℝ) :
    degreeGateVectorSq f=(f ())^2 := by simp [degreeGateVectorSq]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
