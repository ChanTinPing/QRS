module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostSignedDrift
public import BookPrivateCavitySameMStaticTrueDegreeGateHostCenterMean
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPredictorBudgetFinite
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalJumpActual
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def degreeGateInventoryScore (N : ℕ) (base : Offer) (G : Graph) (v : Fin N) : ℝ :=
  ∑ e∈degreeGateVertexInventory G.toFinset v.val,
    degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) G

def degreeGateCenteredInventoryScore (N : ℕ) (base : Offer) (G : Graph) (v : Fin N) : ℝ :=
  degreeGateVectorCenter (degreeGateInventoryScore N base G) v

theorem degree_gate_actual_predictor_difference_inventory (N : ℕ) (base : Offer) (G : Graph) (q : Offer)
    (hCanon : ∀ e∈G,canonicalEdge e.1 e.2=e)
    (v : Fin N) :
    degreeGateInventoryScore N base (removeOffer G q) v-degreeGateInventoryScore N base G v=
      ∑ e∈degreeGateVertexInventory G.toFinset v.val,
        (degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) (removeOffer G q)-
        degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) G) := by
  unfold degreeGateInventoryScore
  rw [sum_sub_distrib]
  congr 1
  apply sum_subset
  · intro e he
    obtain ⟨he₀,he₁⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨List.mem_toFinset.mpr (mem_of_mem_remove (List.mem_toFinset.mp he₀)),he₁⟩
  · intro e he hn
    obtain ⟨he₀,he₁⟩ := mem_filter.mp he
    have hN : e∉removeOffer G q := fun hev=>hn (mem_filter.mpr ⟨List.mem_toFinset.mpr hev,he₁⟩)
    unfold degreeGatePhysicalRootPay
    rw [hCanon e (List.mem_toFinset.mp he₀),ite_eq_right hN]

theorem degree_gate_actual_centered_predictor_step_sq (N : ℕ) (base : Offer) (G : Graph) (i : ℕ) (q : Offer)
    (hCanon : ∀ e∈G,canonicalEdge e.1 e.2=e)
    (L : ℝ) (hL : 0≤L)
    (hJump : (∑ e∈G.toFinset,|degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) (removeOffer G q)-
       degreeGatePhysicalRootPay clockMeasure e.1 e.2 base (physicalCompleteOffers N) G|)≤L) :
    degreeGateVectorSq (degreeGatePhysicalPredictorStep (degreeGateCenteredInventoryScore N base) i G q)≤4*L^2 := by
  unfold degreeGatePhysicalPredictorStep degreeGateCenteredInventoryScore
  rw [←degree_gate_vertex_center_sub]
  simp_rw [degree_gate_actual_predictor_difference_inventory N base G q hCanon]
  exact degree_gate_vertex_jump_center_bound N G.toFinset _ L hL hJump

theorem degree_gate_actual_centered_predictor_mean_eq (N : ℕ) (base : Offer) (G : Graph) (i : ℕ)
    (hCanon : ∀ e∈G,canonicalEdge e.1 e.2=e) :
    let T := physicalCompleteOffers N
    let A := liveProposals T G
    degreeGateMeanStep A (degreeGatePhysicalPredictorStep (degreeGateCenteredInventoryScore N base) i G)=
      degreeGateVectorCenter (fun v : Fin N=>∑ e∈degreeGateVertexInventory G.toFinset v.val,
        degreeGatePhysicalRawDrift N G base e/(A.card:ℝ)) := by
  intro T A
  have hcenter (q : Offer) : degreeGatePhysicalPredictorStep (degreeGateCenteredInventoryScore N base) i G q=
        degreeGateVectorCenter (fun v=>degreeGateInventoryScore N base (removeOffer G q) v-degreeGateInventoryScore N base G v) :=
    (degree_gate_vertex_center_sub (degreeGateInventoryScore N base (removeOffer G q)) (degreeGateInventoryScore N base G)).symm
  have he := funext hcenter
  rw [he]
  rw [degree_gate_vertex_center_mean_step]
  apply congrArg degreeGateVectorCenter
  funext v
  unfold degreeGateMeanStep
  simp_rw [degree_gate_actual_predictor_difference_inventory N base G _ hCanon]
  rw [sum_comm,←sum_div]
  rfl

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
