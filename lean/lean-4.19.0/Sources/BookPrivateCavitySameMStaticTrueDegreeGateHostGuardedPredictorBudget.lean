module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostPredictorBudgetFinite
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_guarded_predictor_energy_budget {V : Type*} [Fintype V]
    (T : Finset Offer) (active : ℕ→Graph→Prop) (F : Graph→V→ℝ)
    (b M : ℕ→ℝ) (hb : ∀ i,0<b i) (hM : ∀ i,0≤M i)
    (hStep : ∀ i G,active i G→∀ q∈liveProposals T G,
      degreeGateVectorSq (degreeGatePhysicalPredictorStep F i G q)≤M i)
    (n : ℕ) (G : Graph) :
    let good := fun i G=>active i G ∧ (liveProposals T G).Nonempty
    let drift := fun i G=>degreeGateVectorSq (degreeGateMeanStep (liveProposals T G) (degreeGatePhysicalPredictorStep F i G))
    let W := ∑ i∈range n,b i
    guardedHostMean T good (fun G=>degreeGateVectorSq (F G)) n 0 G≤
      3*(degreeGateVectorSq (F G)+(∑ i∈range n,M i)+
        W*(∑ i∈range n,(guardedHostMean T good (drift i) i 0 G)/b i)) := by
  intro good drift W
  have h0 : degreeGateVectorSq (0:V→ℝ)=0 := by simp [degreeGateVectorSq]
  have hW : 0+(∑ j∈range n,b (0+j))≤W := by simp [W]
  have H := degree_gate_stopped_predictor_energy_budget T active F b hb n 0 G (F G) 0 0 0 0 W
    le_rfl le_rfl hW (by simp) (by simp [h0])
  have hInnov := degree_gate_innovation_energy_deterministic_budget T active (degreeGatePhysicalPredictorStep F)
    M hM hStep n 0 G 0
  simp only [Nat.zero_add,h0,zero_add] at H hInnov
  have hCosts := degree_gate_walk_cost_is_sum_of_prefix_means T active (degreeGatePredictorDriftCost T F b) n 0 G
  simp only [Nat.zero_add] at hCosts
  have hEq : degreeGateBracketTotal T active (degreeGatePredictorDriftCost T F b) n 0 G=
        ∑ i∈range n,guardedHostMean T good (drift i) i 0 G/b i := by
    rw [hCosts]
    apply sum_congr rfl
    intro i _
    change guardedHostMean T good (fun G=>drift i G/b i) i 0 G=_
    simp only [div_eq_mul_inv,mul_comm (drift i _) ((b i)⁻¹),guardedHostMean_mul]
    exact mul_comm _ _
  rw [hEq] at H
  refine (degree_gate_guarded_host_mean_le_stopped T active _ (fun G=>degree_gate_vector_sq_nonnegative _) n 0 G).trans (H.trans ?_)
  exact mul_le_mul_of_nonneg_left (add_le_add_right (add_le_add_left hInnov _) _) (by norm_num)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
