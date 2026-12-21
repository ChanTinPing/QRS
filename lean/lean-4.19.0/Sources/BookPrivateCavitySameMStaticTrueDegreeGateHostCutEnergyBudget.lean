module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostGuardedPredictorBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostDivideL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_guarded_prefix_congr (T : Finset Offer) (A B : ℕ→Graph→Prop)
    (f g : Graph→ℝ) (H k i : ℕ) (G : Graph) (hk : i+k≤H)
    (hAB : ∀ j≤H,∀ x,A j x↔B j x) (hfg : ∀ x,A (i+k) x→f x=g x) :
    guardedHostMean T A f k i G=guardedHostMean T B g k i G := by
  induction k generalizing i G with
  | zero =>
    rw [guardedHostMean,guardedHostMean,←hAB i (by omega) G]
    split_ifs with h
    · exact hfg G (by simpa using h)
    · rfl
  | succ k ih =>
    rw [guardedHostMean,guardedHostMean,←hAB i (by omega) G]
    split_ifs
    · congr 1
      apply sum_congr rfl
      intro t _
      apply ih (i+1) (removeOffer G t) (by omega)
      intro x hx
      exact hfg x (by convert hx using 1; omega)
    · rfl


theorem degree_gate_innovation_energy_window_budget {V : Type*} [Fintype V] (T : Finset Offer)
    (active : ℕ→Graph→Prop) (step : ℕ→Graph→Offer→V→ℝ)
    (b : ℕ→ℝ) (H : ℕ) (hb : ∀ i<H,0≤b i)
    (hStep : ∀ i<H,∀ G,active i G→∀ q∈liveProposals T G,degreeGateVectorSq (step i G q)≤b i)
    (n i : ℕ) (G : Graph) (z : V→ℝ) (hH : i+n≤H) :
    degreeGateInnovationEnergy T active step n i G z≤degreeGateVectorSq z+(∑ j∈range n,b (i+j)) := by
  rw [degree_gate_innovation_energy_exact]
  apply add_le_add_left
  induction n generalizing i G with
  | zero=>simp [degreeGateBracketTotal]
  | succ n ih =>
    by_cases h : active i G ∧ (liveProposals T G).Nonempty
    · have hA : (0:ℝ)<(liveProposals T G).card := by exact_mod_cast card_pos.mpr h.2
      have hHere : (∑ q∈liveProposals T G,degreeGateVectorSq (step i G q))/((liveProposals T G).card:ℝ)≤b i := by
        apply (div_le_iff₀ hA).mpr
        exact (sum_le_sum (fun q hq=>hStep i (by omega) G h.1 q hq)).trans_eq (by simp [mul_comm])
      have hTail : (∑ q∈liveProposals T G,
          degreeGateBracketTotal T active (degreeGateInnovationBracket T active step) n (i+1) (removeOffer G q))/
          ((liveProposals T G).card:ℝ)≤∑ j∈range n,b ((i+1)+j) := by
        apply (div_le_iff₀ hA).mpr
        exact (sum_le_sum (fun q _=>ih (i+1) (removeOffer G q) (by omega))).trans_eq (by simp [mul_comm])
      simp only [degreeGateBracketTotal,degreeGateInnovationBracket,if_pos h]
      rw [sum_range_succ']
      have hshift : (∑ j∈range n,b (i+(j+1)))=(∑ j∈range n,b ((i+1)+j)) := by
        congr 1; funext j; congr 1; omega
      rw [hshift]
      simp only [Nat.add_zero]
      linarith only [hHere,hTail,degree_gate_vector_sq_nonnegative (degreeGateMeanStep (liveProposals T G) (step i G))]
    · simp only [degreeGateBracketTotal,if_neg h]
      exact sum_nonneg fun j hj=>hb (i+j) (by simp only [mem_range] at hj; omega)


theorem degree_gate_guarded_predictor_energy_window_budget {V : Type*} [Fintype V]
    (T : Finset Offer) (active : ℕ→Graph→Prop) (F : Graph→V→ℝ)
    (b M : ℕ→ℝ) (hb : ∀ i,0<b i) (n : ℕ) (hM : ∀ i<n,0≤M i)
    (hStep : ∀ i<n,∀ G,active i G→∀ q∈liveProposals T G,
      degreeGateVectorSq (degreeGatePhysicalPredictorStep F i G q)≤M i)
    (G : Graph) :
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
  have hInnov := degree_gate_innovation_energy_window_budget T active (degreeGatePhysicalPredictorStep F)
    M n hM hStep n 0 G 0 (by simp)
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
