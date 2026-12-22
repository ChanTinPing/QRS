module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostCutEnergyBudget
public import BookPrivateCavitySameMStaticTrueDegreeGateHostStrongTail
public import BookPrivateCavitySameMStaticTrueDegreeGateHostPredictorStepActual
public import BookPrivateCavitySameMStaticTrueDegreeGateHostInitialZero
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_strong_prefix_actual_energy_budget (N r : ℕ) (hN : 12≤N) (a : ℝ) (ha : 0<a)
    (base : Offer) (b M : ℕ→ℝ) (hb : ∀ i,0<b i) :
    let T := physicalCompleteOffers N
    let H := lowerCommonSteps N
    let G := physicalCompleteGraph N
    let P := degreeGateStrongPrefix N r a
    let pay := fun g=>terminalVectorEnergy (lateDegreePredictor N g (lateDegreeRootPay N base g))
    let F := degreeGateCenteredInventoryScore N base
    (∀ i<H,0≤M i) →
    (∀ i<H,∀ g,P i g→∀ u∈liveProposals T g,
      degreeGateVectorSq (degreeGatePhysicalPredictorStep F i g u)≤M i) →
    (∀ i<H,guardedHostMean T P (fun g=>degreeGateVectorSq
      (degreeGateMeanStep (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 G≤(b i)^2) →
    guardedHostMean T P pay H 0 G≤3*((∑ i∈range H,M i)+(∑ i∈range H,b i)^2) := by
  intro T H G P pay F hM hStep hDrift
  have hLive (i : ℕ) (g : Graph) (h : P i g) := degree_gate_t4_good_nonempty N hN a ha i g h.1
  have hEq (i : ℕ) (g : Graph) (h : P i g) : pay g=degreeGateVectorSq (F g) := by
    have hG := (complete_accepted_geometry h.1.1.1.2.1).2.2
    have hFun := funext (degree_gate_late_actual_predictor_inventory N g base hG (hLive i g h))
    unfold pay F degreeGateCenteredInventoryScore
    rw [degree_gate_vertex_energy_is_late_energy]
    exact congrArg terminalVectorEnergy hFun
  by_cases h0 : P 0 G
  · have hInit : degreeGateVectorSq (F G)=0 := (hEq 0 G h0).symm.trans
      (degree_gate_actual_initial_energy_zero N (by omega) base)
    let Q := fun i g=>P i g ∧ (liveProposals T g).Nonempty
    have hQ (j : ℕ) (_ : j≤H) (g : Graph) : P j g ↔ Q j g :=
      ⟨fun h=>⟨h,hLive j g h⟩,And.left⟩
    have hE := degree_gate_guarded_prefix_congr T P Q pay (fun g=>degreeGateVectorSq (F g)) H H 0 G
      (by simp) hQ (fun g hg=>hEq H g (by simpa using hg))
    have hBudget := degree_gate_guarded_predictor_energy_window_budget T P F b M hb H hM hStep G
    rw [hE]
    refine hBudget.trans ?_
    rw [hInit,zero_add]
    let W := ∑ i∈range H,b i
    have hD : (∑ i∈range H,guardedHostMean T Q (fun g=>degreeGateVectorSq (degreeGateMeanStep
        (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))) i 0 G/b i)≤W := by
      apply sum_le_sum
      intro i hi
      have hlt := mem_range.mp hi
      apply (div_le_iff₀ (hb i)).mpr
      let f := fun g=>degreeGateVectorSq (degreeGateMeanStep
        (liveProposals T g) (degreeGatePhysicalPredictorStep F i g))
      change guardedHostMean T Q f i 0 G≤b i*b i
      have heq := degree_gate_guarded_prefix_congr T P Q f f H i 0 G (by omega) hQ (fun _ _=>rfl)
      rw [←heq,←pow_two]
      exact hDrift i hlt
    have hW : 0≤W := sum_nonneg (fun i _=>(hb i).le)
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      ((mul_le_mul_of_nonneg_left hD hW).trans_eq (by ring)) _) (by norm_num)
  · have hZero : guardedHostMean T P pay H 0 G=0 := by cases H <;> simp [guardedHostMean,h0]
    rw [hZero]
    exact mul_nonneg (by norm_num) (add_nonneg (sum_nonneg fun i hi=>hM i (mem_range.mp hi)) (sq_nonneg _))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
