module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostEdgeMassSchedule
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def degreeGateScalarDriftL1 (T : Finset Offer) (F : Graph→Unit→ℝ) (i : ℕ) (G : Graph) : ℝ :=
  |degreeGateMeanStep (liveProposals T G) (degreeGatePhysicalPredictorStep F i G) ()|

private theorem unit_abs_pay_three_parts (F₀ : ℝ) (z u : Unit→ℝ) (c b : ℝ)
    (hb : 0<b) (hu : |u ()|≤c) :
    |F₀+z ()+u ()|≤|F₀|+degreeGateVectorSq z/(2*b)+b/2+c := by
  refine ((abs_add _ _).trans (add_le_add_right (abs_add _ _) _)).trans ?_
  have h : |z ()|≤(z ())^2/(2*b)+b/2 := by
    apply (mul_le_mul_right (show 0<2*b by positivity)).1
    rw [show ((z ())^2/(2*b)+b/2)*(2*b)=(z ())^2+b^2 by
      field_simp [hb.ne']; ring]
    nlinarith only [sq_nonneg (|z ()|-b),sq_abs (z ())]
  rw [degree_gate_one_dimensional_energy]
  linarith only [h,hu]

set_option maxHeartbeats 850000 in
theorem degree_gate_stopped_scalar_predictor_l1 (T : Finset Offer) (active : ℕ→Graph→Prop)
    (F : Graph→Unit→ℝ) (b : ℝ) (hb : 0<b)
    (n i : ℕ) (G : Graph) (F₀ : ℝ) (z u : Unit→ℝ) (c : ℝ)
    (hDec : F G ()=F₀+z ()+u ()) (hu : |u ()|≤c) :
    degreeGateStoppedHostMean T active (fun G=>|F G ()|) n i G≤
      |F₀|+degreeGateInnovationEnergy T active (degreeGatePhysicalPredictorStep F) n i G z/(2*b)+b/2+
        (c+degreeGateBracketTotal T active (degreeGateScalarDriftL1 T F) n i G) := by
  induction n generalizing i G z u c with
  | zero =>
    simp only [degreeGateStoppedHostMean,degreeGateInnovationEnergy,degreeGateBracketTotal,add_zero,hDec]
    exact unit_abs_pay_three_parts F₀ z u c b hb hu
  | succ n ih =>
    let R := liveProposals T G
    by_cases h : active i G ∧ R.Nonempty
    · have h' : active i G ∧ (liveProposals T G).Nonempty := h
      let step := degreeGatePhysicalPredictorStep F
      let d := degreeGateMeanStep R (step i G)
      let Z := fun q v=>z v+step i G q v-d v
      let U := fun v=>u v+d v
      let c' := c+|d ()|
      have hU : |U ()|≤c' := (abs_add _ _).trans (add_le_add_right hu _)
      have hDec' (q : Offer) : F (removeOffer G q) ()=F₀+Z q ()+U () := by
        dsimp [Z,U,step,degreeGatePhysicalPredictorStep]
        rw [hDec]
        ring
      have hEach (q : Offer) :
          degreeGateStoppedHostMean T active (fun G=>|F G ()|) n (i+1) (removeOffer G q)≤
            |F₀|+degreeGateInnovationEnergy T active step n (i+1) (removeOffer G q) (Z q)/(2*b)+b/2+
              (c'+degreeGateBracketTotal T active (degreeGateScalarDriftL1 T F) n (i+1) (removeOffer G q)) :=
        ih _ _ _ _ _ (hDec' q) hU
      have hR : ((R.card):ℝ)≠0 := Nat.cast_ne_zero.mpr h.2.card_ne_zero
      unfold degreeGateStoppedHostMean degreeGateInnovationEnergy degreeGateBracketTotal
      change (if active i G ∧ R.Nonempty then _ else _)≤_
      simp only [if_pos h,if_pos h']
      refine (div_le_div_of_nonneg_right (sum_le_sum fun q _=>hEach q) (Nat.cast_nonneg _)).trans_eq ?_
      change (∑ q∈R,(|F₀|+degreeGateInnovationEnergy T active step n (i+1) (removeOffer G q) (Z q)/(2*b)+b/2+
              (c'+degreeGateBracketTotal T active (degreeGateScalarDriftL1 T F) n (i+1) (removeOffer G q))))/(R.card:ℝ)=_
      simp only [sum_add_distrib,←sum_div,sum_const,nsmul_eq_mul]
      dsimp only [c',degreeGateScalarDriftL1,d,step,R,Z]
      field_simp [hR,hb.ne']
      ring
    · have h' : ¬(active i G ∧ (liveProposals T G).Nonempty) := h
      simp only [degreeGateStoppedHostMean,degreeGateInnovationEnergy,degreeGateBracketTotal,if_neg h',add_zero,hDec]
      exact unit_abs_pay_three_parts F₀ z u c b hb hu

theorem degree_gate_guarded_scalar_l1_budget (T : Finset Offer) (active : ℕ→Graph→Prop)
    (F : Graph→Unit→ℝ) (b : ℝ) (hb : 0<b) (M : ℕ→ℝ)
    (H : ℕ) (hM : ∀ i<H,0≤M i)
    (hStep : ∀ i<H,∀ G,active i G→∀ q∈liveProposals T G,
      degreeGateVectorSq (degreeGatePhysicalPredictorStep F i G q)≤M i)
    (G : Graph) :
    let good := fun i G=>active i G ∧ (liveProposals T G).Nonempty
    guardedHostMean T good (fun G=>|F G ()|) H 0 G≤
      |F G ()|+(∑ i∈range H,M i)/(2*b)+b/2+
        ∑ i∈range H,guardedHostMean T good (degreeGateScalarDriftL1 T F i) i 0 G := by
  intro good
  have h := degree_gate_stopped_scalar_predictor_l1 T active F b hb H 0 G (F G ()) 0 0 0
    (by simp) (by simp)
  have hM' := degree_gate_innovation_energy_window_budget T active (degreeGatePhysicalPredictorStep F)
    M H hM hStep H 0 G 0 (by simp)
  simp only [Nat.zero_add,Pi.zero_apply,degree_gate_one_dimensional_energy,zero_pow (by decide : (2:ℕ)≠0),zero_add] at hM'
  rw [degree_gate_walk_cost_is_sum_of_prefix_means] at h
  simp only [Nat.zero_add,zero_add] at h
  refine (degree_gate_guarded_host_mean_le_stopped T active _ (fun _=>abs_nonneg _) H 0 G).trans (h.trans ?_)
  exact add_le_add_right (add_le_add_right (add_le_add_left
    (div_le_div_of_nonneg_right hM' (by positivity)) _) _) _

#print axioms degree_gate_guarded_scalar_l1_budget

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
