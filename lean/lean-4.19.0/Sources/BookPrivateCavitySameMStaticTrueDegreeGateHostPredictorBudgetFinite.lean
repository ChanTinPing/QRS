module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostWalkCosts
public import BookPrivateCavitySameMStaticTrueDegreeGateHostCumulativeDrift
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

def degreeGatePhysicalPredictorStep {V : Type*} (F : Graph→V→ℝ) (_ : ℕ) (G : Graph) (q : Offer) (v : V) : ℝ :=
  F (removeOffer G q) v-F G v

def degreeGatePredictorDriftCost {V : Type*} [Fintype V]
    (T : Finset Offer) (F : Graph→V→ℝ) (b : ℕ→ℝ) (i : ℕ) (G : Graph) : ℝ :=
  degreeGateVectorSq (degreeGateMeanStep (liveProposals T G) (degreeGatePhysicalPredictorStep F i G))/b i

def degreeGateStoppedHostMean (T : Finset Offer) (active : ℕ→Graph→Prop)
    (a : Graph→ℝ) : ℕ→ℕ→Graph→ℝ
  | 0,_,G=>a G
  | n+1,i,G=>
    let R := liveProposals T G
    if active i G ∧ R.Nonempty then
      (∑ q∈R,degreeGateStoppedHostMean T active a n (i+1) (removeOffer G q))/(R.card:ℝ)
    else a G

theorem degree_gate_guarded_host_mean_le_stopped (T : Finset Offer) (active : ℕ→Graph→Prop)
    (a : Graph→ℝ) (ha : ∀ G,0≤a G) (n i : ℕ) (G : Graph) :
    guardedHostMean T (fun i G=>active i G ∧ (liveProposals T G).Nonempty) a n i G≤
      degreeGateStoppedHostMean T active a n i G := by
  induction n generalizing i G with
  | zero =>
    by_cases h : active i G ∧ (liveProposals T G).Nonempty
    · simp [guardedHostMean,degreeGateStoppedHostMean,h]
    · simp [guardedHostMean,degreeGateStoppedHostMean,h,ha]
  | succ n ih =>
    by_cases h : active i G ∧ (liveProposals T G).Nonempty
    · simp only [guardedHostMean,degreeGateStoppedHostMean,ite_eq_left h]
      exact div_le_div_of_nonneg_right (sum_le_sum fun q _=>ih (i+1) (removeOffer G q)) (Nat.cast_nonneg _)
    · simp [guardedHostMean,degreeGateStoppedHostMean,h,ha]

set_option maxHeartbeats 800000 in
theorem degree_gate_stopped_predictor_energy_budget {V : Type*} [Fintype V]
    (T : Finset Offer) (active : ℕ→Graph→Prop) (F : Graph→V→ℝ) (b : ℕ→ℝ)
    (hb : ∀ i,0<b i) (n i : ℕ) (G : Graph) (F₀ z u : V→ℝ) (S c W : ℝ)
    (hS : 0≤S) (hc : 0≤c) (hW : S+(∑ j∈range n,b (i+j))≤W)
    (hDec : ∀ v,F G v=F₀ v+z v+u v) (hu : degreeGateVectorSq u≤S*c) :
    degreeGateStoppedHostMean T active (fun G=>degreeGateVectorSq (F G)) n i G≤
      3*(degreeGateVectorSq F₀+
        degreeGateInnovationEnergy T active (degreeGatePhysicalPredictorStep F) n i G z+
        W*(c+degreeGateBracketTotal T active (degreeGatePredictorDriftCost T F b) n i G)) := by
  induction n generalizing i G z u S c with
  | zero =>
    simp only [degreeGateStoppedHostMean,degreeGateInnovationEnergy,degreeGateBracketTotal,add_zero]
    have H := degree_gate_energy_three_sum F₀ z u
    have hE : F G=(fun v=>F₀ v+z v+u v) := funext hDec
    rw [←hE] at H
    have hSW : S≤W := by simpa using hW
    exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hu.trans (mul_le_mul_of_nonneg_right hSW hc)) _) (by norm_num))
  | succ n ih =>
    let R := liveProposals T G
    by_cases h : active i G ∧ R.Nonempty
    · have h' : active i G ∧ (liveProposals T G).Nonempty := h
      let step := degreeGatePhysicalPredictorStep F
      let d := degreeGateMeanStep R (step i G)
      let Z := fun q v=>z v+step i G q v-d v
      let U := fun v=>u v+d v
      let c' := c+degreeGateVectorSq d/b i
      have hc' : 0≤c' := add_nonneg hc (div_nonneg (degree_gate_vector_sq_nonnegative _) (hb i).le)
      have hS' : 0≤S+b i := add_nonneg hS (hb i).le
      have hU : degreeGateVectorSq U≤(S+b i)*c' :=
        degree_gate_drift_energy_accumulate u d S (b i) c hS (hb i) hc hu
      have hW' : S+b i+(∑ j∈range n,b (i+1+j))≤W := by
        rw [sum_range_succ'] at hW
        have hShift (j : ℕ) : i+1+j=i+(j+1) := by omega
        simp only [hShift,Nat.add_zero] at hW ⊢
        linarith only [hW]
      have hDec' (q : Offer) (v : V) : F (removeOffer G q) v=F₀ v+Z q v+U v := by
        dsimp [Z,U,step,degreeGatePhysicalPredictorStep]
        rw [hDec v]
        ring
      have hEach (q : Offer) :
          degreeGateStoppedHostMean T active (fun G=>degreeGateVectorSq (F G)) n (i+1) (removeOffer G q)≤
            3*(degreeGateVectorSq F₀+
              degreeGateInnovationEnergy T active step n (i+1) (removeOffer G q) (Z q)+
              W*(c'+degreeGateBracketTotal T active (degreeGatePredictorDriftCost T F b) n (i+1) (removeOffer G q))) :=
        ih _ _ _ _ _ _ hS' hc' hW' (hDec' q) hU
      have hR : ((R.card):ℝ)≠0 := Nat.cast_ne_zero.mpr h.2.card_ne_zero
      unfold degreeGateStoppedHostMean degreeGateInnovationEnergy degreeGateBracketTotal
      change (if active i G ∧ R.Nonempty then _ else _)≤_
      simp only [ite_eq_left h,ite_eq_left h']
      refine (div_le_div_of_nonneg_right (sum_le_sum fun q _=>hEach q) (Nat.cast_nonneg _)).trans_eq ?_
      change (∑ q∈R,3*(degreeGateVectorSq F₀+
        degreeGateInnovationEnergy T active step n (i+1) (removeOffer G q) (Z q)+W*(c'+
          degreeGateBracketTotal T active (degreeGatePredictorDriftCost T F b) n (i+1) (removeOffer G q))))/(R.card:ℝ)=_
      simp only [mul_add,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
      dsimp only [c',degreeGatePredictorDriftCost,d,step,R,Z]
      field_simp [hR]
      ring
    · have h' : ¬(active i G ∧ (liveProposals T G).Nonempty) := h
      have H := degree_gate_energy_three_sum F₀ z u
      have hE : F G=(fun v=>F₀ v+z v+u v) := funext hDec
      rw [←hE] at H
      have hSW : S≤W := (le_add_of_nonneg_right
        (sum_nonneg fun j _=>(hb (i+j)).le)).trans hW
      simp only [degreeGateStoppedHostMean,degreeGateInnovationEnergy,degreeGateBracketTotal,ite_eq_right h',add_zero]
      exact H.trans (mul_le_mul_of_nonneg_left (add_le_add_right (hu.trans (mul_le_mul_of_nonneg_right hSW hc)) _) (by norm_num))

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
