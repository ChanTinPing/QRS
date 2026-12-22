module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostVectorInnovation
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Keep the jump from a last good pre-state and freeze the actual
uniform accepted-triangle walk at the first non-active pre-state. -/
def degreeGateInnovationEnergy {V : Type*} [Fintype V] (T : Finset Offer)
    (active : ℕ→Graph→Prop) (step : ℕ→Graph→Offer→V→ℝ) :
    ℕ→ℕ→Graph→(V→ℝ)→ℝ
  | 0,_,_,z => degreeGateVectorSq z
  | n+1,i,G,z =>
    let A := liveProposals T G
    if active i G ∧ A.Nonempty then
      (∑ q∈A,degreeGateInnovationEnergy T active step n (i+1) (removeOffer G q)
        (fun v=>z v+step i G q v-degreeGateMeanStep A (step i G) v))/(A.card:ℝ)
    else degreeGateVectorSq z

def degreeGateInnovationBracket {V : Type*} [Fintype V] (T : Finset Offer)
    (active : ℕ→Graph→Prop) (step : ℕ→Graph→Offer→V→ℝ) (i : ℕ) (G : Graph) : ℝ :=
  let A := liveProposals T G
  if active i G ∧ A.Nonempty then
    (∑ q∈A,degreeGateVectorSq (step i G q))/(A.card:ℝ)-
      degreeGateVectorSq (degreeGateMeanStep A (step i G))
  else 0

def degreeGateBracketTotal (T : Finset Offer) (active : ℕ→Graph→Prop)
    (a : ℕ→Graph→ℝ) : ℕ→ℕ→Graph→ℝ
  | 0,_,_ => 0
  | n+1,i,G =>
    let A := liveProposals T G
    if active i G ∧ A.Nonempty then
      a i G+(∑ q∈A,degreeGateBracketTotal T active a n (i+1) (removeOffer G q))/(A.card:ℝ)
    else 0

theorem degree_gate_innovation_energy_exact {V : Type*} [Fintype V] (T : Finset Offer)
    (active : ℕ→Graph→Prop) (step : ℕ→Graph→Offer→V→ℝ) (n i : ℕ) (G : Graph) (z : V→ℝ) :
    degreeGateInnovationEnergy T active step n i G z=degreeGateVectorSq z+
      degreeGateBracketTotal T active (degreeGateInnovationBracket T active step) n i G := by
  induction n generalizing i G z with
  | zero=>simp [degreeGateInnovationEnergy,degreeGateBracketTotal]
  | succ n ih=>
    by_cases h : active i G ∧ (liveProposals T G).Nonempty
    · simp only [degreeGateInnovationEnergy,degreeGateBracketTotal,degreeGateInnovationBracket,ite_eq_left h,ih,sum_add_distrib,add_div]
      rw [degree_gate_step_vector_innovation _ h.2]
      ring
    · simp [degreeGateInnovationEnergy,degreeGateBracketTotal,h]

theorem degree_gate_innovation_energy_deterministic_budget {V : Type*} [Fintype V] (T : Finset Offer)
    (active : ℕ→Graph→Prop) (step : ℕ→Graph→Offer→V→ℝ)
    (b : ℕ→ℝ) (hb : ∀ i,0≤b i)
    (hStep : ∀ i G,active i G→∀ q∈liveProposals T G,degreeGateVectorSq (step i G q)≤b i)
    (n i : ℕ) (G : Graph) (z : V→ℝ) :
    degreeGateInnovationEnergy T active step n i G z≤degreeGateVectorSq z+(∑ j∈range n,b (i+j)) := by
  rw [degree_gate_innovation_energy_exact]
  apply add_le_add_right
  induction n generalizing i G with
  | zero=>simp [degreeGateBracketTotal]
  | succ n ih =>
    by_cases h : active i G ∧ (liveProposals T G).Nonempty
    · have hA : (0:ℝ)<(liveProposals T G).card := by exact_mod_cast card_pos.mpr h.2
      have hHere : (∑ q∈liveProposals T G,degreeGateVectorSq (step i G q))/((liveProposals T G).card:ℝ)≤b i := by
        apply (div_le_iff₀ hA).mpr
        exact (sum_le_sum (fun q hq=>hStep i G h.1 q hq)).trans_eq (by simp [mul_comm])
      have hTail : (∑ q∈liveProposals T G,
          degreeGateBracketTotal T active (degreeGateInnovationBracket T active step) n (i+1) (removeOffer G q))/
          ((liveProposals T G).card:ℝ)≤∑ j∈range n,b ((i+1)+j) := by
        apply (div_le_iff₀ hA).mpr
        exact (sum_le_sum (fun q _=>ih (i+1) (removeOffer G q))).trans_eq (by simp [mul_comm])
      simp only [degreeGateBracketTotal,degreeGateInnovationBracket,ite_eq_left h]
      rw [sum_range_succ']
      have hshift : (∑ j∈range n,b (i+(j+1)))=(∑ j∈range n,b ((i+1)+j)) := by
        congr 1; funext j; congr 1; omega
      rw [hshift]
      simp only [Nat.add_zero]
      linarith only [hHere,hTail,degree_gate_vector_sq_nonnegative (degreeGateMeanStep (liveProposals T G) (step i G))]
    · simp only [degreeGateBracketTotal,ite_eq_right h]
      exact sum_nonneg fun j _=>hb (i+j)

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
