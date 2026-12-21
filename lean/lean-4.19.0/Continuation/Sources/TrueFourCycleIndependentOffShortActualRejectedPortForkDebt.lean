module

public import TrueFourCycleIndependentOffShortActualRejectedPortClock
public import TrueFourCycleIndependentOffShortTrueWeightedPivotCap
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- The actual paired leading weight lost to rejection at one local
port. The same common clock controls the retained and rejected rosters. -/
theorem off_short_actual_rejected_port_fork_debt
    (N i : ℕ) (G : Graph) (hG : offDeepWheelGood N i G)
    (M J a b : ℕ) (s : OffFreshBackwardState G) (hCap : s.2.card+J≤M) :
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let δ := (N:ℝ)^(-offDeepA)
    let S := degreeGateNormHorizon h
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    1≤h → δ≤1 → 2*δ*S≤1 → 2*S=Real.log (1+2*h) →
    ∀ A : ℕ→Finset (List (OffFreshBackwardMove G T)),
      (∀ k≤J,∀ B∈A k,B.length=k ∧ offFreshActualBackwardLegal hw s B ∧
        ∃ j<k,offFreshActualBadLabelAt s B j) →
      (∑ k∈range (J+1), ((A k).card:ℝ)*degreeGateForkMass h a b (k+1) 1)≤
      (((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b))*((12*Real.exp 1)*(M:ℝ)*S) := by
  intro h δ S T hw hh hδ hSmall hClock A hA
  have hp : 0<h := by linarith
  let C : ℝ := ((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b)
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  calc
    _ ≤ ∑ k∈range (J+1),C*((S^k/(k.factorial:ℝ))*((A k).card/h^k)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [←mul_assoc]
      have hEq : ((A k).card:ℝ)*degreeGateForkMass h a b (k+1) 1 =
          (h^k*degreeGateForkMass h a b (k+1) 1)*((A k).card/h^k) := by
        field_simp [hp.ne']
        ring
      rw [hEq]
      exact mul_le_mul_of_nonneg_right (off_short_one_port_fork_majorant h hp a b k) (by positivity)
    _ = C*(∑ k∈range (J+1),(S^k/(k.factorial:ℝ))*((A k).card/h^k)) :=
      (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (off_short_actual_rejected_port_clock N i G hG M J s hCap
        hh hδ hSmall hClock A hA) (by positivity)

end
end JSP960.TrueFourCycle
