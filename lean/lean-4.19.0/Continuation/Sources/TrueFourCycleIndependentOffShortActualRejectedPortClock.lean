module

public import TrueFourCycleIndependentOffShortFirstRejectPrefixSuffix
public import TrueFourCycleFreshShortBackwardsActualPayment
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Actual rejected backwards paths at one true pivot. Reuse the
existing source-level tagged word payment over prefix / bad step /
suffix, then substitute the native common-clock horizon. The bound
charges the full rejected list, not an abstract independent scan. -/
theorem off_short_actual_rejected_port_clock
    (N i : ℕ) (G : Graph) (hG : offDeepWheelGood N i G)
    (M J : ℕ) (s : OffFreshBackwardState G) (hCap : s.2.card+J≤M) :
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let δ := (N:ℝ)^(-offDeepA)
    let S := degreeGateNormHorizon h
    let T := liveProposals (physicalCompleteOffers N) G
    let hw : ∀ τ∈T,Eligible G τ := fun _ h=>(mem_filter.mp h).2
    1≤h → δ≤1 → 2*δ*S≤1 → 2*S=Real.log (1+2*h) →
    ∀ A : ℕ→Finset (List (OffFreshBackwardMove G T)),
      (∀ k≤J,∀ B∈A k,B.length=k ∧ offFreshActualBackwardLegal hw s B ∧
        ∃ j<k,offFreshActualBadLabelAt s B j) →
      (∑ k∈range (J+1),(S^k/(k.factorial:ℝ))*((A k).card/h^k)) ≤
      (12*Real.exp 1)*(M:ℝ)*S := by
  intro h δ S T hw hh hδ hSmall hClock A hA
  have hp : 0<h := by linarith
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hp).le
  have hTime := off_fresh_short_actual_backwards_time_debt N i G hG M J s hCap hp S S
    ⟨hS,le_rfl⟩ hSmall A hA
  refine hTime.trans ?_
  rw [hClock,Real.exp_log (by linarith)]
  have hA₁ : 2*(1+δ)*S≤4*S := by
    apply mul_le_mul_of_nonneg_right _ hS
    linarith
  have hA₂ : 1+2*h≤3*h := by linarith
  calc
    _ ≤ ((M:ℝ)/h)*((4*S)*Real.exp 1*(3*h)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact mul_le_mul (mul_le_mul_of_nonneg_right hA₁ (Real.exp_nonneg _))
        hA₂ (by linarith) (by positivity)
    _ = _ := by field_simp [hp.ne']; ring

end
end JSP960.TrueFourCycle
