module

public import TrueFourCycleIndependentOffShortActualRejectedPortForkDebt
public import TrueFourCycleIndependentOffShortTrueRerootNormalizedCount
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.TerminalDegreeAdaptive
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical BigOperators
noncomputable section

/-- Sum the per-port genuine rejected prefix bound over a subroster
of the actual re-rooted marks and take one common stopped expectation.
The port radius M is uniformly supplied by local size plus trunk cap. -/
theorem off_short_actual_stopped_rejected_ports
    (N i d M J a b : ℕ) (good : ℕ→Graph→Prop)
    (hWheel : ∀ G,good i G → offDeepWheelGood N i G)
    (h q U : ℝ) (hEq : h=wheelCutDensity N (lowerCommonM₀ N) i)
    (hq : 0≤q)
    (P : Graph→Finset DegreeGateHostMarkedObject)
    (s : ∀ G, (P G) → OffFreshBackwardState G)
    (A : ∀ G, (P G)→ℕ→
      Finset (List (OffFreshBackwardMove G (liveProposals (physicalCompleteOffers N) G))))
    (hPort : ∀ G,good i G→P G⊆degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G)
    (hCap : ∀ G,good i G→∀ p : (P G),(s G p).2.card+J≤M)
    (hReject : ∀ G,good i G→∀ p : (P G),∀ k≤J,∀ B∈A G p k,
      B.length=k ∧
      offFreshActualBackwardLegal (fun _ h=>(mem_filter.mp h).2) (s G p) B ∧
      ∃ j<k,offFreshActualBadLabelAt (s G p) B j)
    (hh : 1≤h) (hδ : (N:ℝ)^(-offDeepA)≤1)
    (hSmall : 2*(N:ℝ)^(-offDeepA)*degreeGateNormHorizon h≤1)
    (hClock : 2*degreeGateNormHorizon h=Real.log (1+2*h))
    (hWidth : guardedHostMean (physicalCompleteOffers N) good
      (fun G=>h⁻¹^(1+a+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ))
      i 0 (physicalCompleteGraph N)≤U) :
    guardedHostMean (physicalCompleteOffers N) good (fun G=>
      ∑ p∈(P G).attach, q*(∑ k∈range (J+1),((A G p k).card:ℝ)*degreeGateForkMass h a b (k+1) 1))
      i 0 (physicalCompleteGraph N) ≤
        (q*((a+b).choose a:ℝ)*(degreeGateNormHorizon h)^(1+a+b)*
          ((12*Real.exp 1)*(M:ℝ)*degreeGateNormHorizon h))*U := by
  let S := degreeGateNormHorizon h
  let C := q*((a+b).choose a:ℝ)*S^(1+a+b)*((12*Real.exp 1)*(M:ℝ)*S)
  have hS : 0≤S := (degree_gate_normal_horizon_pos h (by linarith)).le
  have hC : 0≤C := by dsimp [C]; positivity
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N) good _
    (fun G=>C*(h⁻¹^(1+a+b)*((degreeGateNativeMarkedSector N d (a+1) (b+1) 1 G).card:ℝ)))
    0 i (physicalCompleteGraph N) (fun G hg=>?_)).trans ?_
  · have hg' : good i G := by simpa using hg
    calc
      _ ≤ ∑ _p∈(P G).attach,C*h⁻¹^(1+a+b) := by
        apply Finset.sum_le_sum
        intro p _hp
        have hd := off_short_actual_rejected_port_fork_debt N i G (hWheel G hg')
          M J a b (s G p) (hCap G hg' p)
        have hd' := hd (hEq ▸ hh) hδ (hEq ▸ hSmall) (hEq ▸ hClock)
          (A G p) (hReject G hg' p)
        rw [←hEq] at hd'
        refine (mul_le_mul_of_nonneg_left hd' hq).trans_eq ?_
        change q*((((a+b).choose a:ℝ)*h⁻¹^(1+a+b)*S^(1+a+b))*
          ((12*Real.exp 1)*(M:ℝ)*S))=C*h⁻¹^(1+a+b)
        dsimp only [C]
        ring
      _ = C*(h⁻¹^(1+a+b)*((P G).card:ℝ)) := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card (hPort G hg')) (by positivity)) hC
  · rw [guardedHostMean_mul]
    exact mul_le_mul_of_nonneg_left hWidth hC

end
end JSP960.TrueFourCycle
