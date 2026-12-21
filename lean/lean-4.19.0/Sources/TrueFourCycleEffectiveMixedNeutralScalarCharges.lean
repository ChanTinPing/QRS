module

public import TrueFourCycleEffectiveMixedNeutralUnitBudget
public import TrueFourCycleEffectiveMixedNativeDuplicate
public import TrueFourCycleEffectiveMixedShortNativeGate
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Filter Set Asymptotics
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookPrivateCavity
noncomputable section

theorem effective_neutral_phase_square_envelope {h U : ℝ}
    (hh : 1≤h) (hU : 0≤U) (hUS : U≤degreeGateNormHorizon h) :
    Real.exp (U+U)≤3*h*Real.exp U := by
  have hS : 2*(degreeGateNormHorizon h)=Real.log (1+2*h) := by
    unfold degreeGateNormHorizon
    ring
  have hE : Real.exp U≤3*h := by
    calc
      _ ≤ Real.exp (U+U) := Real.exp_monotone (by linarith)
      _ ≤ Real.exp (2*degreeGateNormHorizon h) := Real.exp_monotone (by linarith)
      _ = 1+2*h := by rw [hS,Real.exp_log (by linarith)]
      _ ≤ _ := by linarith
  rw [Real.exp_add]
  exact mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le

theorem effective_neutral_physical_endpoint_caps {U : ℝ} {M A : ℝ}
    (hM : M≤A*Real.exp U) :
    ((Real.exp (-U))^2)*M≤A*Real.exp (-U) := by
  refine (mul_le_mul_of_nonneg_left hM (by positivity)).trans_eq ?_
  rw [sq]
  calc
    _ = A*(Real.exp (-U)*Real.exp (-U)*Real.exp U) := by ring
    _ = _ := by rw [←Real.exp_add,←Real.exp_add,show -U+-U+U= -U by ring]

theorem effective_short_neutral_spoke_scalar {h U A : ℝ} (p q : ℕ)
    (hh : 0<h) (hU : 0≤U)
    (hA : |A|≤((4/h)^(p+q+2)*2*(U^p/(p.factorial:ℝ))*
                (U^q/(q.factorial:ℝ)))*min (U*(Real.exp U-1)) (U*(Real.exp U-1))) :
    |A|≤ (4^(p+q+2)*2*(U^p/(p.factorial:ℝ))*(U^q/(q.factorial:ℝ))*U*Real.exp U) /
      h^(p+q+2) := by
  rw [min_self] at hA
  refine (hA.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sub_le_self (Real.exp U) (by norm_num)) hU) (by positivity))).trans_eq ?_
  rw [div_pow]
  ring

#print axioms effective_neutral_phase_square_envelope
end
end JSP960.TrueFourCycle

