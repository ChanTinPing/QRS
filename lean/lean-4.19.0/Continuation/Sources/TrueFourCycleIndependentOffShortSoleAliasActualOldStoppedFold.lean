module

public import TrueFourCycleIndependentOffShortSoleAliasActualOldBankCell
public import TrueFourCycleIndependentOffShortActualStoppedCalibratedPorts
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive JSP960.BookSingleSurvival.IntegerCut
open scoped Classical BigOperators Topology
noncomputable section

/-- Quantitative endpoint for the actual two stopped seed banks.
Column and old-label charges are pointwise on the same host, so
the only expectation input is the proved fixed-size wheel spread. -/
theorem off_short_old_actual_stopped_bank_fold (a b : ℕ) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,∀ shared : Bool,
    ∀ M Q : ℝ,0≤M → 0≤Q →
    let u := 1+a+b
    let h := wheelCutDensity N (lowerCommonM₀ N) i
    let S := degreeGateNormHorizon h
    ∀ (B : Graph→(Fin (u+1)→Fin N)→Fin 3→ℝ),
    (∀ G,offShortReleaseGood N i G→∀ q j,
      B G q j≤M*(Q*((a+b).choose a:ℝ)*h⁻¹^u*S^u*((3*Real.exp 2)*h))) →
    guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
      (fun G=>∑ q∈offShortAliasFixedLiveWheelBank N u shared,
        hostSeedIndicator (offShortAliasFixedSeed N u shared q) G * (∑ j : Fin 3,B G q j))
      i 0 (physicalCompleteGraph N) ≤
      18*Real.exp 2*M*Q*((a+b).choose a:ℝ)*S^u*((N:ℝ)*h) := by
  let u := 1+a+b
  filter_upwards [off_short_alias_actual_fixed_wheel_width u,eventually_ge_atTop (12:ℕ)] with N hSpread hN
  intro i hi shared M Q hM hQ _u h S B hB
  have hi' : i≤actualCut offDeepEta N := by
    norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hi ⊢
    exact hi
  obtain ⟨_,_,hLo,_⟩ := wheel_integerCut_corridor hN
    (show 0≤offDeepEta by norm_num [offDeepEta])
    (show offDeepEta≤1/2 by norm_num [offDeepEta]) i hi'
  have hN0 : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh : 0<h := (Real.rpow_pos_of_pos hN0 _).trans_le hLo
  have hS : 0≤S := (degree_gate_normal_horizon_pos h hh).le
  let C := Q*((a+b).choose a:ℝ)*h⁻¹^u*S^u*((3*Real.exp 2)*h)
  have hC : 0≤C := by unfold C; positivity
  let F (G : Graph) := ∑ q∈offShortAliasFixedLiveWheelBank N u shared,
    hostSeedIndicator (offShortAliasFixedSeed N u shared q) G
  refine (off_fresh_short_guarded_host_mono_at_terminal (physicalCompleteOffers N)
    (offShortReleaseGood N) _ (fun G=>3*(M*C)*F G) 0 i (physicalCompleteGraph N)
    (fun G hg=>?_)).trans ?_
  · have hg' : offShortReleaseGood N i G := by simpa using hg
    exact off_short_actual_old_paid_bank N u G shared M C (B G) (hB G hg')
  · rw [guardedHostMean_mul]
    refine (mul_le_mul_of_nonneg_left (hSpread i hi shared) (by positivity : 0≤3*(M*C))).trans_eq ?_
    have hinv : h⁻¹^u*h^u=1 := by rw [←mul_pow,inv_mul_cancel₀ hh.ne',one_pow]
    unfold C
    calc
      _ = (18*Real.exp 2*M*Q*((a+b).choose a:ℝ)*S^u*((N:ℝ)*h))*(h⁻¹^u*h^u) := by ring
      _ = _ := by rw [hinv,mul_one]

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
