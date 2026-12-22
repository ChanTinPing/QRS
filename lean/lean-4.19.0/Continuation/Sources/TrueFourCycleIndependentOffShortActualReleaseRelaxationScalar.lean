module

public import TrueFourCycleIndependentOffShortActualReleaseWidthScalar
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter JSP960.TrueFourCycle
open JSP960.TerminalDegreeAdaptive
open scoped BigOperators Topology
noncomputable section

def offShortReleaseOldCap (L N : ℕ) : ℕ := 3+2*L+offShortReleaseCutoff L N

def offShortReleaseRelaxationPrice (B L N : ℕ) (h ζ : ℝ) : ℝ :=
  let S := degreeGateNormHorizon h
  let J := offShortReleaseCutoff L N
  (B:ℝ)*(max 1 (S*(2*(1+ζ))))^B+(2:ℝ)⁻¹^(J-2*L)*(9*Real.exp 4)*h^2+
    (12*Real.exp 1)*(offShortReleaseOldCap L N:ℝ)*S

def offShortReleaseEffectiveM (B L N : ℕ) (h ζ : ℝ) : ℝ :=
  offShortReleaseRelaxationPrice B L N h ζ/(12*Real.exp 1*degreeGateNormHorizon h)

/-- Exact head + first-old + finite upper multiplier at the chosen
J=2L+ceil(log²N), on the literal accepted-time density range. -/
theorem off_short_release_relaxation_scalar (B L : ℕ) :
    ∃ C : ℝ,0≤C ∧ ∀ᶠ N : ℕ in atTop,∀ h ζ : ℝ,1≤h→h≤N→0≤ζ→ζ≤1→
      0≤offShortReleaseRelaxationPrice B L N h ζ ∧
      offShortReleaseRelaxationPrice B L N h ζ≤C*(N:ℝ)^(offDeepEta/20) ∧
      (12*Real.exp 1)*offShortReleaseEffectiveM B L N h ζ*degreeGateNormHorizon h=
        offShortReleaseRelaxationPrice B L N h ζ := by
  let v := (offDeepEta/20)/((B+3:ℕ):ℝ)
  have hv : 0<v := by unfold v; exact div_pos (by norm_num [offDeepEta]) (by positivity)
  let C : ℝ := (B:ℝ)*4^B+9*Real.exp 4+
    (12*Real.exp 1)*(4*(L:ℝ)+5)
  have hCast : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLog := hCast.eventually ((isLittleO_log_rpow_atTop hv).bound (show (0:ℝ)<1 by norm_num))
  refine ⟨C,by unfold C; positivity,?_⟩
  filter_upwards [hLog,off_short_release_cutoff_scalar L,eventually_ge_atTop (12:ℕ)]
    with N hLogN hJ hN
  intro h ζ hh hhN hζ hζ1
  have hN12 : (12:ℝ)≤N := by exact_mod_cast hN
  have hN1 : (1:ℝ)≤N := by linarith
  have hN0 : (0:ℝ)<N := by linarith
  let Y := (N:ℝ)^v
  let S := degreeGateNormHorizon h
  have hY : 1≤Y := Real.one_le_rpow hN1 hv.le
  have hS : 0<S := degree_gate_normal_horizon_pos h (by linarith)
  have hL : Real.log (N:ℝ)≤Y := by
    simpa only [Y,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN1),
      abs_of_nonneg (Real.rpow_nonneg hN0.le _),one_mul] using hLogN
  have hSY : S≤Y := (normalizedFinalTime_le_log (by linarith : (3:ℝ)≤N) (by linarith) hhN).trans hL
  have hYpow (k : ℕ) (hk : k≤B+3) : Y^k≤(N:ℝ)^(offDeepEta/20) := by
    unfold Y
    rw [←Real.rpow_natCast,←Real.rpow_mul hN0.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    calc
      _ ≤ v*((B+3:ℕ):ℝ) := mul_le_mul_of_nonneg_left (by exact_mod_cast hk) hv.le
      _ = _ := by unfold v; exact div_mul_cancel₀ _ (by positivity)
  have hmax : max 1 (S*(2*(1+ζ)))≤4*Y := by
    apply max_le
    · linarith
    · rw [mul_comm (4:ℝ) Y]
      exact mul_le_mul hSY (by linarith) (by positivity) (by linarith)
  have hHead : (B:ℝ)*(max 1 (S*(2*(1+ζ))))^B≤(B:ℝ)*4^B*((N:ℝ)^(offDeepEta/20)) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hmax _) (by positivity)).trans ?_
    rw [mul_pow,←mul_assoc]
    exact mul_le_mul_of_nonneg_left (hYpow B (by omega)) (by positivity)
  have hLogSq : (Real.log (N:ℝ))^2≤Y^2 := pow_le_pow_left₀ (Real.log_nonneg hN1) hL 2
  have hYsq : 1≤Y^2 := by nlinarith
  have hCap : (offShortReleaseOldCap L N:ℝ)≤(4*(L:ℝ)+5)*Y^2 := by
    unfold offShortReleaseOldCap offShortReleaseCutoff
    push_cast
    have hCeil := Nat.ceil_lt_add_one (sq_nonneg (Real.log (N:ℝ)))
    have hL' := mul_le_mul_of_nonneg_left hYsq (show 0≤4*(L:ℝ)+4 by positivity)
    nlinarith only [hCeil,hLogSq,hL']
  have hOld : (offShortReleaseOldCap L N:ℝ)*S ≤
      (4*(L:ℝ)+5)*((N:ℝ)^(offDeepEta/20)) := by
    refine (mul_le_mul hCap hSY hS.le (by positivity)).trans ?_
    rw [mul_assoc,show Y^2*Y=Y^3 by ring]
    exact mul_le_mul_of_nonneg_left (hYpow 3 (by omega)) (by positivity)
  have hUpper := (hJ.2 h hh hhN).1
  have hExtra := Real.one_le_rpow hN1 (show 0≤offDeepEta/20 by norm_num [offDeepEta])
  unfold offShortReleaseEffectiveM
  refine ⟨?_,?_,?_⟩
  · unfold offShortReleaseRelaxationPrice
    positivity
  · unfold offShortReleaseRelaxationPrice C
    have hUpper' := hUpper.trans
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hExtra (show 0≤9*Real.exp 4 by positivity))
    have hOld' := mul_le_mul_of_nonneg_left hOld (show 0≤12*Real.exp 1 by positivity)
    nlinarith only [hHead,hUpper',hOld']
  · have hPositive : 0 < 12*Real.exp 1*degreeGateNormHorizon h := mul_pos (by positivity) hS
    rw [mul_comm (12*Real.exp 1),mul_assoc,div_mul_cancel₀ _ hPositive.ne']

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
