module

public import TrueFourCycleLongInjectiveActualPhaseFold
public import TrueFourCycleLongInjectiveActualRetainedEndpoint
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set MeasureTheory
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology BigOperators
noncomputable section

theorem longInjective_exp_phase_exact (h : ℝ) (hh : 0≤h) :
    Real.exp (2*degreeGateNormHorizon h)=1+2*h := by
  unfold degreeGateNormHorizon
  rw [show 2*(Real.log (1+2*h)/2)=Real.log (1+2*h) by ring,Real.exp_log (by positivity)]

/-- Independent of probabilistic concentration: a square-root-density
relative precision of order n^(3g/8), with g the gradient gain, is
enough even after absolute pricing of the *entire* model cube. -/
theorem eventually_longInjective_phase_root_budget (gain : ℝ) (hg : 0<gain) :
    ∀ᶠ N : ℕ in atTop,∀ h S Main Tail δ α : ℝ,
      1≤h → 0≤S → S≤(N:ℝ)^(gain/32) →
      0≤Main → Main≤(N:ℝ)^(gain/8) →
      0≤Tail → Tail≤1 → 0≤δ →
      δ*Real.sqrt h≤(N:ℝ)^(3*gain/8) →
      S=degreeGateNormHorizon h →
      0≤α → α≤12*(N:ℝ)^(-1/2:ℝ) →
      α*(Main+Tail+δ*(S*Real.exp (2*S)))≤
        (N:ℝ)^(-1/2+gain/2)*Real.sqrt h := by
  have hC := tendsto_natCast_atTop_atTop.eventually
    ((tendsto_rpow_atTop (show 0<3*gain/32 by linarith)).eventually_ge_atTop (60:ℝ))
  filter_upwards [hC,eventually_ge_atTop (12:ℕ)] with N hC hN
  intro h S Main Tail δ α hh hS hSU hM hMU hT hTU hδ hδU hSh hA hAU
  let x := (N:ℝ)
  have hx₁ : 1≤x := by unfold x; exact_mod_cast (show 1≤N by omega)
  have hx : 0<x := by linarith
  have hs₁ : 1≤Real.sqrt h := by
    simpa using Real.sqrt_le_sqrt hh
  have hs₀ : 0≤Real.sqrt h := Real.sqrt_nonneg _
  have he := longInjective_exp_phase_exact h (zero_le_one.trans hh)
  rw [←hSh] at he
  have hCost : δ*(S*Real.exp (2*S))≤3*x^(13*gain/32)*Real.sqrt h := by
    have hU := mul_le_mul hSU hδU (mul_nonneg hδ hs₀) (Real.rpow_nonneg hx.le _)
    have hPow : x^(gain/32)*x^(3*gain/8)=x^(13*gain/32) := by
      rw [←Real.rpow_add hx]
      congr 1
      ring
    rw [hPow] at hU
    have H := mul_le_mul_of_nonneg_right hU (show 0≤3*Real.sqrt h by positivity)
    have HE : (S*(δ*Real.sqrt h))*(3*Real.sqrt h)=3*δ*S*h := by
      calc
        _ = (3*δ*S)*(Real.sqrt h)^2 := by ring
        _ = _ := by rw [Real.sq_sqrt (zero_le_one.trans hh)]
    rw [HE] at H
    rw [he]
    have HH := mul_le_mul_of_nonneg_left (show 1+2*h≤3*h by linarith) (mul_nonneg hδ hS)
    nlinarith only [H,HH]
  have hCmp : x^(gain/8)≤x^(13*gain/32) :=
    Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  have hOne : 1≤x^(13*gain/32) := by
    rw [←Real.rpow_zero x]
    exact Real.rpow_le_rpow_of_exponent_le hx₁ (by linarith)
  have hPref : Main+Tail+δ*(S*Real.exp (2*S))≤5*x^(13*gain/32)*Real.sqrt h := by
    have H := add_le_add (hMU.trans hCmp) (hTU.trans hOne)
    have H' := mul_le_mul_of_nonneg_left hs₁ (show 0≤x^(13*gain/32) by positivity)
    nlinarith only [hCost,H,H']
  have hScale : 60*x^(-1/2:ℝ)*x^(13*gain/32)≤x^(-1/2+gain/2) := by
    have H := mul_le_mul_of_nonneg_right hC
      (show 0≤x^(-1/2:ℝ)*x^(13*gain/32) by positivity)
    change 60*(x^(-1/2:ℝ)*x^(13*gain/32))≤
      x^(3*gain/32)*(x^(-1/2:ℝ)*x^(13*gain/32)) at H
    calc
      _ = 60*(x^(-1/2:ℝ)*x^(13*gain/32)) := by ring
      _ ≤ x^(3*gain/32)*(x^(-1/2:ℝ)*x^(13*gain/32)) := H
      _ = _ := by
        rw [←Real.rpow_add hx (-1/2:ℝ) (13*gain/32),
          ←Real.rpow_add hx (3*gain/32) (-1/2+13*gain/32)]
        congr 1
        ring
  calc
    _ ≤ (12*x^(-1/2:ℝ))*(5*x^(13*gain/32)*Real.sqrt h) :=
      mul_le_mul hAU hPref (by positivity) (by positivity)
    _ = (60*x^(-1/2:ℝ)*x^(13*gain/32))*Real.sqrt h := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hScale hs₀

end
end JSP960.TrueFourCycle
