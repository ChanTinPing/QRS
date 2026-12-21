module

public import TrueFourCycleEffectiveRelativeCorePhysicalNumbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Filter Set JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section

theorem effective_core_gap_power (N i : ℕ) (hN : 12≤N) (hi : i≤lowerCommonSteps N)
    {v : ℝ} (hv : v≤canonicalBFLGamma/10000) :
    let h := sharedBFLD N i
    let X := (N:ℝ)^v
    X^3/h≤(N:ℝ)^(-sharedCutEta/2)/Real.sqrt h := by
  intro h X
  have hN₁ : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hN₀ : (0:ℝ)<N := zero_lt_one.trans_le hN₁
  have hh : 0<h := zero_lt_one.trans_le (native_moving_stripe_pointwise N hN i hi).1
  have hLo : (N:ℝ)^(2*sharedCutEta)≤h :=
    (wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi).2.2.1
  have hS : (N:ℝ)^sharedCutEta≤Real.sqrt h := by
    apply (Real.le_sqrt (Real.rpow_nonneg hN₀.le _) hh.le).mpr
    rw [←Real.rpow_mul_natCast hN₀.le,show sharedCutEta*(2:ℕ)=2*sharedCutEta by push_cast; ring]
    exact hLo
  have hV : 3*v≤sharedCutEta/2 := by
    norm_num [canonicalBFLGamma,canonicalBFLM] at hv
    norm_num [sharedCutEta]
    linarith only [hv]
  have hx : X^3≤(N:ℝ)^(sharedCutEta/2) := by
    unfold X
    rw [←Real.rpow_mul_natCast hN₀.le]
    exact Real.rpow_le_rpow_of_exponent_le hN₁ (by push_cast; linarith only [hV])
  have hpow : (N:ℝ)^(sharedCutEta/2)/(N:ℝ)^sharedCutEta=(N:ℝ)^(-sharedCutEta/2) := by
    rw [←Real.rpow_sub hN₀]
    congr 1
    ring
  have hI : X^3/Real.sqrt h≤(N:ℝ)^(-sharedCutEta/2) :=
    (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN₀ _) hS).trans
      ((div_le_div_of_nonneg_right hx (Real.rpow_nonneg hN₀.le _)).trans_eq hpow)
  have he : X^3/h=(X^3/Real.sqrt h)/Real.sqrt h := by
    rw [div_div,Real.mul_self_sqrt hh.le]
  rw [he]
  exact div_le_div_of_nonneg_right hI (Real.sqrt_nonneg h)

#print axioms effective_core_gap_power
end
end JSP960.TrueFourCycle
