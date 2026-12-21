module

public import TrueFourCycleEffectiveRelativeCoreOutsideCut
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Real JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology
noncomputable section

theorem effective_core_common_band_floor {h s m : ℝ}
    (hh : 1≤h) (hs : s≤degreeGateNormHorizon h)
    (hm : Real.exp (-s)/2≤ m) : 1/(4*Real.sqrt h)≤ m := by
  have h0 : 0<h := zero_lt_one.trans_le hh
  have hE : (Real.exp s)^2≤1+2*h := by
    rw [sq,←Real.exp_add]
    calc
      _ ≤ Real.exp (Real.log (1+2*h)) := by
        apply Real.exp_le_exp.mpr
        unfold degreeGateNormHorizon at hs
        linarith only [hs]
      _ = _ := Real.exp_log (by positivity)
  have hs' : Real.exp s≤2*Real.sqrt h := by
    apply (sq_le_sq₀ (Real.exp_nonneg _) (by positivity)).mp
    nlinarith only [hE,Real.sq_sqrt h0.le,hh]
  have hTail : 1/(4*Real.sqrt h)≤1/(2*Real.exp s) := by
    apply one_div_le_one_div_of_le (by positivity)
    linarith only [hs']
  apply hTail.trans
  rw [Real.exp_neg] at hm
  convert hm using 1
  ring

theorem effective_core_positive_port_tail_budget :
    ∀ᶠ N : ℕ in atTop, ∀ {h s m : ℝ}, 1≤h → h≤(N:ℝ) → s≤degreeGateNormHorizon h →
      Real.exp (-s)/2≤ m →
      (N:ℝ)^(-2:ℝ)≤((N:ℝ)^(-sharedCutEta/2)/Real.sqrt h)*m := by
  have hP : 0<1-sharedCutEta/2 := by norm_num [sharedCutEta]
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((tendsto_rpow_atTop hP).eventually_ge_atTop (4:ℝ)),eventually_ge_atTop (1:ℕ)] with N hLarge hN
  intro h s m hh hBound hs hm
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hh₀ := zero_lt_one.trans_le hh
  have hFloor := effective_core_common_band_floor hh hs hm
  calc
    _ ≤ (N:ℝ)^(-sharedCutEta/2)/(4*h) := by
      apply (le_div_iff₀ (by positivity)).mpr
      have H := mul_le_mul_of_nonneg_left (show 4*h≤4*(N:ℝ) from by linarith only [hBound])
        (Real.rpow_nonneg hN₀.le (-2:ℝ))
      have hPow : (N:ℝ)^(-2:ℝ)*(N:ℝ)=(N:ℝ)^(-1:ℝ) := by
        calc
          _ = (N:ℝ)^(-2:ℝ)*(N:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [←Real.rpow_add hN₀]; norm_num
      rw [show (N:ℝ)^(-2:ℝ)*(4*(N:ℝ))=4*((N:ℝ)^(-2:ℝ)*(N:ℝ)) by ring,hPow] at H
      refine H.trans ?_
      apply (mul_le_mul_iff_of_pos_right (show 0<(N:ℝ)^(1:ℝ) by positivity)).mp
      rw [mul_assoc,←Real.rpow_add hN₀,show (-1:ℝ)+1=0 by norm_num,
        ←Real.rpow_add hN₀,show -sharedCutEta/2+1=1-sharedCutEta/2 by ring,Real.rpow_zero,mul_one]
      exact hLarge
    _ = ((N:ℝ)^(-sharedCutEta/2)/Real.sqrt h)*(1/(4*Real.sqrt h)) := by
      rw [div_mul_div_comm,show Real.sqrt h*(4*Real.sqrt h)=4*h by
        nlinarith only [Real.sq_sqrt hh₀.le]]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFloor (by positivity)

#print axioms effective_core_common_band_floor
#print axioms effective_core_positive_port_tail_budget
end
end JSP960.TrueFourCycle
