module

public import TrueFourCycleEffectiveMixedNativePositive
public import TrueFourCycleEffectiveMixedDuplicateShortFactor
@[expose] public section

namespace JSP960.TrueFourCycle
open Matrix Filter Set Asymptotics
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Topology BigOperators
noncomputable section

theorem effective_native_duplicate_factor_small :
    ∀ᶠ N : ℕ in atTop, ∀ i≤lowerCommonSteps N, ∀ U V b : ℝ,
    0≤U → 0≤V → 0≤b → b≤2 →
    U≤degreeGateNormHorizon (sharedBFLD N i) →
    V≤degreeGateNormHorizon (sharedBFLD N i) →
      4/(sharedBFLD N i)*b*U*V≤1/2 := by
  have hε : 0<2*sharedCutEta := by norm_num [sharedCutEta]
  have h := (isLittleO_log_rpow_rpow_atTop (2:ℝ) hε).tendsto_div_nhds_zero
  have hNlim := h.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [hNlim (Iic_mem_nhds (by norm_num : (0:ℝ)<1/16)),
    eventually_ge_atTop (12:ℕ)] with N hSmall hN i hi U V b hU hV hb hb2 hUS hVS
  let D := sharedBFLD N i
  have hN3 : (3:ℝ)≤N := by exact_mod_cast (show 3≤N by omega)
  have hNpos : (0:ℝ)<N := by linarith
  obtain ⟨hD1,hD2,_,_,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hD : 0<D := zero_lt_one.trans_le hD1
  have hDpow : (N:ℝ)^(2*sharedCutEta)≤D := by
    have hco := wheel_integerCut_corridor hN (show 0≤sharedCutEta by norm_num [sharedCutEta])
      (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) i hi
    change _ ≤ wheelCutDensity N (N.choose 2:ℝ) i
    exact hco.2.2.1
  have hLog := effective_anchor_horizon_log hN3 hD hD2
  have hR : 0<(N:ℝ)^(2*sharedCutEta) := Real.rpow_pos_of_pos hNpos _
  have hL := mul_nonneg (Real.log_nonneg (by linarith : (1:ℝ)≤N)) (Real.log_nonneg (by linarith : (1:ℝ)≤N))
  change (Real.log (N:ℝ))^(2:ℝ)/(N:ℝ)^(2*sharedCutEta) ≤ 1/16 at hSmall
  have he : (Real.log (N:ℝ))^(2:ℝ)=(Real.log (N:ℝ))^2 := Real.rpow_natCast _ 2
  rw [he] at hSmall
  calc
    _ ≤ (4/D)*2*Real.log N*Real.log N := by
      change (4/D)*b*U*V ≤ _
      gcongr
      · exact hUS.trans hLog
      · exact hVS.trans hLog
    _ = 8*((Real.log N)^2/D) := by ring
    _ ≤ 8*((Real.log N)^2/(N:ℝ)^(2*sharedCutEta)) := by
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg _) hR hDpow) (by norm_num)
    _ ≤ _ := by linarith

#print axioms effective_native_duplicate_factor_small
end
end JSP960.TrueFourCycle

