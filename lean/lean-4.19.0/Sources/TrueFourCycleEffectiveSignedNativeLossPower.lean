module

public import TrueFourCycleEffectiveRelativeCorePhysicalNumbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.RemovalTerminalLaw
open scoped Topology
noncomputable section

set_option maxHeartbeats 1600000 in
theorem effective_signed_native_loss_power {v : ℝ} (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop, ∀ i≤lowerCommonSteps N,
      let X := (N:ℝ)^v
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      (N:ℝ)^(8192*v)*(12000*X^5*ζ*degreeGateNormHorizon h)≤(N:ℝ)^(-canonicalBFLGamma/10) := by
  let v' := v+canonicalBFLGamma/(10*8198)
  have hΓ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hExp : v'*(8198:ℝ)=8198*v+canonicalBFLGamma/10 := by unfold v'; ring
  have hCmp : v'*(8198:ℝ)<canonicalBFLGamma := by rw [hExp]; linarith only [hΓ,hvε]
  filter_upwards [effective_core_physical_numbers hv hvε,
    native_moving_stripe_uniform_small v' 12000 1 8198 (by norm_num) (by norm_num) (by exact_mod_cast hCmp),
    eventually_ge_atTop (12:ℕ)] with N hNum hSmall hN
  intro i hi X h ζ
  obtain ⟨hh,hX,hR,hRX,_,_,_,_⟩ := hNum i hi
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  obtain ⟨_,_,_,hLow,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hζ : 0≤ζ := (one_div_nonneg.mpr (Real.sqrt_nonneg h)).trans hLow
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hB : 12000*(N:ℝ)^(8198*v+canonicalBFLGamma/10)*ζ≤1 := by
    have H := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (one_div_nonneg.mpr (Real.sqrt_nonneg h)) : ζ≤ζ+1/√h)
      (show 0≤12000*((N:ℝ)^v')^8198 by positivity)).trans (hSmall i hi)
    rw [←Real.rpow_mul_natCast hN₀.le] at H
    norm_num only [Nat.cast_ofNat] at H
    rwa [hExp] at H
  have Hx : X^6=(N:ℝ)^(6*v) := by
    unfold X
    rw [←Real.rpow_mul_natCast hN₀.le]
    push_cast
    congr 1
    ring
  calc
    _ ≤ (N:ℝ)^(8192*v)*(12000*X^5*ζ*X) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hRX
        (show 0≤12000*X^5*ζ by positivity)) (Real.rpow_nonneg hN₀.le _)
    _ = (12000*(N:ℝ)^(8198*v+canonicalBFLGamma/10)*ζ)*(N:ℝ)^(-canonicalBFLGamma/10) := by
      have H₁ : (N:ℝ)^(8192*v)*(N:ℝ)^(6*v)=(N:ℝ)^(8198*v) := by
        rw [←Real.rpow_add hN₀]
        congr 1
        ring
      have H₂ : (N:ℝ)^(8198*v+canonicalBFLGamma/10)*(N:ℝ)^(-canonicalBFLGamma/10)=(N:ℝ)^(8198*v) := by
        rw [←Real.rpow_add hN₀]
        congr 1
        ring
      calc
        _ = 12000*ζ*((N:ℝ)^(8192*v)*X^6) := by ring
        _ = 12000*ζ*(N:ℝ)^(8198*v) := by rw [Hx,H₁]
        _ = _ := by rw [←H₂]; ring
    _ ≤ _ := by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hN₀.le (-canonicalBFLGamma/10))

#print axioms effective_signed_native_loss_power
end
end JSP960.TrueFourCycle
