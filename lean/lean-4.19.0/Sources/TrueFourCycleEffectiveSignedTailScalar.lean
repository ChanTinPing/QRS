module

public import TrueFourCycleEffectiveSignedNativeLossPower
public import TrueFourCycleEffectiveRelativePortProductCentre
public import Mathlib.Analysis.Complex.ExponentialBounds
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Filter JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.RemovalTerminalLaw
open scoped Topology
noncomputable section
set_option maxHeartbeats 4300000 in
theorem effective_signed_tail_margin_power (K : ℕ) {v : ℝ} (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ i≤lowerCommonSteps N,
      let X := (N:ℝ)^v
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let ρ := 3000*X^3*ζ
      (1+2*ρ)^(K+1)≤2 ∧
      ∀ α β,0≤α→α≤β→β≤degreeGateNormHorizon h→
        (N:ℝ)^(8192*v)*(((1+2*ρ)^(K+1)-1)*(2*X)+12000*X^5*ζ*(β-α))≤
          (N:ℝ)^(-canonicalBFLGamma/10) := by
  let v' := v+canonicalBFLGamma/(10*8198)
  let C := 24000*(K+1:ℕ)+12000
  have hΓ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hExp : v'*(8198:ℝ)=8198*v+canonicalBFLGamma/10 := by unfold v'; ring
  have hCmp : v'*(8198:ℝ)<canonicalBFLGamma := by rw [hExp]; linarith only [hΓ,hvε]
  have h3 : v*(3:ℝ)<canonicalBFLGamma := by linarith only [hΓ,hvε]
  filter_upwards [effective_core_physical_numbers hv hvε,
    native_moving_stripe_uniform_small v' (C:ℝ) 1 8198 (by positivity)
      (by norm_num) (by exact_mod_cast hCmp),
    native_moving_stripe_uniform_small v (6000*(K+1:ℕ)) (1/4) 3 (by positivity)
      (by norm_num) (by exact_mod_cast h3),eventually_ge_atTop (12:ℕ)] with N hNum hSmall hSmallK hN
  intro i hi X h ζ ρ
  obtain ⟨hh,hX,hR,hRX,_,_,_,_⟩ := hNum i hi
  have hN₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  obtain ⟨_,_,_,hLow,_⟩ := native_moving_stripe_pointwise N hN i hi
  have hζ : 0≤ζ := (one_div_nonneg.mpr (Real.sqrt_nonneg h)).trans hLow
  have hX₀ : 0≤X := zero_le_one.trans hX
  have hρ : 0≤ρ := by unfold ρ; positivity
  have hprod : ((K+1:ℕ):ℝ)*(2*ρ)≤Real.log 2 := by
    refine le_trans ?_ ((show (1/4:ℝ)≤0.6931471803 by norm_num).trans Real.log_two_gt_d9.le)
    calc
      _ = 6000*(K+1:ℕ)*X^3*ζ := by unfold ρ; ring
      _ ≤ 6000*(K+1:ℕ)*X^3*(ζ+1/√h) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ ≤ _ := hSmallK i hi
  have h2 : (1+2*ρ)^(K+1)≤2 := by
    calc
      _ ≤ (Real.exp (2*ρ))^(K+1) :=
        pow_le_pow_left₀ (by positivity) (by
          linarith only [Real.add_one_le_exp (2*ρ)]) _
      _ = Real.exp (((K+1:ℕ):ℝ)*(2*ρ)) := (Real.exp_natCast_mul _ _).symm
      _ ≤ 2 := (Real.exp_le_exp.mpr hprod).trans_eq (Real.exp_log (by norm_num))
  refine ⟨h2,?_⟩
  intro α β hα hab hβ
  have hΔ : β-α≤X := (sub_le_self _ hα).trans (hβ.trans hRX)
  have hκ := effective_port_factor_bernstein_linear (by positivity : 0≤2*ρ) (K+1) h2
  have hXpow : X^4≤X^6 := pow_le_pow_right₀ hX (by norm_num)
  have hM : ((1+2*ρ)^(K+1)-1)*(2*X)+12000*X^5*ζ*(β-α)≤(C:ℝ)*X^6*ζ := by
    calc
      _ ≤ (2*((K+1:ℕ):ℝ)*(2*ρ))*(2*X)+12000*X^5*ζ*X :=
        add_le_add (mul_le_mul_of_nonneg_right hκ (by positivity))
          (mul_le_mul_of_nonneg_left hΔ (by positivity))
      _ = (24000*(K+1:ℕ)*ζ)*X^4 + 12000*ζ*X^6 := by unfold ρ; ring
      _ ≤ (24000*(K+1:ℕ)*ζ)*X^6+12000*ζ*X^6 :=
        add_le_add_left (mul_le_mul_of_nonneg_left hXpow (by positivity)) _
      _ = _ := by unfold C; push_cast; ring
  have hB : (C:ℝ)*(N:ℝ)^(8198*v+canonicalBFLGamma/10)*ζ≤1 := by
    have H := (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (one_div_nonneg.mpr (Real.sqrt_nonneg h)) : ζ≤ζ+1/√h)
      (show 0≤(C:ℝ)*((N:ℝ)^v')^8198 by positivity)).trans (hSmall i hi)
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
    _ ≤ (N:ℝ)^(8192*v)*((C:ℝ)*X^6*ζ) := mul_le_mul_of_nonneg_left hM (by positivity)
    _ = ((C:ℝ)*(N:ℝ)^(8198*v+canonicalBFLGamma/10)*ζ)*(N:ℝ)^(-canonicalBFLGamma/10) := by
      have H₁ : (N:ℝ)^(8192*v)*(N:ℝ)^(6*v)=(N:ℝ)^(8198*v) := by
        rw [←Real.rpow_add hN₀]; congr 1; ring
      have H₂ : (N:ℝ)^(8198*v+canonicalBFLGamma/10)*(N:ℝ)^(-canonicalBFLGamma/10)=(N:ℝ)^(8198*v) := by
        rw [←Real.rpow_add hN₀]; congr 1; ring
      calc
        _ = (C:ℝ)*ζ*((N:ℝ)^(8192*v)*X^6) := by ring
        _ = (C:ℝ)*ζ*(N:ℝ)^(8198*v) := by rw [Hx,H₁]
        _ = _ := by rw [←H₂]; ring
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg hN₀.le _)
#print axioms effective_signed_tail_margin_power
end
end JSP960.TrueFourCycle
