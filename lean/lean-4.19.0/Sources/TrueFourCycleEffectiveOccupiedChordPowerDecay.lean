module

public import TrueFourCycleEffectiveOccupiedChordWeighted
public import TrueFourCycleEffectiveMixedNeutralScalarCharges
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Set Asymptotics
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookSingleSurvival.IntegerCut
open scoped Topology
noncomputable section

theorem effective_native_cut_chord_polypower (B : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (lowerCommonD N)^B*lowerCommonP N≤
        (2*4^B)*(N:ℝ)^((2*(B:ℝ)+1)*sharedCutEta-1/2) := by
  filter_upwards [eventually_ge_atTop (12:ℕ)] with N hN
  have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hn : (0:ℝ)<N := zero_lt_one.trans_le hN1
  obtain ⟨hpL,hpU,hD₀,hDU⟩ := integer_cut_polynomial_corridor
    (show 0≤sharedCutEta by norm_num [sharedCutEta]) (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN
  have hP : lowerCommonP N≤2*(N:ℝ)^(sharedCutEta-1/2) := by
    rw [Real.rpow_sub hn,←mul_div_assoc]
    exact hpU
  have hP0 : 0≤lowerCommonP N := (Real.rpow_nonneg hn.le _).trans hpL
  have hD : 0≤lowerCommonD N := (Real.rpow_nonneg hn.le _).trans hD₀
  have hDU' : lowerCommonD N≤4*(N:ℝ)^(2*sharedCutEta) := by
    have he : ((N:ℝ)^sharedCutEta)^2 = (N:ℝ)^(2*sharedCutEta) := by
      rw [←Real.rpow_mul_natCast hn.le]
      congr 1
      push_cast
      ring
    change actualCodegreeTarget sharedCutEta N ≤ _
    simpa only [he] using hDU
  calc
    _ ≤ (4*(N:ℝ)^(2*sharedCutEta))^B*(2*(N:ℝ)^(sharedCutEta-1/2)) :=
      mul_le_mul (pow_le_pow_left₀ hD hDU' _) hP hP0 (by positivity)
    _ = _ := by
      rw [mul_pow,←Real.rpow_mul_natCast hn.le]
      calc
        _ = (2*4^B)*((N:ℝ)^((2*sharedCutEta)*(B:ℝ))*(N:ℝ)^(sharedCutEta-1/2)) := by ring
        _ = _ := by rw [←Real.rpow_add hn]; congr 2; ring

theorem effective_native_cut_chord_log_power_vanishes (B L : ℕ)
    (hB : (2*(B:ℝ)+1)*sharedCutEta<1/2) :
    Tendsto (fun N : ℕ=> (Real.log (N:ℝ))^L*(lowerCommonD N)^B*lowerCommonP N) atTop (𝓝 0) := by
  let γ := 1/2-(2*(B:ℝ)+1)*sharedCutEta
  have hγ : 0<γ := sub_pos.mpr hB
  have h := (isLittleO_log_rpow_rpow_atTop (L:ℝ) hγ).tendsto_div_nhds_zero
  have h' : Tendsto (fun x : ℝ=>(Real.log x)^L*x^(-γ)) atTop (𝓝 0) := by
    refine h.congr' ((eventually_ge_atTop (0:ℝ)).mono (fun x hx=>?_))
    dsimp only
    rw [Real.rpow_natCast,Real.rpow_neg hx,div_eq_mul_inv]
  have hC := (tendsto_const_nhds.mul (h'.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) :
    Tendsto (fun N : ℕ=>(2*4^B)*((Real.log (N:ℝ))^L*(N:ℝ)^(-γ))) atTop (𝓝 ((2*4^B)*0)))
  rw [mul_zero] at hC
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC ?_ ?_
  · filter_upwards [eventually_ge_atTop (12:ℕ)] with N hN
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hn : (0:ℝ)<N := zero_lt_one.trans_le hN1
    obtain ⟨hP,_,hD,_⟩ := integer_cut_polynomial_corridor
      (show 0≤sharedCutEta by norm_num [sharedCutEta]) (show sharedCutEta≤1/2 by norm_num [sharedCutEta]) hN
    have hP0 : 0≤lowerCommonP N := (Real.rpow_nonneg hn.le _).trans hP
    have hD0 : 0≤lowerCommonD N := (Real.rpow_nonneg hn.le _).trans hD
    have hL := Real.log_nonneg hN1
    positivity
  · filter_upwards [effective_native_cut_chord_polypower B,eventually_ge_atTop (12:ℕ)] with N hX hN
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hL := Real.log_nonneg hN1
    have hE : (2*(B:ℝ)+1)*sharedCutEta-1/2= -γ := by unfold γ; ring
    rw [hE] at hX
    calc
      _ = (Real.log (N:ℝ))^L*((lowerCommonD N)^B*lowerCommonP N) := by ring
      _ ≤ (Real.log (N:ℝ))^L*((2*4^B)*(N:ℝ)^(-γ)) :=
        mul_le_mul_of_nonneg_left hX (by positivity)
      _ = _ := by ring

#print axioms effective_native_cut_chord_log_power_vanishes
end
end JSP960.TrueFourCycle

