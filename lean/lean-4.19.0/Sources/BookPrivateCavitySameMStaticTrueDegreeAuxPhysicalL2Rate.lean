module

public import BookPrivateCavitySameMStaticTrueDegreeAuxPhysicalL2
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open Filter Real Asymptotics
open scoped BigOperators Classical Topology
noncomputable section

theorem degree_aux_physical_l2_sizes (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, ∀ h≤lowerCommonSteps N,∀ v : ℕ,
      (v+1:ℝ)≤K*(Real.log (N:ℝ))^2 →
      let p := degreeAuxMass N h/degreeAuxMass N 0
      let b := (((v+1:ℕ):ℝ)^2/((N:ℝ)*p^2))
      v≤N ∧ 2*v*v≤N ∧ b≤1/2 ∧ b≤(N:ℝ)^(-sharedCutEta) := by
  have hη : 0<sharedCutEta := by norm_num [sharedCutEta]
  have hη1 : sharedCutEta≤1/2 := by norm_num [sharedCutEta]
  have hCast : Tendsto (fun N : ℕ=>(N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLittle := ((IsLittleO.const_mul_left (isLittleO_log_rpow_rpow_atTop (2:ℝ)
    (show 0<sharedCutEta/2 by positivity)) K).comp_tendsto hCast).bound one_pos
  have hNη := ((tendsto_rpow_atTop hη).comp hCast).eventually_ge_atTop 2
  filter_upwards [hLittle,hNη,eventually_ge_atTop (12:ℕ)] with N hLittle hNη hN
  intro h hh v hv p b
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  change 2≤(N:ℝ)^sharedCutEta at hNη
  have hNK : K*(Real.log (N:ℝ))^2≤(N:ℝ)^(sharedCutEta/2) := by
    change ‖K*(Real.log (N:ℝ))^(2:ℝ)‖≤1*‖(N:ℝ)^(sharedCutEta/2)‖ at hLittle
    rw [Real.rpow_two] at hLittle
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hN0.le _),one_mul] using hLittle)
  have hvsq0 := pow_le_pow_left₀ (show 0≤(v:ℝ)+1 by positivity) (hv.trans hNK) 2
  have hvsq : ((v:ℝ)+1)^2≤(N:ℝ)^sharedCutEta := by
    have he : ((N:ℝ)^(sharedCutEta/2))^2=(N:ℝ)^sharedCutEta := by
      have he : (N:ℝ)^((sharedCutEta/2)*(2:ℝ))=(N:ℝ)^sharedCutEta := by congr 1; ring
      rw [Real.rpow_mul hN0.le,show (2:ℝ)=((2:ℕ):ℝ) by norm_num,Real.rpow_natCast] at he
      exact he
    exact hvsq0.trans_eq he
  have hNpow : (N:ℝ)^(2*sharedCutEta)≤N := by
    exact (Real.rpow_le_rpow_of_exponent_le hN1 (show 2*sharedCutEta≤1 by linarith only [hη1])).trans_eq
      (Real.rpow_one _)
  have hNpow' : (N:ℝ)^sharedCutEta*(N:ℝ)^sharedCutEta≤N := by
    rw [←Real.rpow_add hN0,←two_mul]
    exact hNpow
  have hV : (2:ℝ)*(v:ℝ)*(v:ℝ)≤(N:ℝ) := by
    have hh1 := mul_le_mul_of_nonneg_right hNη (Real.rpow_nonneg hN0.le sharedCutEta)
    have hv0 : 0≤(v:ℝ) := Nat.cast_nonneg _
    nlinarith only [hvsq,hNpow',hh1,hv0]
  have hVi : 2*v*v≤N := by exact_mod_cast hV
  have hVN : v≤N := by
    by_cases h : v=0
    · omega
    · exact ((Nat.le_mul_of_pos_left v (by omega : 0<2*v))).trans hVi
  have hD := (wheel_integerCut_corridor hN hη.le hη1 h hh).2.2.1
  have hDen : (N:ℝ)^(2*sharedCutEta)≤(N:ℝ)*p^2 := by
    simpa only [degreeAuxMass,degreeAuxRatio,wheelCutDensity,wheelCutMass,
      Nat.cast_zero,mul_zero,sub_zero,p] using hD
  have hb : b≤(N:ℝ)^(-sharedCutEta) := by
    unfold b
    push_cast
    calc
      _ ≤ (N:ℝ)^sharedCutEta/((N:ℝ)*p^2) := div_le_div_of_nonneg_right hvsq (by positivity)
      _ ≤ (N:ℝ)^sharedCutEta/(N:ℝ)^(2*sharedCutEta) :=
        div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hN0 _) hDen
      _ = _ := by rw [←Real.rpow_sub hN0]; congr 1; ring
  refine ⟨hVN,hVi,hb.trans ?_,hb⟩
  rw [Real.rpow_neg hN0.le,←one_div]
  exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hNη
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
