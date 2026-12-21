module

public import TrueFourCycleLongInjectiveActualWindowCommonRate
public import TrueFourCycleLongInjectiveActualPhaseDensity
public import TrueFourCycleLongInjectivePhaseBandPrincipal
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Real Asymptotics JSP960.TrueFourCycle JSP960.BookPrivateCavity
open scoped Topology
noncomputable section

/-- The same logarithmic length cutoff pays both the triangular
depth tail and the two rectangular polynomial approximations. -/
theorem longInjective_actual_log_phase_tails (N : ℕ) (hN : 12≤N) (h : ℝ)
    (h₁ : 1≤h) (hU : h≤(N:ℝ)) (K : ℝ) (_hK : 0≤K) :
    let S := degreeGateNormHorizon h
    let J := longInjectiveMiddleLogCut N K
    (1/2:ℝ)^(J+1)*Real.exp (4*S)≤(N:ℝ)^(-K) ∧
    (1/2:ℝ)^(J+1)*Real.exp (2*S)≤(N:ℝ)^(-K) ∧
    (1/2:ℝ)^J*((2*S)*Real.exp (4*S))≤(2*S)*(N:ℝ)^(-K) := by
  intro S J
  have hS := (degree_gate_normal_horizon_pos h (zero_lt_one.trans_le h₁)).le
  have hE : (1:ℝ)≤Real.exp 2 := Real.one_le_exp_iff.mpr (by norm_num)
  have hE4 : 4*S≤36*Real.exp 2*S := by nlinarith only [hS,mul_nonneg (sub_nonneg.mpr hE) hS]
  have hE2 : 2*S≤36*Real.exp 2*S := by linarith only [hS,hE4]
  have H := longInjective_middle_log_tail_numeric N (by omega) h K h₁ hU
  have hT : (1/2:ℝ)^J*Real.exp (4*S)≤(N:ℝ)^(-K) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE4) (by positivity)).trans H
  have hT' : (1/2:ℝ)^J*Real.exp (2*S)≤(N:ℝ)^(-K) :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hE2) (by positivity)).trans H
  refine ⟨?_,?_,?_⟩
  · rw [pow_succ]
    exact (by gcongr; norm_num : ((1/2:ℝ)^J*(1/2))*Real.exp (4*S)≤
      (1/2:ℝ)^J*Real.exp (4*S)).trans hT
  · rw [pow_succ]
    exact (by gcongr; norm_num : ((1/2:ℝ)^J*(1/2))*Real.exp (2*S)≤
      (1/2:ℝ)^J*Real.exp (2*S)).trans hT'
  · have H := mul_le_mul_of_nonneg_left hT (show 0≤2*S by positivity)
    nlinarith only [H]

theorem eventually_longInjective_fixed_main_poly (B L : ℕ) (g : ℝ) (hg : 0<g) :
    ∀ᶠ N : ℕ in atTop, ∀ S ε : ℝ,0≤S→S≤Real.log (N:ℝ)→0≤ε→ε≤1→
      S*(1+ε+(B:ℝ)*(1+2*S)^B)*(longInjectivePhaseBudget L S+6*ε)≤(N:ℝ)^(g/8) := by
  let m := B+2*L+1
  let C := (2+(B:ℝ))*(7+((L+1:ℕ):ℝ)^2)*3^m
  have hC : 0<C := by unfold C; positivity
  have hSmall := (isLittleO_log_rpow_rpow_atTop (m:ℝ) (show 0<g/8 by linarith)).bound
    (show 0<1/C by positivity)
  have hLog : Tendsto (fun n : ℕ=>Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hSmall,hLog.eventually_ge_atTop 1,
    eventually_ge_atTop (12:ℕ)] with N hSmall hL hN
  intro S ε hS hSU hε hεU
  let x := (N:ℝ)
  have hx : 0<x := by unfold x; exact_mod_cast (show 0<N by omega)
  let u := 1+2*S
  have hu : 1≤u := by unfold u; linarith
  have hu0 : 0≤u := zero_le_one.trans hu
  have hUB : S≤u := by unfold u; linarith
  have hUL : 1+S≤u := by unfold u; linarith
  have hUU : u≤3*Real.log x := by unfold u; linarith
  have hB : 1+ε+(B:ℝ)*u^B≤(2+(B:ℝ))*u^B := by
    have H := one_le_pow₀ (n:=B) hu
    linarith only [hεU,H]
  have hL' : longInjectivePhaseBudget L S+6*ε≤(7+((L+1:ℕ):ℝ)^2)*u^(2*L) := by
    have H := one_le_pow₀ (n:=2*L) hu
    have HL := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hUL (2*L))
      (show 0≤((L+1:ℕ):ℝ)^2 by positivity)
    unfold longInjectivePhaseBudget
    nlinarith only [H,HL,hεU]
  rw [Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤Real.log x) _),
    abs_of_nonneg (Real.rpow_nonneg hx.le _),Real.rpow_natCast] at hSmall
  calc
    _ ≤ u*((2+(B:ℝ))*u^B)*((7+((L+1:ℕ):ℝ)^2)*u^(2*L)) := by
      gcongr
      unfold longInjectivePhaseBudget
      positivity
    _ = (2+(B:ℝ))*(7+((L+1:ℕ):ℝ)^2)*u^m := by
      unfold m
      rw [pow_succ, pow_add]
      ring
    _ ≤ (2+(B:ℝ))*(7+((L+1:ℕ):ℝ)^2)*(3*Real.log x)^m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0 hUU m) (by positivity)
    _ = C*Real.log x^m := by unfold C; rw [mul_pow]; ring
    _ ≤ _ := by
      have H := mul_le_mul_of_nonneg_left hSmall hC.le
      have hE : C*(1/C*x^(g/8))=x^(g/8) := by field_simp [hC.ne']
      rwa [hE] at H
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
