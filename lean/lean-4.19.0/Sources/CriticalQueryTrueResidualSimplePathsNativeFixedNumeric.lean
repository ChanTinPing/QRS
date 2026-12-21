module

public import CriticalQueryTrueResidualSimplePathsNativeNumeric
public import CriticalQueryTrueResidualSimplePathsNativeCount
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Filter Finset CriticalQuery CriticalQuery.FixedSample
open BookSingleSurvival.IntegerCut BookJointSurvival.Timeline
open BookPrivateCavity BookPrivateCavity.SameM
open scoped Topology
noncomputable section

def nativeP3Scale (N : ℕ) : ℝ :=
  (N:ℝ)^2*(t4CutP N)^3*(benchmark (lowerCommonD N) 1)^3

set_option maxHeartbeats 1000000 in
theorem native_p3_fixed_window_numeric {τ : ℝ} (hτ : 0<τ) :
    ∀ᶠ N : ℕ in atTop,
      1≤τ*((N:ℝ)*t4CutP N) ∧ 1≤τ*lowerCommonD N ∧
      (nativeDegreeMenu (lowerCommonD N):ℝ)^2≤τ*(((N:ℝ)*t4CutP N)*lowerCommonD N) ∧
      2*(nativeDegreeMenu (lowerCommonD N):ℝ)^2≤τ*nativeP3Scale N := by
  let η := sharedCutEta
  have he : 0<η := sharedCutEta_lower_admissible.1
  have he1 : η≤1/2 := by norm_num [η, sharedCutEta]
  have ha : 7*η-1/2<0 := by norm_num [η,sharedCutEta]
  have hpSmall := eventual_const_rpow_absorption (c:=8/τ) (show η-1/2<0 by linarith)
  have hdLarge := eventual_const_rpow_absorption (c:=τ⁻¹) (show (0:ℝ)<2*η by positivity)
  have hMiss := eventual_const_rpow_absorption (c:=8192/τ) ha
  filter_upwards [eventually_ge_atTop (12:ℕ),native_degree_actual_cut_base,hpSmall,hdLarge,hMiss]
    with N hN hBase hP hD hMiss
  obtain ⟨hD1,hp,hp1,hDeq,_,_⟩ := hBase
  let p := t4CutP N
  let D := lowerCommonD N
  let B := nativeDegreeMenu D
  let q := benchmark D 1
  change D=(N:ℝ)*p^2 at hDeq
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hD0 : 0<D := by linarith
  have hBM : (B:ℝ)≤2*D := Nat.floor_le (by positivity)
  obtain ⟨_,hpU,hDL,_⟩ := integer_cut_polynomial_corridor he.le he1 hN
  change (N:ℝ)^(2*η)≤D at hDL
  have hpU' : p≤2*(N:ℝ)^(η-1/2) := by
    dsimp only [p,t4CutP]
    rw [Real.rpow_sub hn,←mul_div_assoc]
    exact hpU
  have hD' : 1≤τ*D := by
    have hdn : (N:ℝ)^(0:ℝ)=1 := Real.rpow_zero _
    rw [show τ⁻¹=(1:ℝ)/τ from (one_div τ).symm,div_mul_eq_mul_div,hdn] at hD
    have hh := (div_le_iff₀ hτ).mp hD
    nlinarith only [hh,mul_le_mul_of_nonneg_right hDL hτ.le]
  have hd : D≤(N:ℝ)*p := by
    rw [hDeq]
    exact mul_le_mul_of_nonneg_left (by nlinarith only [mul_le_mul_of_nonneg_left hp1 hp.le]) hn.le
  have hP' : 4*p≤τ := by
    rw [div_mul_eq_mul_div,Real.rpow_zero] at hP
    have hh := (div_le_iff₀ hτ).mp hP
    linarith
  have hBB : (B:ℝ)^2≤4*D^2 := by nlinarith only [pow_le_pow_left₀ (Nat.cast_nonneg _) hBM 2]
  refine ⟨hD'.trans (mul_le_mul_of_nonneg_left hd hτ.le),hD',?_,?_⟩
  · change (B:ℝ)^2≤τ*((N:ℝ)*p*D)
    refine hBB.trans ?_
    calc
      _ = (4*p)*((N:ℝ)*p*D) := by rw [hDeq]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hP' (by positivity)
  · have hSmall : 64*D^5≤τ*((N:ℝ)^2*p^3) := by
      have hnp : 0≤(N:ℝ)^3*p^7 := by positivity
      have hh : (N:ℝ)^3*(2*(N:ℝ)^(η-1/2))^7=128*(N:ℝ)^(7*η-1/2) := by
        rw [mul_pow,←Real.rpow_mul_natCast hn.le,show (N:ℝ)^3=(N:ℝ)^(3:ℝ) by norm_cast]
        rw [show (2:ℝ)^7=128 by norm_num]
        rw [mul_left_comm,←Real.rpow_add hn]
        congr 2
        push_cast
        ring
      have h' := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hpU' 7) (pow_nonneg hn.le 3)
      rw [hh] at h'
      rw [div_mul_eq_mul_div,Real.rpow_zero] at hMiss
      have hMiss' := (div_le_iff₀ hτ).mp hMiss
      have h'' : 64*((N:ℝ)^3*p^7)≤τ := by linarith only [h',hMiss']
      have h''' := mul_le_mul_of_nonneg_right h'' (show 0≤(N:ℝ)^2*p^3 by positivity)
      rw [hDeq]
      change 64*((N:ℝ)*p^2)^5≤τ*((N:ℝ)^2*p^3)
      nlinarith only [h''']
    have hq : (2*D)⁻¹≤q := native_degree_benchmark_lower hD1
    have hq0 : 0<q := benchmark_pos hD0.le (by norm_num)
    have h1 : 1≤(2*D)*q := by
      have h := mul_le_mul_of_nonneg_left hq (show 0≤2*D by positivity)
      simpa only [mul_inv_cancel₀ (by positivity : (2*D)≠0)] using h
    have hq3 : 1≤8*D^3*q^3 := by
      nlinarith only [pow_le_pow_left₀ (show (0:ℝ)≤1 by norm_num) h1 3]
    have h := mul_le_mul_of_nonneg_right hq3 (show 0≤8*D^2 by positivity)
    have hh := mul_le_mul_of_nonneg_right hSmall (pow_nonneg hq0.le 3)
    unfold nativeP3Scale
    change 2*(B:ℝ)^2≤τ*((N:ℝ)^2*p^3*q^3)
    nlinarith only [h,hh,hBB]

end
end JSP960.TerminalDegreeAdaptive.ManySpines

