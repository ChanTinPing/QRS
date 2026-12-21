module

public import TerminalDegreeNativeNumerics
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive
open Filter Topology
open JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM
open scoped Topology
noncomputable section

theorem native_degree_actual_cut_base :
    ∀ᶠ N : ℕ in atTop,
      let D := lowerCommonD N
      let p := t4CutP N
      1≤D ∧ 0<p ∧ p≤1 ∧ D=(N:ℝ)*p^2 ∧ D^50*p≤1 ∧ D^50≤(N:ℝ)*p := by
  let η := sharedCutEta
  have hη : 0<η := sharedCutEta_lower_admissible.1
  have hthin : 101*η<(1:ℝ)/2 := by norm_num [η,sharedCutEta]
  have hH := eventual_const_rpow_absorption (c:=2*(4:ℝ)^50)
    (show η-1/2+100*η<0 by linarith)
  have hL := eventual_const_rpow_absorption (c:=(4:ℝ)^50)
    (show 100*η<1+(η-1/2) by linarith)
  have hU := eventual_const_rpow_absorption (c:=2) (show η-1/2<0 by linarith)
  filter_upwards [eventually_ge_atTop (12:ℕ),hH,hL,hU] with N hn hH' hL' hU'
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  let D := lowerCommonD N
  let p := t4CutP N
  obtain ⟨hpl,hpu,hDl,hDu⟩ := integer_cut_polynomial_corridor hη.le (by linarith) hn
  have hD : 1≤D := (Real.one_le_rpow hN1 (by positivity)).trans hDl
  have hp0 : 0<p := (Real.rpow_pos_of_pos hN0 _).trans_le hpl
  have hpU : p≤2*(N:ℝ)^(η-1/2) := by
    rw [Real.rpow_sub hN0,←mul_div_assoc]
    exact hpu
  have hb : D≤4*(N:ℝ)^(2*η) := by
    have heq : ((N:ℝ)^η)^2=(N:ℝ)^(2*η) := by
      rw [←Real.rpow_mul_natCast hN0.le]; congr 1; push_cast; ring
    simpa only [heq] using hDu
  have hD50 : D^50 ≤ (4:ℝ)^50*(N:ℝ)^(100*η) := by
    calc
      _ ≤ (4*(N:ℝ)^(2*η))^50 := pow_le_pow_left₀ (by linarith) hb _
      _ = _ := by rw [mul_pow,←Real.rpow_mul_natCast hN0.le]; congr 2; push_cast; ring
  refine ⟨hD,hp0,hpU.trans (by simpa only [Real.rpow_zero] using hU'),rfl,?_,?_⟩
  · calc
      _ ≤ ((4:ℝ)^50*(N:ℝ)^(100*η))*(2*(N:ℝ)^(η-1/2)) := by gcongr
      _ = (2*(4:ℝ)^50)*(N:ℝ)^(η-1/2+100*η) := by rw [Real.rpow_add hN0]; ring
      _ ≤ 1 := by simpa only [Real.rpow_zero] using hH'
  · calc
      D^50 ≤ (4:ℝ)^50*(N:ℝ)^(100*η) := hD50
      _ ≤ (N:ℝ)*polynomialTarget η N := by
        simpa only [Real.rpow_add hN0,Real.rpow_one,polynomialTarget] using hL'
      _ ≤ (N:ℝ)*p := mul_le_mul_of_nonneg_left hpl hN0.le

theorem native_degree_delta_eventually {a : ℝ} (ha : 0<a) :
    ∀ᶠ N : ℕ in atTop, 0<(N:ℝ)^(-a/8) ∧ (N:ℝ)^(-a/8)≤1/3 := by
  have hh := eventual_const_rpow_absorption (c:=3) (show -a/8<0 by linarith)
  filter_upwards [hh,eventually_gt_atTop (0:ℕ)] with N h hN
  rw [Real.rpow_zero] at h
  refine ⟨Real.rpow_pos_of_pos (by exact_mod_cast hN) _,?_⟩
  linarith

theorem native_degree_actual_cut_tail {a : ℝ} (haη : a≤sharedCutEta) (k : ℝ) :
    ∀ᶠ N : ℕ in atTop,
      4*(N:ℝ)*Real.exp (-((nativeDegreeTrials (lowerCommonD N):ℝ)*
        benchmark (lowerCommonD N) 1*((N:ℝ)^(-a/8))^2/16))≤(N:ℝ)^(-k) := by
  let η := sharedCutEta
  let u := 2*η-a/4
  have hη : 0<η := sharedCutEta_lower_admissible.1
  have hu : 0<u := by dsimp [u,η] at *; linarith
  have hc := (tendsto_natCast_atTop_atTop :
    Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop).eventually
      (eventually_two_exp_rpow_le_rpow hu (k+2))
  have ha := eventual_const_rpow_absorption (c:=2)
    (show (1-(k+2):ℝ)< -k by linarith)
  filter_upwards [eventually_ge_atTop (12:ℕ),hc,ha] with N hn hc' ha'
  have hN0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  let D := lowerCommonD N
  let q := benchmark D 1
  have hDl : (N:ℝ)^(2*η)≤D :=
    (integer_cut_polynomial_corridor hη.le (by norm_num [η,sharedCutEta]) hn).2.2.1
  have hD : 1≤D := (Real.one_le_rpow hN1 (by positivity)).trans hDl
  have hD0 : 0<D := by linarith
  have hq := native_degree_benchmark_lower hD
  have hTq : D/2≤(nativeDegreeTrials D:ℝ)*q := by
    calc
      D/2 = D^2*(2*D)⁻¹ := by field_simp; ring
      _ ≤ _ := mul_le_mul (native_degree_plan_counts hD).2.1 hq (by positivity) (by positivity)
  have hrate : (N:ℝ)^u/32≤(nativeDegreeTrials D:ℝ)*q*((N:ℝ)^(-a/8))^2/16 := by
    calc
      _ = (N:ℝ)^(2*η)*((N:ℝ)^(-a/8))^2/32 := by
        unfold u
        rw [←Real.rpow_mul_natCast hN0.le,←Real.rpow_add hN0]
        congr 2; push_cast; ring
      _ ≤ (D/2)*((N:ℝ)^(-a/8))^2/16 := by
        have hh := mul_le_mul_of_nonneg_right hDl (sq_nonneg ((N:ℝ)^(-a/8)))
        linarith only [hh]
      _ ≤ _ := by gcongr
  have hExp : Real.exp (-((nativeDegreeTrials D:ℝ)*q*((N:ℝ)^(-a/8))^2/16))≤
      Real.exp (-((N:ℝ)^u/131072)) := by
    apply Real.exp_le_exp.mpr
    linarith only [hrate,Real.rpow_nonneg hN0.le u]
  calc
    _ ≤ (2*(N:ℝ))*(2*Real.exp (-((N:ℝ)^u/131072))) := by
      calc
        _ ≤ 4*(N:ℝ)*Real.exp (-((N:ℝ)^u/131072)) := by gcongr
        _ = _ := by ring
    _ ≤ (2*(N:ℝ))*(N:ℝ)^(-(k+2)) := by gcongr
    _ = 2*(N:ℝ)^(1-(k+2)) := by
      rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]
      ring
    _ ≤ _ := ha'

end
end JSP960.TerminalDegreeAdaptive
