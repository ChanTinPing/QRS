module

public import CriticalQueryTrueResidualForestActualOriginalRowPhysical
public import CriticalQueryActualLateNativeStoppedHoleVarianceGate
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter Predictable Poissonization FIFO JSP960.BookJointSurvival.Timeline
open JSP960.TerminalDegreeAdaptive
open scoped Topology Classical
noncomputable section

theorem native_original_forest_host_caps (a : ℝ) (ha : 0<a) :
    ∀ᶠ n : ℕ in atTop, ∀ z : OriginalRank n,
      let G := terminalSampleHost n z
      let R := √(n:ℝ)
      let D := FixedRawHostWindow.mean G
      nativeFIFOHostBad n (nativeFIFOCap n (1/4000)) z=false →
      R/2≤D ∧ D≤3*R/4 ∧ ∃ Δ B : ℕ, (Δ:ℝ)≤2*R ∧ (B:ℝ)≤R^(1/200:ℝ) ∧
        (∀ x,(neighbors G x).card≤Δ) ∧
        (∀ x y,x≠y→(hostHits G x (neighbors G y)).card≤B) ∧
        (∀ x, |degreeReal G x-D|≤a*R) := by
  have hPow := eventual_const_rpow_absorption (c:=2) (show (1/4000:ℝ)<1/400 by norm_num)
  filter_upwards [terminal_host_degree_radius_small (1/32) (by norm_num),
    terminal_host_degree_radius_small (a/2) (by positivity), hPow,eventually_ge_atTop (16:ℕ)]
    with n hκ hκ' hPow hn
  intro z
  dsimp only
  intro hG
  let G := terminalSampleHost n z
  let R := √(n:ℝ)
  let D := FixedRawHostWindow.mean G
  let B := nativeFIFOCap n (1/4000)
  let Δ := ⌈3*R/2⌉₊
  obtain ⟨hG',_,hB⟩ := native_fifo_host_gate_extract z hG
  have hn0 : 0<n := by omega
  have hR0 : 0<R := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn0)
  have hR : 4≤R := by
    have HH := Real.sqrt_le_sqrt (show (16:ℝ)≤n by exact_mod_cast hn)
    simpa [R,show √(16:ℝ)=4 by
      rw [show (16:ℝ)=4^2 by norm_num,Real.sqrt_sq (by norm_num : (0:ℝ)≤4)]] using HH
  have hN : 1≤(n:ℝ) := by exact_mod_cast (show 1≤n by omega)
  have hR1 : 1≤R := by linarith only [hR]
  have hD := native_tuned_mean_slack n z hn0 hG' hκ
  change (2/3:ℝ)*R≤D ∧ D≤(3/4:ℝ)*R at hD
  have hMain := terminal_host_degree_gate_extract hn0 z hG' (hκ.trans (by norm_num))
  have hΔ (x : Fin n) : degreeReal G x≤(Δ:ℝ) := by
    have hg : degreeReal G x≤2*D := (hMain.2.2.2.1 x).2
    exact hg.trans ((by linarith only [hD.2] : 2*D≤3*R/2).trans (Nat.le_ceil _))
  have hB₀ : 1≤(n:ℝ)^(1/4000:ℝ) := Real.one_le_rpow hN (by norm_num)
  have hB₁ : (B:ℝ)<(n:ℝ)^(1/4000:ℝ)+1 := by
    unfold B nativeFIFOCap
    exact Nat.ceil_lt_add_one (by positivity)
  refine ⟨by linarith only [hD.1,hR0],by linarith only [hD.2],Δ,B,?_,?_,?_,?_,?_⟩
  · have hh : (Δ:ℝ)<3*R/2+1 := by unfold Δ; exact Nat.ceil_lt_add_one (by positivity)
    linarith only [hh,hR]
  · rw [native_sqrt_power_to_population]
    rw [show (1/200:ℝ)/2=1/400 by norm_num]
    linarith only [hPow,hB₀,hB₁]
  · intro x
    have hh := hΔ x
    change ((neighbors G x).card:ℝ)≤(Δ:ℝ) at hh
    exact_mod_cast hh
  · intro x y hxy
    have hh := hB x y
    rw [codegreeOff,ite_eq_right hxy] at hh
    exact_mod_cast hh
  · intro x
    let S := nativeDegreeScale n
    let κ := terminalHostDegreeRadius n
    have hs : 0≤S := by unfold S nativeDegreeScale; positivity
    have hSR : S≤R := by
      unfold S nativeDegreeScale R
      apply Real.sqrt_le_sqrt
      linarith only [hN]
    have hh := terminal_host_degree_relative_extract n z hG' (a/2) hκ' x
    change (1-a/2)*S≤degreeReal G x ∧ degreeReal G x≤(1+a/2)*S at hh
    have hh₁ := mul_le_mul_of_nonneg_right hκ' hs
    have hDLower : (1-κ)*S≤D := hMain.1
    have hDUpper : D≤(1+κ)*S := hMain.2.1
    have hAux := mul_le_mul_of_nonneg_left hSR (show 0≤a/2 by positivity)
    apply abs_le.mpr
    constructor <;> nlinarith only [hh.1,hh.2,hh₁,hDLower,hDUpper,hAux]

#print axioms native_original_forest_host_caps
end
end JSP960.CriticalQuery.FixedSample
