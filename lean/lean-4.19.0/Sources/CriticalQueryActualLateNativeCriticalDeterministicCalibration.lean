module

public import CriticalQueryActualLateNativeCriticalAdaptiveWindow
public import CriticalQueryActualLateNativeNominalAdjacency
@[expose] public section

/-! Conditional calibration only: tight degree-mean errors at the
n^(1/3) scale suffice to place a deterministic nominal sample in one
of the proved compact tuned windows. The independent reference still
uses the actual host density. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset Predictable Poissonization Reference
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive JSP960.CodegreeMomentAssembly
open scoped Classical Topology
noncomputable section

theorem native_nominal_centre_inside_shifted_window (n : ℕ) (hn : 4≤n)
    (z : OriginalRank n) (t C : ℝ)
    (hD : √(n:ℝ)/2≤FixedRawHostWindow.mean (terminalSampleHost n z))
    (hBias : |FixedRawHostWindow.mean (terminalSampleHost n z)-nativeDegreeScale n|≤C*(√(n:ℝ))^(2/3:ℝ)) :
    nativeDensityTunedSize n z (t-(4*C+1))≤nativeNominalCriticalSize n t ∧
      nativeNominalCriticalSize n t≤nativeDensityTunedSize n z (t+(4*C+1)) := by
  let x := (n:ℝ)
  let R := √x
  let S := nativeDegreeScale n
  let D := FixedRawHostWindow.mean (terminalSampleHost n z)
  let y := R^(2/3:ℝ)
  have hx : 4≤x := by unfold x; exact_mod_cast hn
  have hx0 : 0<x := by linarith only [hx]
  have hR0 : 0<R := Real.sqrt_pos.mpr hx0
  have hR2 : R^2=x := Real.sq_sqrt hx0.le
  have hRL : 2≤R := (Real.le_sqrt (by norm_num) hx0.le).mpr (by norm_num; exact hx)
  have hS0 : 0≤S := Real.sqrt_nonneg _
  have hS2 : S^2=x/2 := Real.sq_sqrt (by positivity)
  have hS : R/2≤S := by
    apply (sq_le_sq₀ (by positivity) hS0).mp
    rw [div_pow,hR2,hS2]
    linarith only [hx]
  have hD' : R/2≤D := hD
  have hD0 : 0<D := (by positivity : 0<R/2).trans_le hD'
  have hS' : 0<S := (by positivity : 0<R/2).trans_le hS
  have hy : 1≤y := Real.one_le_rpow (by linarith only [hRL]) (by norm_num)
  have hDS : x/4≤D*S := by
    have h := mul_le_mul hD' hS (show 0≤R/2 by positivity) hD0.le
    rw [←hR2]
    nlinarith only [h]
  have hFac : (x-1)/(D*S)≤4 := by
    apply (div_le_iff₀ (mul_pos hD0 hS')).mpr
    linarith only [hDS]
  have hI : 1/S≤1 := (div_le_iff₀ hS').mpr (by linarith only [hRL,hS])
  have hE : (x-1)/D-2*S=(x-1)/(D*S)*(S-D)-1/S := by
    have h0 : (x-1)/D=(x-1)/S+(x-1)/(D*S)*(S-D) := by
      field_simp [hD0.ne',hS'.ne']; ring
    have h1 : (x-1)/S-2*S= -1/S := by
      calc
        _ = (x-1-2*S^2)/S := by field_simp [hS'.ne']; ring
        _ = _ := by rw [hS2]; ring
    rw [h0]
    calc
      _ = ((x-1)/S-2*S)+(x-1)/(D*S)*(S-D) := by ring
      _ = _ := by rw [h1]; ring
  have hE' : |(x-1)/D-2*S|≤(4*C+1)*y := by
    rw [hE]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_sub_comm S,abs_of_nonneg (div_nonneg (by linarith only [hx] : 0≤x-1) (mul_pos hD0 hS').le),
      abs_of_nonneg (show 0≤1/S by positivity)]
    have hB : |D-S|≤C*y := hBias
    have hT := mul_le_mul hFac hB (abs_nonneg _) (show (0:ℝ)≤4 by norm_num)
    linarith only [hT,hI,hy]
  obtain ⟨hL,hU⟩ := abs_le.mp hE'
  unfold nativeDensityTunedSize nativeNominalCriticalSize
  change ⌊(x-1)/D+(t-(4*C+1))*y⌋₊≤⌊2*S+t*y⌋₊ ∧
    ⌊2*S+t*y⌋₊≤⌊(x-1)/D+(t+(4*C+1))*y⌋₊
  exact ⟨Nat.floor_le_floor (by linarith only [hU]),Nat.floor_le_floor (by linarith only [hL])⟩

def nativeNominalBiasBad (C : ℝ) (n : ℕ) (z : OriginalRank n) : Bool :=
  decide (C*(√(n:ℝ))^(2/3:ℝ)<
    |FixedRawHostWindow.mean (terminalSampleHost n z)-nativeDegreeScale n|)

set_option maxHeartbeats 5100000 in
theorem native_0795_deterministic_nominal_size_actual_density_tv (t : ℝ)
    (hU : Tendsto (fun n=>prob (nativeRankSampleLaw n) (nativeTunedEnergyBad (159/200) n)) atTop (𝓝 0))
    (hT : ∀ ε>0,∃ C : ℝ,∀ᶠ n : ℕ in atTop,
      prob (nativeRankSampleLaw n) (nativeNominalBiasBad C n)≤ε) :
    let k := fun (n : ℕ) (_ : OriginalRank n)=>nativeNominalCriticalSize n t
    Tendsto (fun n=>halfMassL1 (nativeAdaptiveActualMixture k n) (nativeAdaptiveReferenceMixture k n))
      atTop (𝓝 0) := by
  intro k
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨C,hC⟩ := hT (ε/8) (by positivity)
  let u := t-(4*C+1)
  let v := t+(4*C+1)
  have hD : Tendsto (fun n=>prob (nativeRankSampleLaw n) (terminalHostDegreeBad n)) atTop (𝓝 0) :=
    terminal_host_degree_bad_tendsto
  filter_upwards [native_0795_annealed_adaptive_window_tv_bound u v (ε/4) (by positivity) k,
    hU.eventually (eventually_le_nhds (show (0:ℝ)<ε/4 by positivity)),
    hD.eventually (eventually_le_nhds (show (0:ℝ)<ε/8 by positivity)),hC,
    eventually_ge_atTop (4:ℕ),terminal_host_degree_radius_small (1/32) (by norm_num)] with n hL hU hD hC hn hRad
  let Q := nativeRankSampleLaw n
  have hSub (z : OriginalRank n) (hz : nativeAdaptiveWindowBad u v n z (k n z)=true) :
      (terminalHostDegreeBad n z || nativeNominalBiasBad C n z)=true := by
    by_contra H
    obtain ⟨h1,h2⟩ := Bool.or_eq_false_iff.mp (Bool.eq_false_of_not_eq_true H)
    have hDmin := (native_tuned_mean_slack n z (by omega) h1 hRad).1
    have hp : √(n:ℝ)/2≤FixedRawHostWindow.mean (terminalSampleHost n z) := by
      linarith only [hDmin,Real.sqrt_nonneg (n:ℝ)]
    have hBias : |FixedRawHostWindow.mean (terminalSampleHost n z)-nativeDegreeScale n|≤C*(√(n:ℝ))^(2/3:ℝ) := by
      unfold nativeNominalBiasBad at h2
      simpa only [decide_eq_false_iff_not,not_lt] using h2
    obtain ⟨hL,hU⟩ := native_nominal_centre_inside_shifted_window n hn z t C hp hBias
    have hW : k n z<nativeDensityTunedSize n z u ∨ nativeDensityTunedSize n z v<k n z := of_decide_eq_true hz
    exact hW.elim ((not_lt_of_ge hL) ·) ((not_lt_of_ge hU) ·)
  have hJ := prob_mono_on Q (fun z=>nativeAdaptiveWindowBad u v n z (k n z))
    (fun z=>terminalHostDegreeBad n z || nativeNominalBiasBad C n z) (fun z _ hz=>hSub z hz)
  have hO := finite_prob_or_bound Q (terminalHostDegreeBad n) (nativeNominalBiasBad C n)
  have hW : prob Q (fun z=>nativeAdaptiveWindowBad u v n z (k n z))≤ε/4 :=
    hJ.trans (hO.trans (by change prob Q (terminalHostDegreeBad n)+prob Q (nativeNominalBiasBad C n)≤_; linarith only [hD,hC]))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (halfMassL1_nonneg _ _)]
  linarith only [hL,hU,hW,hε]

#print axioms native_0795_deterministic_nominal_size_actual_density_tv
end
end JSP960.CriticalQuery.FixedSample

