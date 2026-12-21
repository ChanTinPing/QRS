module

public import CriticalQueryTrueResidualSimplePathsNativeFinal
public import TerminalDegreeActualPolynomial
@[expose] public section

namespace JSP960.TerminalDegreeAdaptive.ManySpines
open Filter Finset CriticalQuery CriticalQuery.Predictable CriticalQuery.FixedSample
open RemovalProcess TerminalInvariants RemovalTerminalLaw BookJointSurvival BookJointSurvival.Timeline
open BookPrivateCavity BookPrivateCavity.SameM BookSingleSurvival Catalog Visits IntegerCut
open PrefixMixture HistoryExpectation FirstMoment CodegreeMomentAssembly
open scoped Classical Topology ENNReal
noncomputable section

def nativeP3Nominal (n : ℕ) : ℝ := (nativeDegreeScale n)^3/(n:ℝ)

theorem native_p3_nominal_nonneg (n : ℕ) : 0≤nativeP3Nominal n := by
  unfold nativeP3Nominal nativeDegreeScale
  positivity

theorem native_p3_nominal_calibration {τ : ℝ} (hτ : 0<τ) (hτ1 : τ≤1) :
    ∀ᶠ n : ℕ in atTop, (1-3*τ)*nativeP3Nominal n≤nativeP3Scale n ∧
        nativeP3Scale n≤nativeP3Nominal n := by
  let η := sharedCutEta
  have he : 0<η := sharedCutEta_lower_admissible.1
  have he1 : η≤1/2 := by norm_num [η,sharedCutEta]
  have hdLarge := eventual_const_rpow_absorption (c:=τ⁻¹) (show (0:ℝ)<2*η by positivity)
  filter_upwards [eventually_ge_atTop (12:ℕ),native_degree_actual_cut_base,hdLarge] with n hn hBase hD
  obtain ⟨hD1,hp,_,hDeq,_,_⟩ := hBase
  let D := lowerCommonD n
  let p := t4CutP n
  let q := benchmark D 1
  let s := nativeDegreeScale n
  have hn0 : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hs : 0≤s := Real.sqrt_nonneg _
  have hD0 : 0<D := by change 1≤D at hD1; linarith
  have hq0 : 0<q := benchmark_pos hD0.le (by norm_num)
  obtain ⟨_,_,hDL,_⟩ := integer_cut_polynomial_corridor he.le he1 hn
  change (n:ℝ)^(2*η)≤D at hDL
  rw [Real.rpow_zero,mul_one] at hD
  have hDT : D⁻¹≤τ := by
    have h := (inv_le_inv₀ hD0 (inv_pos.mpr hτ)).mpr (hD.trans hDL)
    rw [inv_inv] at h
    exact h
  have hh := native_degree_square_calibration hn0 hp hDeq hD1
  have hL : (1-τ)*s≤(n:ℝ)*p*q := by
    have ht := mul_le_mul_of_nonneg_right (show 1-τ≤1-D⁻¹ by linarith) hs
    exact ht.trans hh.1
  have hU : (n:ℝ)*p*q≤s := hh.2
  have h₁ := pow_le_pow_left₀ (mul_nonneg (by linarith : 0≤1-τ) hs) hL 3
  have h₂ := pow_le_pow_left₀ (show 0≤(n:ℝ)*p*q by positivity) hU 3
  have h₃ : 1-3*τ≤(1-τ)^3 := by
    have ht := mul_nonneg (sq_nonneg τ) (show 0≤3-τ by linarith)
    nlinarith only [ht]
  have he : nativeP3Scale n=((n:ℝ)*p*q)^3/(n:ℝ) := by
    unfold nativeP3Scale
    change (n:ℝ)^2*p^3*q^3=((n:ℝ)*p*q)^3/(n:ℝ)
    field_simp
    ring
  rw [he]
  refine ⟨?_,div_le_div_of_nonneg_right h₂ hn0.le⟩
  unfold nativeP3Nominal
  change (1-3*τ)*(s^3/(n:ℝ))≤_
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn0.le
  have hm := mul_le_mul_of_nonneg_right h₃ (pow_nonneg hs 3)
  nlinarith only [hm,h₁]

/-- In the original uniform live-triangle deletion process, all ordered distinct
endpoint pairs have $(1+o(1))D_0^3/n$ simple three-edge paths, where
$D_0=sqrt{n/2}$. Neither the starting graph nor its cutoff is conditioned. -/
theorem native_terminal_uniform_simple_three_paths (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>greedyMean (physicalCompleteOffers n)
      (fun G=>bit (nativeTerminalP3Bad n ((1-ε)*nativeP3Nominal n) ((1+ε)*nativeP3Nominal n) G))
      (physicalCompleteGraph n).length (physicalCompleteGraph n)) atTop (𝓝 0) := by
  let τ := min (ε/40) (1/40)
  have hτ : 0<τ := lt_min (by positivity) (by norm_num)
  have hτ0 : τ≤ε/40 := min_le_left _ _
  have hτ1 : τ≤1/40 := min_le_right _ _
  have h := native_terminal_uniform_simple_three_paths_scaled hτ (by linarith)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
  · exact Eventually.of_forall fun n=>by
      apply p3_greedy_mean_nonneg
      intro G
      unfold bit
      split <;> norm_num
  · filter_upwards [native_p3_nominal_calibration hτ (by linarith)] with n hc
    have hn := native_p3_nominal_nonneg n
    have hL : (1-ε)*nativeP3Nominal n≤(1-10*τ)*nativeP3Scale n := by
      have h0 : 0≤1-10*τ := by linarith
      have h := mul_le_mul_of_nonneg_left hc.1 h0
      have h40 : 40*τ≤ε := by linarith [(le_div_iff₀ (by norm_num : (0:ℝ)<40)).mp hτ0]
      have hh : 1-ε≤(1-10*τ)*(1-3*τ) := by nlinarith only [h40,hτ,sq_nonneg τ]
      have hh' := mul_le_mul_of_nonneg_right hh hn
      nlinarith only [h,hh']
    have hU : (1+10*τ)*nativeP3Scale n≤(1+ε)*nativeP3Nominal n := by
      have h := mul_le_mul_of_nonneg_left hc.2 (by linarith : 0≤1+10*τ)
      exact h.trans (mul_le_mul_of_nonneg_right (by linarith) hn)
    apply p3_greedy_mean_mono
    intro G
    by_cases hG : nativeTerminalP3Bad n ((1-ε)*nativeP3Nominal n) ((1+ε)*nativeP3Nominal n) G=true
    · obtain ⟨x,z,hxz,hb⟩ := (t4ClassicalBit_iff _).mp hG
      have hG' : nativeTerminalP3Bad n ((1-10*τ)*nativeP3Scale n) ((1+10*τ)*nativeP3Scale n) G=true :=
        (t4ClassicalBit_iff _).mpr ⟨x,z,hxz,hb.imp (fun h0=>h0.trans hL) (fun h1=>hU.trans h1)⟩
      simp [hG,hG',bit]
    · have hG' : nativeTerminalP3Bad n ((1-ε)*nativeP3Nominal n) ((1+ε)*nativeP3Nominal n) G=false :=
        Bool.not_eq_true _ |>.mp hG
      cases hX : nativeTerminalP3Bad n ((1-10*τ)*nativeP3Scale n) ((1+10*τ)*nativeP3Scale n) G <;>
        norm_num [hG',hX,bit]

#print axioms native_terminal_uniform_simple_three_paths
end
end JSP960.TerminalDegreeAdaptive.ManySpines

