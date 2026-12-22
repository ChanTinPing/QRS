module

public import CriticalQueryTrueResidualForestTraceControl
public import CriticalQueryTrueResidualForestNativeSixPowerTrace
public import CriticalQueryTrueResidualForestTerminalSpectralTransfer
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Finset Filter JSP960.CriticalQuery.FixedSample JSP960.CodegreeMomentAssembly
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open scoped Topology
noncomputable section

theorem t4_sixth_cap_of_trace_control {V : Type*} (H : Finset V) (G : SimpleGraph V)
    (d : ℝ) (hd : 0<d) (h : forestTraceControl H G d (1/256)) :
    forestClosedSixMass H (forestAdjMatrix G)≤(7/5:ℝ)*d^6 := by
  let m := forestActualMeanDegree H G
  have hM : m≤(33/32:ℝ)*d := by
    have hs : |m-d|≤d/32 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
      rw [sq_abs]
      nlinarith only [h.2.1,sq_nonneg d]
    have := (abs_le.mp hs).2
    linarith
  have hM0 : 0≤m := le_trans (by positivity : 0≤d/2) h.1
  have hPow := pow_le_pow_left₀ hM0 hM (6:ℕ)
  rw [mul_pow] at hPow
  have hEx := h.2.2
  change forestClosedSixMass H (forestAdjMatrix G)-m^6≤(1/256:ℝ)*d^6 at hEx
  nlinarith only [hPow,hEx,pow_nonneg hd.le 6]

theorem t4_true_sixth_high_probability (ε : ℝ) (hε : 0<ε) :
    ∀ᶠ n : ℕ in atTop, let D := actualRankLaw (physicalCompleteOffers n); let d := (n:ℝ)*t4Nominal n
      (∑ r∈D.outcomes,if (7/5:ℝ)*d^6<
        forestClosedSixMass univ (forestAdjMatrix (terminalSampleHost n r)) then D.weight r else 0) ≤ ε := by
  classical
  let u := ε/1792
  have hu : 0<u := by unfold u; positivity
  have hu' : Tendsto (fun n : ℕ=>forestSixTraceRateConstant*(n:ℝ)^(-forestT4RateExponent)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,mul_zero] using
      (((tendsto_rpow_neg_atTop forestT4RateExponent_pos).comp
        (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul forestSixTraceRateConstant)
  filter_upwards [forest_terminal_mean_degree_lower_relative u hu,forest_terminal_sample_host_six_power_mean,
    hu'.eventually (Iio_mem_nhds hu),eventually_ge_atTop (1:ℕ)] with n hMean hTr hRate hn
  let D := actualRankLaw (physicalCompleteOffers n)
  let d := (n:ℝ)*t4Nominal n
  have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hd : 0<d := mul_pos hN (forest_t4_nominal_pos n (by omega))
  have hH : 0<((univ : Finset (Fin n)).card:ℝ) := by rwa [card_univ,Fintype.card_fin]
  have hTr' := hTr.trans (mul_le_mul_of_nonneg_left
    (add_le_add_right hRate.le 1) (pow_nonneg hd.le 6))
  have hh := forest_trace_control_fail_mass (X:=Fin n) D.outcomes D.weight (terminalSampleHost n)
    univ d u (1/256) hd (by norm_num) (by norm_num) hH D.weight_nonneg D.total hMean hTr'
  dsimp only
  refine (sum_le_sum (s:=D.outcomes) (fun r hr=>?_)).trans (hh.trans_eq (by unfold u; ring))
  change (if (7/5:ℝ)*d^6<forestClosedSixMass univ (forestAdjMatrix (terminalSampleHost n r)) then D.weight r else 0) ≤
    (if ¬forestTraceControl univ (terminalSampleHost n r) d (1/256) then D.weight r else 0)
  by_cases h : (7/5:ℝ)*d^6<forestClosedSixMass univ (forestAdjMatrix (terminalSampleHost n r))
  · have hh' : ¬forestTraceControl univ (terminalSampleHost n r) d (1/256) :=
      fun hC=>not_lt_of_ge (t4_sixth_cap_of_trace_control _ _ _ hd hC) h
    rw [ite_eq_left h,ite_eq_left hh']
  · simp only [ite_eq_right h]
    split
    · exact D.weight_nonneg r hr
    · exact le_rfl
end
end JSP960.BookPrivateCavity.SameM
