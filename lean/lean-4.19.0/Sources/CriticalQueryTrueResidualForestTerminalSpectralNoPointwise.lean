module

public import CriticalQueryTrueResidualForestTerminalSpectralTransfer
public import CriticalQueryTrueResidualForestNativeSixPowerTrace
public import CriticalQueryTrueResidualForestSpectralNoPointwiseProbability
@[expose] public section
namespace JSP960.CriticalQuery.FixedSample
open Finset Filter JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.RemovalProcess JSP960.TerminalInvariants
open scoped Classical Topology
noncomputable section

/-- Quantitative moment handoff to the actual terminal host spectral event.
The exponent in the error comes independently from the degree mean; the
closed-walk trace uses the actual priority law, not a reference graph. -/
theorem forest_terminal_sample_spectral_power_no_pointwise
    (C β η : ℝ) (hC : 1≤C) (hSix : forestSixTraceRateConstant≤C)
    (hη : 0<η) (hηβ : η<β) (hβ : β≤forestT4RateExponent)
    (hMean : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*t4Nominal n*(1-C*(n:ℝ)^(-β))≤forestTerminalDegreeMean n) :
    ∀ᶠ n : ℕ in atTop,
      let D := actualRankLaw (physicalCompleteOffers n)
      let d := (n:ℝ)*t4Nominal n
      let a := (n:ℝ)^(-η)
      (∑ i∈D.outcomes,if ¬forestSpectralOpOK univ (terminalSampleHost n i)
        (13*d^2*a^(1/3:ℝ)) then D.weight i else 0)≤
      7*C*(n:ℝ)^(η-β) := by
  classical
  have _hβ0 : 0<β := hη.trans hηβ
  have hCast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have hA := (tendsto_rpow_neg_atTop hη).comp hCast
  filter_upwards [hMean,forest_terminal_sample_host_six_power_mean,
    hA.eventually (Iio_mem_nhds (show (0:ℝ)<1/16 by norm_num)),
    eventually_ge_atTop (1:ℕ)] with n hm ht hA hn
  let D := actualRankLaw (physicalCompleteOffers n)
  let d := (n:ℝ)*t4Nominal n
  let a := (n:ℝ)^(-η)
  let u := C*(n:ℝ)^(-β)
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn'
  have hd : 0<d := mul_pos hn0 (forest_t4_nominal_pos n (by omega))
  have hN : 0<((univ:Finset (Fin n)).card:ℝ) := by rwa [card_univ,Fintype.card_fin]
  have ha : 0<a := Real.rpow_pos_of_pos hn0 _
  have ha1 : a≤1/16 := le_of_lt hA
  have hh : forestSixTraceRateConstant*(n:ℝ)^(-forestT4RateExponent)≤u := by
    exact (mul_le_mul_of_nonneg_right hSix (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn' (by linarith)) (by linarith))
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (add_le_add_right hh 1) (pow_nonneg hd.le _))
  have h := forest_spectral_no_pointwise_fail_mass D.outcomes D.weight (terminalSampleHost n) univ
    d u a hd ha ha1 hN D.weight_nonneg D.total hm ht'
  have he : 7*u/a=7*C*(n:ℝ)^(η-β) := by
    unfold u a
    rw [div_eq_mul_inv,←Real.rpow_neg hn0.le,neg_neg]
    calc
      _ = 7*C*((n:ℝ)^(-β)*(n:ℝ)^η) := by ring
      _ = _ := by rw [←Real.rpow_add hn0]; congr 2; ring
  rwa [he] at h
end
end JSP960.CriticalQuery.FixedSample
