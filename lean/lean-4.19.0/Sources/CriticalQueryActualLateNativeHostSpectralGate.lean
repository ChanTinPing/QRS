module

public import CriticalQueryActualLateNativeHostGate
public import TerminalDegreeActualCaps
@[expose] public section

/-! Polynomially small failures for both the actual host degree gate
and the actual sixth-trace operator gate. No conditioning on a
reference ER host is used. -/
namespace JSP960.CriticalQuery.FixedSample
open Filter Finset JSP960.TerminalDegreeAdaptive JSP960.RemovalProcess JSP960.TerminalInvariants
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM JSP960.RemovalTerminalLaw JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival GlobalRankLaw HistoryExpectation
open scoped Topology
noncomputable section

def nativeFIFOSpectralBeta : ℝ := min t4SingleRateExponent forestT4RateExponent

def nativeFIFOSpectralEta : ℝ := nativeFIFOSpectralBeta/2

def nativeFIFOSpectralC : ℝ := max (max 1 forestSixTraceRateConstant) (t4SingleRateC+1)

def nativeFIFOSpectralScale (n : ℕ) : ℝ :=
  13*(nativeDegreeScale n)^2*(((n:ℝ)^(-nativeFIFOSpectralEta))^(1/3:ℝ))

def nativeFIFOSpectralBad (n : ℕ) (r : OriginalRank n) : Bool :=
  t4ClassicalBit (¬forestSpectralOpOK univ (terminalSampleHost n r) (nativeFIFOSpectralScale n))

theorem nativeFIFOSpectralBeta_pos : 0<nativeFIFOSpectralBeta := by
  apply lt_min _ forestT4RateExponent_pos
  norm_num [t4SingleRateExponent,t4FixedRateA,canonicalBFLGamma,canonicalBFLM]

theorem nativeFIFOSpectralEta_pos : 0<nativeFIFOSpectralEta := half_pos nativeFIFOSpectralBeta_pos

theorem nativeFIFOSpectralC_pos : 0<nativeFIFOSpectralC :=
  zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem nativeFIFOSpectralScale_nonneg (n : ℕ) : 0≤nativeFIFOSpectralScale n := by
  unfold nativeFIFOSpectralScale
  positivity

attribute [local irreducible] physicalCompleteOffers physicalCompleteGraph terminalSampleHost

theorem native_fifo_spectral_bad_small :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (nativeFIFOSpectralBad n)≤
        7*nativeFIFOSpectralC*(n:ℝ)^(-nativeFIFOSpectralEta) := by
  classical
  let C := nativeFIFOSpectralC
  let β := nativeFIFOSpectralBeta
  let η := nativeFIFOSpectralEta
  have hβ : 0<β := nativeFIFOSpectralBeta_pos
  have hη : 0<η := nativeFIFOSpectralEta_pos
  have hC : 1≤C := (le_max_left _ _).trans (le_max_left _ _)
  have hSix : forestSixTraceRateConstant≤C := (le_max_right _ _).trans (le_max_left _ _)
  have hβsix : β≤forestT4RateExponent := min_le_right _ _
  have hβmean : β≤t4SingleRateExponent := min_le_left _ _
  have hLt : η<β := half_lt_self hβ
  have hMean : ∀ᶠ n : ℕ in atTop,
      (n:ℝ)*t4Nominal n*(1-C*(n:ℝ)^(-β))≤forestTerminalDegreeMean n := by
    filter_upwards [eventually_ge_atTop (1:ℕ),forest_terminal_mean_degree_lower_power] with n hn h
    have hN : (1:ℝ)≤n := by exact_mod_cast hn
    have hC₀ : 0≤t4SingleRateC+1 := by unfold t4SingleRateC; positivity
    have hC₁ : t4SingleRateC+1≤C := le_max_right _ _
    have hS : (t4SingleRateC+1)*(n:ℝ)^(-t4SingleRateExponent)≤C*(n:ℝ)^(-β) := by
      apply mul_le_mul hC₁ (Real.rpow_le_rpow_of_exponent_le hN (by linarith)) (by positivity) (by linarith)
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hS _) (by unfold t4Nominal; positivity)).trans h
  filter_upwards [eventually_gt_atTop (0:ℕ),
    forest_terminal_sample_spectral_power_no_pointwise C β η hC hSix hη hLt hβsix hMean] with n hn h
  have hExp : η-β= -η := by change β/2-β= -(β/2); ring
  rw [hExp,native_degree_nominal_exact hn] at h
  unfold prob nativeFIFOSpectralBad
  refine le_trans ?_ h
  apply sum_le_sum
  intro r hr
  let S := forestSpectralOpOK univ (terminalSampleHost n r) (nativeFIFOSpectralScale n)
  let w := (actualRankLaw (physicalCompleteOffers n)).weight r
  change w*bit (t4ClassicalBit (¬S)) ≤ (if ¬S then w else 0)
  by_cases he : S
  · have hb : t4ClassicalBit (¬S)=false := by unfold t4ClassicalBit; simp [he]
    rw [ite_eq_right (not_not_intro he),hb]; simp [bit]
  · have hb := (t4ClassicalBit_iff _).mpr he
    rw [ite_eq_left he,hb]; simp [bit]

theorem native_fifo_spectral_gate_extract {n : ℕ} (r : OriginalRank n)
    (h : nativeFIFOSpectralBad n r=false) :
    forestSpectralOpOK univ (terminalSampleHost n r) (nativeFIFOSpectralScale n) := by
  by_contra hn
  have he : nativeFIFOSpectralBad n r=true := (t4ClassicalBit_iff _).mpr hn
  simp [h] at he

#print axioms native_fifo_spectral_bad_small
end
end JSP960.CriticalQuery.FixedSample
