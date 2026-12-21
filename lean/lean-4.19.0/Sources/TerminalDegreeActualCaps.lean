module

public import TerminalDegreeActualPolynomial
public import BookPrivateCavitySameMStaticPositiveT4NativeMaxDegree
@[expose] public section

/-! Common literal terminal-degree gate for the analysis of sampled
graphs and the same-edge-count comparison. -/
namespace JSP960.TerminalDegreeAdaptive
open Filter Finset JSP960.RemovalProcess JSP960.TerminalInvariants JSP960.BookPrivateCavity JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity.SameM JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival IntegerCut HistoryExpectation GlobalRankLaw
open scoped Topology
noncomputable section
local instance : DecidableEq Offer := Classical.decEq _

theorem native_degree_nominal_exact {n : ℕ} (hn : 0<n) :
    (n:ℝ)*t4Nominal n=nativeDegreeScale n := by
  have hn0 : 0<(n:ℝ) := by exact_mod_cast hn
  have hs : 0<Real.sqrt (2*(n:ℝ)) := Real.sqrt_pos.2 (by positivity)
  unfold nativeDegreeScale t4Nominal
  rw [←div_eq_mul_inv]
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  rw [div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  field_simp
  ring

theorem native_degree_fixed_windows :
    ∀ᶠ n : ℕ in atTop,
      (0.70:ℝ)*Real.sqrt n≤nativeDegreeLowCut terminalUniformDegreeA n ∧
      nativeDegreeHighCut terminalUniformDegreeA n≤
        min ((0.715:ℝ)*Real.sqrt n) ((101/100:ℝ)*(n:ℝ)*t4Nominal n) := by
  have ha : 0<terminalUniformDegreeA := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have haη : terminalUniformDegreeA≤sharedCutEta := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have haΓ : terminalUniformDegreeA<canonicalBFLGamma := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hz := eventual_const_rpow_absorption (c:=2000)
    (show -terminalUniformDegreeA/8<0 by linarith)
  filter_upwards [eventually_gt_atTop (0:ℕ),hz,native_degree_polynomial_windows ha haη haΓ] with n hn h hBand
  rw [Real.rpow_zero] at h
  let δ := (n:ℝ)^(-terminalUniformDegreeA/8)
  let s := Real.sqrt (n:ℝ)
  let t := nativeDegreeScale n
  have hδ : 0≤δ := Real.rpow_nonneg (by positivity) _
  have hδ' : δ≤1/2000 := by change 2000*δ≤1 at h; linarith
  have hts : (0.705:ℝ)*s≤t ∧ t≤(0.71:ℝ)*s := by
    have hs : 0≤s := Real.sqrt_nonneg _
    have ht : 0≤t := Real.sqrt_nonneg _
    have hs2 : s^2=(n:ℝ) := Real.sq_sqrt (by positivity)
    have ht2 : t^2=(n:ℝ)/2 := Real.sq_sqrt (by positivity)
    constructor
    · apply (sq_le_sq₀ (by positivity) ht).mp
      rw [mul_pow,hs2,ht2]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
    · apply (sq_le_sq₀ ht (by positivity)).mp
      rw [mul_pow,hs2,ht2]
      nlinarith only [Nat.cast_nonneg (α:=ℝ) n]
  have hLo : (0.70:ℝ)*s≤(1-8*δ)*t := by
    have h1 := mul_le_mul_of_nonneg_right (show (0.996:ℝ)≤1-8*δ by linarith)
      (Real.sqrt_nonneg ((n:ℝ)/2))
    have h2 := mul_le_mul_of_nonneg_left hts.1 (show (0:ℝ)≤0.996 by norm_num)
    have h3 := mul_le_mul_of_nonneg_right (show (0.70:ℝ)≤0.996*0.705 by norm_num)
      (Real.sqrt_nonneg (n:ℝ))
    change (0.996:ℝ)*t≤(1-8*δ)*t at h1
    change (0.70:ℝ)*s≤0.996*0.705*s at h3
    linarith only [h1,h2,h3]
  have hHi : (1+8*δ)*t≤(0.715:ℝ)*s := by
    have h1 := mul_le_mul_of_nonneg_right (show 1+8*δ≤(1.004:ℝ) by linarith)
      (Real.sqrt_nonneg ((n:ℝ)/2))
    have h2 := mul_le_mul_of_nonneg_left hts.2 (show (0:ℝ)≤1.004 by norm_num)
    have h3 := mul_le_mul_of_nonneg_right (show (1.004:ℝ)*0.71≤0.715 by norm_num)
      (Real.sqrt_nonneg (n:ℝ))
    change (1+8*δ)*t≤(1.004:ℝ)*t at h1
    change (1.004:ℝ)*0.71*s≤0.715*s at h3
    linarith only [h1,h2,h3]
  refine ⟨hLo.trans hBand.1,le_min (hBand.2.trans hHi) (hBand.2.trans ?_)⟩
  rw [mul_assoc,native_degree_nominal_exact hn]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem native_terminal_uniform_degree_fixed (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,
      greedyMean (physicalCompleteOffers n)
        (fun G=>bit (nativeTerminalDegreeBad n ((0.70:ℝ)*Real.sqrt n) ((0.715:ℝ)*Real.sqrt n) G))
        (physicalCompleteGraph n).length (physicalCompleteGraph n) ≤ 2*(n:ℝ)^(-k) := by
  have ha : 0<terminalUniformDegreeA := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have haη : terminalUniformDegreeA≤sharedCutEta := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have haΓ : terminalUniformDegreeA<canonicalBFLGamma := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  apply native_degree_uniform_terminal_window ha haη haΓ hk _ _
  filter_upwards [native_degree_fixed_windows] with n h
  exact ⟨h.1,h.2.trans (min_le_left _ _)⟩

theorem native_terminal_upper_bad_rank (k : ℝ) (hk : 0≤k) :
    ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (t4NativeDegreeUpperBad n)≤2*(n:ℝ)^(-k) := by
  have ha : 0<terminalUniformDegreeA := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have haη : terminalUniformDegreeA≤sharedCutEta := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have haΓ : terminalUniformDegreeA<canonicalBFLGamma := by
    norm_num [terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  let low := fun n : ℕ=>(0.70:ℝ)*Real.sqrt n
  let hi := fun n : ℕ=>(101/100:ℝ)*(n:ℝ)*t4Nominal n
  have hWin : ∀ᶠ n : ℕ in atTop,low n≤nativeDegreeLowCut terminalUniformDegreeA n ∧
      nativeDegreeHighCut terminalUniformDegreeA n≤hi n := by
    filter_upwards [native_degree_fixed_windows] with n h
    exact ⟨h.1,h.2.trans (min_le_right _ _)⟩
  filter_upwards [native_degree_uniform_terminal_window ha haη haΓ hk low hi hWin] with n h
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let q := fun G=>nativeTerminalDegreeBad n (low n) (hi n) G
  have hh := actual_rank_terminal_query_eq_uniform_deletion T g (completeInitial_nodup n) q g.length le_rfl
  rw [←hh] at h
  apply le_trans _ h
  apply prob_mono_on
  intro r hr hb
  obtain ⟨x,hx⟩ := of_decide_eq_true hb
  exact (t4ClassicalBit_iff _).mpr ⟨x,Or.inr hx.le⟩

#print axioms native_terminal_uniform_degree_fixed
#print axioms native_terminal_upper_bad_rank
end
end JSP960.TerminalDegreeAdaptive
