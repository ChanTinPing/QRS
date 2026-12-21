module

public import BookJointSurvivalIntegerWidth
@[expose] public section

/-! All pure numerical hypotheses of the feasible upper at one
concrete shared integer cut. The remaining inputs at this point are
probabilistic statements about the same prefix, not rate choices. -/

namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut Filter
open scoped Topology

noncomputable def commonPadding (c : ℝ) (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  prefixPadding n (sharedUpperRoots c n) 4 (sharedUpperDepth n) (lowerCommonSteps n)
    (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
noncomputable def commonPaddedP (c : ℝ) (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  bookPaddedDensity n (sharedUpperRoots c n) 4 (sharedUpperDepth n) (lowerCommonSteps n)
    (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
noncomputable def commonPaddedD (c : ℝ) (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  bookPaddedTarget n (sharedUpperRoots c n) 4 (sharedUpperDepth n) (lowerCommonSteps n)
    (lowerCommonD n) (lowerCommonM₀ n) (δ n) (lowerCommonEll n)
noncomputable def commonPaddedEta (c u : ℝ) (δ : ℕ → ℝ) (n : ℕ) : ℝ :=
  bookPaddedEta n (sharedUpperRoots c n) 4 (sharedUpperDepth n) (lowerCommonSteps n)
    u (lowerCommonM₀ n) (δ n) (lowerCommonEll n)

set_option maxHeartbeats 925000 in
theorem shared_integer_width_conditions {c u : ℝ} (hc : 0 < c) (hu : 0 < u)
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u)) :
    Tendsto (fun n => (sharedUpperRoots c n:ℝ)*commonPaddedEta c u δ n) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,
      WidthConditions n (sharedUpperRoots c n) 4 (sharedUpperDepth n) (sharedUpperRows n)
        (sharedUpperHalfDepth n) (sharedUpperCandidates n) (commonPaddedP c δ n) (commonPaddedD c δ n)
        (commonPaddedEta c u δ n) (1/3) (1/4) (1/500) (1/100000000) 3 5 sharedUpperTheta := by
  have hCap := (shared_upper_support_and_width hc)
  obtain ⟨_,hEtaBig,hEta,hPad⟩ := lower_integer_cut_padding_rates (sharedUpperRoots c) sharedUpperDepth δ
    hu (show (0:ℝ) ≤ 5 by norm_num) (shared_upper_root_envelope hc) (hCap.mono fun _ h => h.1) hδ
  have hPad₂ := hPad.eventually_lt_const (show (1:ℝ) < 2 by norm_num)
  have hEta₁ := hEtaBig.eventually_lt_const (show (0:ℝ)<1 by norm_num)
  have hpAbs := eventual_const_rpow_absorption (c:=4) (a:=sharedCutEta-1/2) (b:=(-3/8:ℝ))
    (by norm_num [sharedCutEta])
  have hdAbs := eventual_const_rpow_absorption (c:=33) (a:=2*sharedCutEta) (b:=(1/100000000:ℝ))
    (by norm_num [sharedCutEta])
  refine ⟨hEta,?_⟩
  filter_upwards [hCap,shared_upper_raw_rows,shared_upper_root_envelope hc,shared_upper_roots_small_power hc,
    hPad₂,hEta₁,hpAbs,hdAbs,hδ,eventually_ge_atTop (12:ℕ)] with n hw hRaw hRoot hRootPow hS₂ hη₁ hpr hdr hδn hn
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hη₀ : 0 ≤ sharedCutEta := sharedCutEta_lower_admissible.1.le
  have hηs : sharedCutEta ≤ (1:ℝ)/2 := by norm_num [sharedCutEta]
  obtain ⟨hpl,hpu,hdl,hdu⟩ := integer_cut_polynomial_corridor hη₀ hηs hn
  obtain ⟨hM,_,_⟩ := integer_cut_log_and_edges hη₀ hηs hn
  have hm : 0 < lowerCommonM₀ n-3*(lowerCommonSteps n:ℝ) :=
    (Real.rpow_pos_of_pos hn' _).trans_le hM
  have he : 0 ≤ lowerCommonEll n := by unfold lowerCommonEll; positivity
  have hξ := paddedSpreadExponent_nonneg (bookSupportCap (sharedUpperRoots c n) 4 (sharedUpperDepth n))
    (lowerCommonSteps n) hn' hm hδn.1 he
  have hS : 1 ≤ commonPadding c δ n := Real.one_le_exp hξ
  have hS₀ : 0 ≤ commonPadding c δ n := zero_le_one.trans hS
  have hS₂' : commonPadding c δ n ≤ 2 := hS₂.le
  have hp₀ : 0 ≤ lowerCommonP n := (Real.rpow_nonneg hn'.le _).trans hpl
  have hd₀ : 1 ≤ lowerCommonD n := (Real.one_le_rpow hn₁ (by positivity)).trans hdl
  have hP : commonPaddedP c δ n = lowerCommonP n * commonPadding c δ n := rfl
  have hD : commonPaddedD c δ n = (commonPadding c δ n)^2*lowerCommonD n := rfl
  have hE : commonPaddedEta c u δ n = paddedCavityError (3*(n:ℝ)^(-u/4)) (commonPadding c δ n) := rfl
  have hp0 : 0 ≤ commonPaddedP c δ n := by rw [hP]; positivity
  have hd0 : 1 ≤ commonPaddedD c δ n := by rw [hD]; exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hS) hd₀
  have hEta0 : 0 ≤ commonPaddedEta c u δ n := by rw [hE]; exact paddedCavityError_nonneg (by positivity) hS
  have hEta1 : commonPaddedEta c u δ n ≤ 1 := by
    have hr : 1 ≤ (sharedUpperRoots c n:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) (sharedUpperRoots c n)]
    have hh : commonPaddedEta c u δ n ≤ (sharedUpperRoots c n+1:ℝ)*commonPaddedEta c u δ n :=
      le_mul_of_one_le_left hEta0 hr
    exact hh.trans hη₁.le
  have hp : commonPaddedP c δ n ≤ (n:ℝ)^(-3/8:ℝ) := by
    rw [hP]
    have hpU : lowerCommonP n ≤ 2*(n:ℝ)^(sharedCutEta-1/2) := by
      rw [Real.rpow_sub hn',←mul_div_assoc]
      exact hpu
    apply le_trans (mul_le_mul hpU hS₂' hS₀ (by positivity))
    convert hpr using 1
    ring
  have hd : 1+2*commonPaddedD c δ n ≤ (n:ℝ)^(1/100000000:ℝ) := by
    have hBig : commonPaddedD c δ n ≤ 16*(n:ℝ)^(2*sharedCutEta) := by
      rw [hD]
      have hh := mul_le_mul (pow_le_pow_left₀ hS₀ hS₂' 2) hdu (show 0 ≤ lowerCommonD n from zero_le_one.trans hd₀) (by positivity)
      rw [←Real.rpow_mul_natCast hn'.le,show sharedCutEta*(2:ℕ)=2*sharedCutEta by push_cast; ring] at hh
      convert hh using 1
      · rfl
      · ring

    have hs : 1 ≤ (n:ℝ)^(2*sharedCutEta) := Real.one_le_rpow hn₁ (by positivity)
    exact (show 1+2*commonPaddedD c δ n ≤ 33*(n:ℝ)^(2*sharedCutEta) by linarith).trans hdr
  have hCapScale : (sharedUpperRoots c n+1:ℝ)*commonPaddedD c δ n*commonPaddedP c δ n ≤ (n:ℝ)^(-(1/4):ℝ) := by
    have hd' : commonPaddedD c δ n ≤ (n:ℝ)^(1/100000000:ℝ) :=
      (by linarith : commonPaddedD c δ n ≤ 1+2*commonPaddedD c δ n).trans hd
    have hh := mul_le_mul (mul_le_mul hRootPow hd' (by linarith) (by positivity)) hp hp0 (by positivity)
    rw [← Real.rpow_add hn',← Real.rpow_add hn'] at hh
    exact hh.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [sharedUpperTheta]))
  refine ⟨by omega,hp0,hd0,⟨hEta0,hEta1⟩,bookPadded_calibration _ _ _ _ _ _ _ _ _ rfl,
    hp.trans (Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num)),hCapScale,hw.2,hd,?_ ,?_ ,rfl, Nat.le_ceil _,hRaw⟩
  · unfold sharedUpperCandidates
    rw [Nat.cast_pow,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast]
  · exact (by linarith : (sharedUpperRoots c n:ℝ) ≤ (sharedUpperRoots c n:ℝ)+1).trans hRoot

end JSP960.BookJointSurvival.Timeline


