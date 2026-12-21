module

public import BookJointSurvivalPhysicalRowsOnly
public import BookSingleSurvivalLocalCavityCertificate
public import BookSingleSurvivalActualCutRates
@[expose] public section

/-! The physical lower uses a logarithmic witness cutoff but full
finite scanner fuel. They are not identified. -/
namespace JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.DepthReady JSP960.BookPrivateCavity Filter Asymptotics
open scoped Topology
noncomputable section

def sharedLowerFuel (n : ℕ) : ℕ := n^3 + witnessDepth n
noncomputable def sharedLowerRows (n : ℕ) : ℕ := ⌊2*lowerCommonD n⌋₊
noncomputable def sharedLowerRadius (u : ℝ) (n : ℕ) : ℝ := (n:ℝ)^(-u/4)
noncomputable def sharedLowerCavityError (u : ℝ) (n : ℕ) : ℝ := 3*sharedLowerRadius u n

structure SharedLowerCertificateMargins (n : ℕ) (u δ : ℝ) : Prop where
  hD : 0 < lowerCommonD n
  hFour : 4 ≤ lowerCommonD n
  hDhi : lowerCommonD n ≤ n
  hδ₀ : 0 ≤ δ
  hδHalf : δ ≤ 1/2
  hr : 0 < sharedLowerRadius u n
  hrQuarter : sharedLowerRadius u n ≤ 1/4
  hB : ((sharedLowerRows n):ℝ) ≤ 2*lowerCommonD n
  hSmall :
    (n:ℝ)^(u/16)*normalizedFinalTime (lowerCommonD n)*
      (δ+((sharedLowerRows n:ℝ)/lowerCommonD n)*
        (3*(8*normalizedFinalTime (lowerCommonD n)/lowerCommonD n) +
         400*(sharedLowerRadius u n)^2))+
        8*normalizedFinalTime (lowerCommonD n)/lowerCommonD n < sharedLowerRadius u n
  hN : 2*(sharedLowerRows n:ℝ) ≤ ((sharedLowerFuel n+1-witnessDepth n+1:ℕ):ℝ)+2
  hPair :
    Real.exp (sharedLowerRadius u n)/(1-sharedLowerRadius u n)+
      (sharedLowerRows n:ℝ)*depthEnvelope (sharedLowerRows n)
        (sharedLowerFuel n+1-witnessDepth n+1)/benchmark (lowerCommonD n) 1 ≤ 21/20
  hFail : sharedLowerRadius u n+depthEnvelope (sharedLowerRows n)
      (sharedLowerFuel n+1-witnessDepth n+1) ≤ 1/4
  hErr : 2*sharedLowerRadius u n*benchmark (lowerCommonD n) 1 +
      (sharedLowerRows n:ℝ)*((2*(sharedLowerRows n:ℝ))^(sharedLowerFuel n+1)/
        ((sharedLowerFuel n+2).factorial:ℝ)) ≤ sharedLowerCavityError u n*benchmark (lowerCommonD n) 1
  hErrOne : sharedLowerCavityError u n ≤ 1

set_option maxHeartbeats 1200000 in
theorem eventually_shared_lower_certificate_margins {u : ℝ} (hu : 0 < u) (huThin : u ≤ sharedCutEta)
    (δ : ℕ → ℝ) (hδ : ∀ᶠ n : ℕ in atTop, 0 ≤ δ n ∧ δ n ≤ (n:ℝ)^(-u)) :
    ∀ᶠ n : ℕ in atTop, SharedLowerCertificateMargins n u (δ n) := by
  have hP := shared_cut_pure_tracker_margins (show (0:ℝ)<1 by norm_num) hu huThin δ hδ
  have hNcast : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hLinear := hNcast.eventually (eventually_linear_cutoff_error hu (huThin.trans (by norm_num [sharedCutEta])))
  have hSmall := hNcast.eventually (eventually_banned_scalar_stability hu)
  have hBig := hNcast.eventually ((tendsto_rpow_atTop hu).eventually_ge_atTop 4)
  have hLogO := hNcast.eventually ((IsLittleO.bound (isLittleO_log_rpow_atTop (show 0 < u/16 by linarith))
    (show (0:ℝ)<1 by norm_num)))
  have hR : Tendsto (sharedLowerRadius u) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0:ℝ)<u/4 by linarith)).comp hNcast
    unfold sharedLowerRadius
    simpa only [Function.comp_def,neg_div] using h
  have hRsmall := hR.eventually_lt_const (show (0:ℝ) < 1/8 by norm_num)
  have hDen : Tendsto (fun n => 1-sharedLowerRadius u n) atTop (𝓝 1) := by
    simpa only [sub_zero] using hR.const_sub 1
  have hNum := Real.continuous_exp.continuousAt.tendsto.comp hR
  have hRatio : Tendsto (fun n => Real.exp (sharedLowerRadius u n)/(1-sharedLowerRadius u n) +
      sharedLowerRadius u n) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n => Real.exp (sharedLowerRadius u n)/(1-sharedLowerRadius u n)) atTop
        (𝓝 (Real.exp 0/1)) := hNum.div hDen one_ne_zero
    simpa only [Real.exp_zero,div_one,add_zero] using h1.add hR
  have hRatio1 := hRatio.eventually_lt_const (show (1:ℝ) < 21/20 by norm_num)
  have hAbs := eventual_const_rpow_absorption (c:=8*Real.exp 1) (a:=1) (b:=3) (by norm_num)
  filter_upwards [hP,hLinear,hSmall,hBig,hLogO,hRsmall,hRatio1,hAbs,eventually_ge_atTop (12:ℕ)]
    with n hp hL hSmallN hBigN hLog hRsm hRat habs hn
  let D := lowerCommonD n
  let S := normalizedFinalTime D
  let P := (n:ℝ)^(u/16)
  let r := sharedLowerRadius u n
  let B := sharedLowerRows n
  let F := sharedLowerFuel n
  let R := F+1-witnessDepth n+1
  let q := benchmark D 1
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hD4 : 4 ≤ D := hBigN.trans hp.hdlo
  have hD : 0 < D := by linarith
  have hS0 : 0 ≤ S := (normalizedFinalTime_pos hD).le
  have hp0 : 0 ≤ P := Real.rpow_nonneg hn0.le _
  have hSB : S ≤ (n:ℝ)^(u/16) := by
    change ‖Real.log (n:ℝ)‖ ≤ 1*‖(n:ℝ)^(u/16)‖ at hLog
    rw [Real.norm_of_nonneg (Real.log_nonneg hn1),Real.norm_of_nonneg hp0,one_mul] at hLog
    exact (normalizedFinalTime_le_log (by exact_mod_cast (show 3 ≤ n by omega)) hD hp.hdhi).trans hLog
  obtain ⟨_,hδHalf,_,_,hSt⟩ := hSmallN D S P (δ n) 0 hp.hdlo hS0 hSB hp0 le_rfl hp.hδ₀ hp.hδ le_rfl (by positivity)
  simp only [zero_div,add_zero,mul_zero,Real.exp_zero,mul_one] at hδHalf hSt
  have hB : (B:ℝ) ≤ 2*D := Nat.floor_le (by positivity)
  have hB₂ : (B:ℝ)/D ≤ 2 := (div_le_iff₀ hD).mpr (by simpa only [mul_comm] using hB)
  have hC : P*S*(δ n+((B:ℝ)/D)*(3*(8*S/D)+400*r^2))+8*S/D < r := by
    have hBterm := mul_le_mul_of_nonneg_right hB₂
      (show 0 ≤ 3*(8*S/D)+400*r^2 by positivity)
    exact (add_le_add_left (mul_le_mul_of_nonneg_left (add_le_add_right hBterm (δ n))
      (mul_nonneg hp0 hS0)) _).trans_lt hSt
  have hExp : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  have hRaw : 8*Real.exp 1*D ≤ (n:ℝ)^3 := by
    exact (mul_le_mul_of_nonneg_left hp.hdhi (show 0 ≤ 8*Real.exp 1 by positivity)).trans
      (by simpa only [Real.rpow_one,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] using habs)
  have hRlo : n^3 ≤ R := by unfold R F sharedLowerFuel; omega
  have hFlo : n^3 ≤ F+1 := by unfold F sharedLowerFuel; omega
  have hDR : 8*Real.exp 1*D ≤ (R:ℝ) :=
    hRaw.trans (by exact_mod_cast hRlo)
  have hDF : 8*Real.exp 1*D ≤ ((F+1:ℕ):ℝ) := hRaw.trans (by exact_mod_cast hFlo)
  have hCutR := hL D R hp.hdlo hp.hdhi hDR
  have hCutF := hL D (F+1) hp.hdlo hp.hdhi hDF
  have hBR' : 4*Real.exp 1*B ≤ 8*Real.exp 1*D := by
    have hh := mul_le_mul_of_nonneg_left hB (show 0 ≤ 4*Real.exp 1 by positivity)
    linarith only [hh]
  have hBR : 4*Real.exp 1*B ≤ (R:ℝ) := hBR'.trans hDR
  have hBF : 4*Real.exp 1*B ≤ ((F+1:ℕ):ℝ) := hBR'.trans hDF
  have hhalfR := depthEnvelope_linear (B:ℝ) R (Nat.cast_nonneg _) hBR
  have hhalfF := depthEnvelope_linear (B:ℝ) (F+1) (Nat.cast_nonneg _) hBF
  have hQ : 0 < q := benchmark_pos hD.le (by norm_num)
  have hQ1 : q ≤ 1 := by
    unfold q benchmark
    have hh : 1 ≤ Real.sqrt (1+2*D*1) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
    exact inv_le_one_of_one_le₀ hh
  have hSmallR : 2*D*(1/2:ℝ)^R ≤ r*q := by
    have h := hCutR.2.2
    change 2*r*q+2*D*(1/2:ℝ)^R ≤ 3*r*q at h
    linarith
  have hRatioR : (B:ℝ)*depthEnvelope B R/q ≤ r := by
    apply (div_le_iff₀ hQ).mpr
    exact (mul_le_mul hB hhalfR (depth_nonneg (Nat.cast_nonneg _) _) (by positivity)).trans hSmallR
  have hDepthR : depthEnvelope B R ≤ r := by
    have h1 : (1/2:ℝ)^R ≤ 2*D*(1/2:ℝ)^R := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 2*D by linarith)
        (show 0 ≤ (1/2:ℝ)^R by positivity)
    exact hhalfR.trans (h1.trans (hSmallR.trans (mul_le_of_le_one_right hCutR.1.le hQ1)))
  have hN : 2*(B:ℝ) ≤ (R:ℝ)+2 := by
    have h := mul_le_mul_of_nonneg_right hExp (Nat.cast_nonneg (α:=ℝ) B)
    nlinarith
  have hErr : 2*r*q+(B:ℝ)*depthEnvelope B (F+1) ≤ 3*r*q := by
    exact (add_le_add_right (mul_le_mul hB hhalfF (depth_nonneg (Nat.cast_nonneg _) _)
      (show 0 ≤ 2*D by positivity)) _).trans hCutF.2.2
  exact ⟨hD,hD4,hp.hdhi,hp.hδ₀,hδHalf,hCutR.1,hCutR.2.1,hB,hC,hN,
    (add_le_add_right hRatioR _).trans hRat.le,by change r < 1/8 at hRsm; linarith,hErr,by
      unfold sharedLowerCavityError; have h : r ≤ 1/4 := hCutR.2.1; change 3*r ≤ 1; linarith⟩

end
end JSP960.BookJointSurvival.Timeline
