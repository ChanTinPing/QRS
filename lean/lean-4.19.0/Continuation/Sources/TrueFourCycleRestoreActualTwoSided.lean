module

public import TrueFourCycleRestoreActualScaleFactors
@[expose] public section

/-! Source only. Two-sided forecast-centred limit for the literal
restored sector at the actual accepted thin cut. -/
namespace JSP960.TrueFourCycle
open Filter Finset Set Real
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.GlobalRankLaw
open JSP960.CodegreeMomentAssembly
open scoped Topology Classical BigOperators
noncomputable section

private theorem restore_close_product {x y b δ : ℝ}
    (hx : |x-1|≤δ) (hy : |y-b|≤δ) (hY : |y|≤2) :
    |x*y-b|≤3*δ := by
  rw [show x*y-b=(x-1)*y+(y-b) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hδ : 0≤δ := (abs_nonneg _).trans hx
  have h := mul_le_mul hx hY (abs_nonneg _) hδ
  linarith only [h,hy]

theorem restore_scaled_normalization_error {X x a s f e δ : ℝ}
    (hδ : 0≤δ) (hδsmall : δ≤1/4)
    (hx : |x-1|≤δ) (ha : |a-4/3|≤δ) (hs : |s-1|≤δ)
    (hf : |f-1|≤δ) (he : |e|≤δ)
    (hIdentity : X*(s*f)=2*x*a+e*s) :
    |X-8/3|≤32*δ := by
  obtain ⟨haL,haU⟩ := abs_le.mp ha
  obtain ⟨hsL,hsU⟩ := abs_le.mp hs
  obtain ⟨hfL,hfU⟩ := abs_le.mp hf
  have hSa : |a|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hSs : |s|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hSf : |f|≤2 := abs_le.mpr ⟨by linarith,by linarith⟩
  have hs₀ : (3/4:ℝ)≤s := by linarith
  have hf₀ : (3/4:ℝ)≤f := by linarith
  have hHalf : (1/2:ℝ)≤s*f := by
    have H := mul_le_mul hs₀ hf₀ (by norm_num : (0:ℝ)≤3/4) (by linarith)
    linarith only [H]
  have hY := restore_close_product hx ha hSa
  have hZ := restore_close_product hs hf hSf
  have hErr : |e*s|≤2*δ := by
    rw [abs_mul]
    exact (mul_le_mul he hSs (abs_nonneg _) hδ).trans_eq (by ring)
  have hRearrange :
      (X-(8/3))*(s*f)=2*(x*a-4/3)+e*s-(8/3)*(s*f-1) := by
    linear_combination hIdentity
  have hSize : |X-8/3| * (s*f)≤16*δ := by
    rw [←abs_of_nonneg (show 0≤s*f by linarith only [hHalf]),←abs_mul,hRearrange]
    refine (abs_sub_le _ 0 _).trans ?_
    simp only [sub_zero,zero_sub,abs_neg]
    refine (add_le_add_right (abs_add_le _ _) _).trans ?_
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
      abs_of_nonneg (by norm_num : (0:ℝ)≤8/3)]
    rw [abs_mul] at hErr
    linarith only [hY,hZ,hErr]
  have hBound := mul_le_mul_of_nonneg_left hHalf (abs_nonneg (X-8/3))
  linarith only [hBound,hSize]

private theorem restore_capacity_ratio_close {y r : ℝ}
    (hr : r≤1/2) (hy : |y-1|≤r) : |y^5-1|≤31*r := by
  have hr₀ := (abs_nonneg _).trans hy
  obtain ⟨hyL,hyU⟩ := abs_le.mp hy
  have hy₀ : 0≤y := by linarith
  have hy₂ : y≤2 := by linarith
  have hPoly : 0≤y^4+y^3+y^2+y+1 := by positivity
  have hPoly' : y^4+y^3+y^2+y+1≤31 := by
    have hy₄ := pow_le_pow_left₀ hy₀ hy₂ 4
    have hy₃ := pow_le_pow_left₀ hy₀ hy₂ 3
    have hy₂' := pow_le_pow_left₀ hy₀ hy₂ 2
    linarith only [hy₄,hy₃,hy₂',hy₂]
  rw [show y^5-1=(y-1)*(y^4+y^3+y^2+y+1) by ring,
    abs_mul,abs_of_nonneg hPoly]
  exact (mul_le_mul hy hPoly' hPoly hr₀).trans_eq (by ring)

theorem original_jsp960_restore_eight_thirds_absolute_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (restorePrefixLaw n) (fun w=>decide
      (ε≤|prefixNaturalRestore n (host (physicalCompleteGraph n) w)-(8/3:ℝ)|))) atTop (𝓝 0) := by
  let δ := min (1/4:ℝ) (ε/64)
  have hδ : 0<δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ≤1/4 := min_le_left _ _
  have hδε : δ≤ε/64 := min_le_right _ _
  let G (n : ℕ) : PrefixTrace (lowerCommonSteps n) → Graph := host (physicalCompleteGraph n)
  let rawBad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := decide
    ((δ/256)*(n:ℝ)^(3/2:ℝ)≤|restoreOrderedRaw n (G n w)-restoreOrderedDiamondMain n (G n w)|)
  let countBad (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) := decide
    (δ≤|restoreDiamondCount (n:=n) (G n w)/restoreDiamondNorm n-1|)
  have hRaw : Tendsto (fun n=>prob (restorePrefixLaw n) (rawBad n)) atTop (𝓝 0) :=
    restore_actual_raw_absolute_residual_tail (δ/256) (by positivity)
  have hPos := native_c4_cut_a_pos
  have hCut : nativeC4CutA<canonicalBFLGamma := by
    unfold nativeC4CutA canonicalBFLError at hPos ⊢
    linarith only [hPos]
  have hCount : Tendsto (fun n=>prob (restorePrefixLaw n) (countBad n)) atTop (𝓝 0) :=
    restore_actual_prefix_diamond_whp hPos hCut δ hδ
  let union (n : ℕ) (w : PrefixTrace (lowerCommonSteps n)) :=
    (!restoreCommonGuard n w) || (rawBad n w || countBad n w)
  have hUnion : Tendsto (fun n=>prob (restorePrefixLaw n) (union n)) atTop (𝓝 0) :=
    restore_probability_or_tends_zero _ _ restore_actual_common_guard_negligible
      (restore_probability_or_tends_zero _ _ hRaw hCount)
  have hAmp : ∀ᶠ n in atTop,|restoreScaledDiamondAmplitude n-4/3|<δ := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp restore_scaled_diamond_amplitude_tendsto) δ hδ
  have hSize : ∀ᶠ n in atTop,|restoreOrderedFallingFactor n-1|<δ := by
    simpa only [Real.dist_eq] using
      (Metric.tendsto_nhds.mp restore_ordered_falling_factor_tendsto) δ hδ
  have hRadius : ∀ᶠ n in atTop,restoreSignedForecastRadius n≤δ/32 :=
    restore_scaled_radius_tendsto_zero.eventually_le_const (by positivity)
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hUnion
  · unfold prob
    refine sum_nonneg fun w hw=>mul_nonneg ((restorePrefixLaw n).weight_nonneg w hw) ?_
    unfold bit
    split <;> norm_num
  · filter_upwards [hAmp,hSize,hRadius,eventually_ge_atTop (12:ℕ)] with n ha hs hρ hn
    apply prob_mono_on
    intro w _ hBad
    by_contra hUnionBad
    have hGates := Bool.eq_false_iff.mpr hUnionBad
    simp only [union,Bool.or_eq_false_iff,Bool.not_eq_false'] at hGates
    let g := G n w
    let q := nativePrefixMeanDensity n g
    let b := restoreNominalCenter n
    let C := restoreOrderedCapacity n b
    let y := q/b
    let f := y^5
    let x := restoreDiamondCount (n:=n) g/restoreDiamondNorm n
    let s := restoreOrderedFallingFactor n
    let a := restoreScaledDiamondAmplitude n
    let e := (restoreOrderedRaw n g-restoreOrderedDiamondMain n g)/C
    let X := prefixNaturalRestore n g
    have hb : 0<b := by
      unfold b
      rw [restore_nominal_center_sqrt n (by omega)]
      have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      positivity
    have hCap : (1/256:ℝ)*(n:ℝ)^(3/2:ℝ)≤C := restore_nominal_capacity_lower n (by omega)
    have hC0 : 0<C := (show 0<(1/256:ℝ)*(n:ℝ)^(3/2:ℝ) by
      have hN : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
      positivity).trans_le hCap
    have hx : |x-1|≤δ := (lt_of_not_ge (of_decide_eq_false hGates.2.2)).le
    have hRawSmall : |restoreOrderedRaw n g-restoreOrderedDiamondMain n g|<
        (δ/256)*(n:ℝ)^(3/2:ℝ) := lt_of_not_ge (of_decide_eq_false hGates.2.1)
    have he : |e|≤δ := by
      unfold e
      rw [abs_div,abs_of_pos hC0]
      apply (div_le_iff₀ hC0).mpr
      have h := mul_le_mul_of_nonneg_left hCap hδ.le
      linarith only [hRawSmall,h]
    have hCenter : |q-b|<restoreSignedForecastRadius n*b :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hGates.1).2
    have hy : |y-1|≤δ/32 := by
      unfold y
      rw [show q/b-1=(q-b)/b by field_simp [hb.ne'],abs_div,abs_of_pos hb]
      apply (div_le_iff₀ hb).mpr
      exact hCenter.le.trans (mul_le_mul_of_nonneg_right hρ hb.le)
    have hf : |f-1|≤δ := by
      have h := restore_capacity_ratio_close (show δ/32≤1/2 by linarith) hy
      exact h.trans (by linarith only [hδ])
    have hf0 : 0<f := by linarith only [(abs_le.mp hf).1,hδ1]
    have hForecast : restoreOrderedCapacity n q=C*f :=
      restore_forecast_capacity_eq_nominal_ratio n (by omega) q
    have hLeading : restoreOrderedDiamondMain n g*s=C*(2*x*a) :=
      restore_diamond_main_scaled_exact n hn g
    have hE : restoreOrderedRaw n g-restoreOrderedDiamondMain n g=e*C := by
      unfold e
      field_simp [hC0.ne']
    have hRatio : X*f=restoreOrderedRaw n g/C := by
      change restoreOrderedRaw n g/restoreOrderedCapacity n q*f=_
      rw [hForecast]
      field_simp [hC0.ne',hf0.ne']; ring
    have hExact : X*(s*f)=2*x*a+e*s := by
      apply mul_right_cancel₀ hC0.ne'
      calc
        X*(s*f)*C=(X*f)*s*C := by ring
        _ = restoreOrderedRaw n g*s := by rw [hRatio]; field_simp [hC0.ne']
        _ = (restoreOrderedDiamondMain n g+e*C)*s := by rw [←hE]; ring
        _ = (2*x*a+e*s)*C := by rw [add_mul,hLeading]; ring
    have hBound := restore_scaled_normalization_error hδ.le hδ1 hx ha.le hs.le hf he hExact
    have hh : ε≤|X-8/3| := of_decide_eq_true hBad
    linarith only [hh,hBound,hδε,hε]


theorem original_jsp960_restore_rank_eight_thirds_absolute_tail (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n=>prob (actualRankLaw (physicalCompleteOffers n)) (fun z=>decide
      (ε≤|prefixNaturalRestore n (t4ActualPrefixHost n z)-(8/3:ℝ)|))) atTop (𝓝 0) := by
  apply (original_jsp960_restore_eight_thirds_absolute_tail ε hε).congr
  intro n
  exact (rank_accepted_prefix_probability (physicalCompleteOffers n) (lowerCommonSteps n)
    (physicalCompleteGraph n) (completeInitial_nodup n) _).symm

#print axioms original_jsp960_restore_rank_eight_thirds_absolute_tail

#print axioms original_jsp960_restore_eight_thirds_absolute_tail
end
end JSP960.TrueFourCycle