module

public import TrueFourCycleSameMOrdinaryNominalAbsolute
public import TrueFourCycleSameMOrdinaryActualSignedPath
public import TrueFourCycleActualPrivateForecastAbsTail
@[expose] public section

/-! Source only. The conditional thin input is an absolute probability
for the signed cumulative path, through the exact original accepted law. -/
namespace JSP960.TrueFourCycle
open Finset Real Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.IntegerCut
open JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open JSP960.BookSingleSurvival.JointRankLaw (acceptedTrace)
open JSP960.BookSingleSurvival.RankPermutation (rankList)
open JSP960.BookPrivateCavity.SameM (t4RankN signedC4 t4ActualPrefixTrace)
open scoped Classical BigOperators Topology
noncomputable section

theorem ordinary_actual_join_private_absolute_guarded_tail {a v : ℝ}
    (ha : 0<a) (ha' : a/4≤2*sharedCutEta)
    (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000)
    (r : ℕ) (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativePrefixPrivateAbsoluteBad n r (ordinaryQuarterJoin n) a base
        (ordinaryNominalCenter n) (ε*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) := by
  have hK : ∀ᶠ n : ℕ in atTop,actualCut (1/4:ℝ) n≤ordinaryQuarterJoin n ∧
      ordinaryQuarterJoin n≤lowerCommonSteps n := by
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact ordinary_actual_quarter_join_order n hn
  have hBill := ordinary_thick_absolute_window_compensator_tendsto ha ha' hv hv' r base
  have hPos := ordinary_actual_nominal_private_oriented_guarded_tail_at_cut
    ha ha' hv hv' r base ordinaryQuarterJoin hK hBill 1 (by norm_num) ε hε
  have hNeg := ordinary_actual_nominal_private_oriented_guarded_tail_at_cut
    ha ha' hv hv' r base ordinaryQuarterJoin hK hBill (-1) (by norm_num) ε hε
  have hLim := hPos.add hNeg
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) (Eventually.of_forall (fun n=>?_)) hLim
  · unfold prob
    exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
      (by unfold bit; split <;> norm_num)
  · apply ordinary_finite_prob_union_of_imp
    intro z hz
    let G := physicalCompleteGraph n
    let w := acceptedTrace (ordinaryQuarterJoin n) (scan G (rankList z)).2
    let x := ordinaryPrivateC4 n base (ordinaryNominalCenter n) (host G w)
    let t := ε*(n:ℝ)^(3/2:ℝ)
    have h : traceGood (degreeGateStrongPrefix n r a) 0 G w ∧ t< |x| :=
      of_decide_eq_true hz
    by_cases hx : 0≤x
    · rw [abs_of_nonneg hx] at h
      exact Or.inr (decide_eq_true ⟨h.1,show (-1:ℝ)*x< -t by linarith only [h.2]⟩)
    · rw [abs_of_neg (lt_of_not_ge hx)] at h
      exact Or.inl (decide_eq_true ⟨h.1,show (1:ℝ)*x< -t by linarith only [h.2]⟩)

theorem ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_signed_path
    {a v : ℝ} (ha : 0<a) (ha' : a/4≤2*sharedCutEta)
    (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000) (r : ℕ) (base : Offer)
    (hThin : ∀ δ : ℝ,0<δ →
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (ordinaryNativeSignedWindowPathBad n r (ordinaryQuarterJoin n) (lowerCommonSteps n)
          a base (ordinaryNominalCenter n) (δ*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0))
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
      (ordinaryNativePrefixPrivateAbsoluteBad n r (lowerCommonSteps n) a base
        (ordinaryNominalCenter n) (ε*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0) := by
  let δ := ε/4
  let X (n : ℕ) := (n:ℝ)^(3/2:ℝ)
  let u (n : ℕ) := δ*X n
  let z := 5/2-sharedCutEta+128*v
  have hδ : 0<δ := by unfold δ; positivity
  have hEta : 64*v<sharedCutEta := by
    refine (mul_le_mul_of_nonneg_left hv' (by norm_num : (0:ℝ)≤64)).trans_lt ?_
    norm_num [canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hEtaHalf : sharedCutEta<1/2 := by norm_num [sharedCutEta]
  have hz : z<3 := by
    unfold z
    linarith only [hEta,hEtaHalf]
  have hB : Tendsto (fun n : ℕ=>4194304*(n:ℝ)^z/(u n)^2) atTop (𝓝 0) := by
    have H := ordinary_const_rpow_oriented_window_tail (4194304/δ^2) hz
    apply H.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    have hn' : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
    have hX : (X n)^2=(n:ℝ)^(3:ℝ) := by
      unfold X
      rw [←Real.rpow_mul_natCast hn'.le]
      norm_num
    unfold u
    rw [mul_pow,hX]
    field_simp [hδ.ne',(Real.rpow_pos_of_pos hn' (3:ℝ)).ne']
  have hA := ordinary_actual_join_private_absolute_guarded_tail ha ha' hv hv' r base δ hδ
  have hT := hThin δ hδ
  have hLim := hA.add (hB.add hT)
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun n=>?_)) ?_ hLim
  · unfold prob
    exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
      (by unfold bit; split <;> norm_num)
  · filter_upwards [eventually_ordinary_actual_absolute_tail_of_signed_path ha ha' hv hv',
      eventual_const_rpow_absorption (c:=384/δ)
        (show 3/2-sharedCutEta+64*v<(3/2:ℝ) by linarith only [hEta]),
      eventually_ge_atTop (1:ℕ)] with n hWindow hTaylor hn
    let E := 384*(n:ℝ)^(3/2-sharedCutEta+64*v)
    have hE : E≤u n := by
      have H := mul_le_mul_of_nonneg_left hTaylor hδ.le
      have hScale : δ*(384/δ*(n:ℝ)^(3/2-sharedCutEta+64*v))=E := by
        unfold E
        field_simp [hδ.ne']
      rw [hScale] at H
      exact H
    obtain ⟨hq,hqCap⟩ := ordinary_nominal_center_window_caps hn
    have hU : 0<u n := mul_pos hδ (Real.rpow_pos_of_pos
      (by exact_mod_cast (show 0<n by omega)) _)
    have hWindow' := hWindow r (ordinaryQuarterJoin n) (lowerCommonSteps n)
      (ordinary_actual_quarter_join_order n hn).2 (le_refl _)
      base (ordinaryNominalCenter n) hq hqCap (u n) (u n) (u n) hU
    refine (prob_mono_on _ _ _ ?_).trans hWindow'
    intro ξ _ hξ
    let G := physicalCompleteGraph n
    let w := acceptedTrace (lowerCommonSteps n) (scan G (rankList ξ)).2
    let Y := ordinaryPrivateC4 n base (ordinaryNominalCenter n) (host G w)
    have h : traceGood (degreeGateStrongPrefix n r a) 0 G w ∧ ε*X n< |Y| :=
      of_decide_eq_true hξ
    have hSum : u n+u n+u n+E≤ε*X n := by
      have H : 4*u n=ε*X n := by unfold u δ; ring
      linarith only [hE,H]
    exact decide_eq_true ⟨h.1,hSum.trans_lt h.2⟩

theorem actual_private_forecast_signedC4_abs_tail_of_thin_signed_path
    {a v : ℝ} (ha : 0<a) (haγ : a<canonicalBFLGamma)
    (ha' : a/4≤2*sharedCutEta) (hv : 0<v) (hv' : v≤canonicalBFLGamma/10000)
    (base : Offer)
    (hThin : ∀ (r : ℕ) (δ : ℝ),0<δ →
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (ordinaryNativeSignedWindowPathBad n r (ordinaryQuarterJoin n) (lowerCommonSteps n)
          a base (ordinaryNominalCenter n) (δ*(n:ℝ)^(3/2:ℝ)))) atTop (𝓝 0))
    (η : ℝ) (hη : 0<η) :
    Tendsto (fun n=>prob (t4RankN n) (fun ξ=>decide
      (η*(n:ℝ)^(3/2:ℝ)≤|signedC4 (signedCenter
        (nativePrefixGradientField n (rawProxyHost n (t4ActualPrefixTrace n ξ)) base)
        (nativeC4PrefixPredictedDensity n ξ))|))) atTop (𝓝 0) :=
  actual_private_forecast_signedC4_abs_tail ha haγ base
    (fun r=>ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_signed_path
      ha ha' hv hv' r base (hThin r)) η hη

#print axioms ordinary_actual_nominal_private_absolute_guarded_tail_of_thin_signed_path
#print axioms actual_private_forecast_signedC4_abs_tail_of_thin_signed_path
end
end JSP960.TrueFourCycle
