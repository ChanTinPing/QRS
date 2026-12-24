module

-- Source-only: actual passive Gram at the original centre c=E[terminal density|accepted prefix].
public import TrueFourCycleAdjacentNativeGramTerminalField
public import TrueFourCyclePrefixSignedGradientPower
public import TrueFourCyclePrefixSourceSectorBridge
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter MeasureTheory JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.GlobalRankLaw
open scoped Classical BigOperators Topology
noncomputable section

-- Keep the analytic estimates independent of the graph and its local let bindings.
private theorem forecast_weighted_stripe (N w ζ b : ℝ) (hn1 : 1 ≤ N)
    (hw : 0 < w) (hζU : ζ ≤ w * N ^ (-canonicalBFLGamma))
    (hlargeExp : 3 * nativeGradientV - canonicalBFLGamma ≤ -b) :
    (N ^ nativeGradientV)^3 * ζ ≤ w * N ^ (-b) := by
  have hn0 : 0 < N := zero_lt_one.trans_le hn1
  refine (mul_le_mul_of_nonneg_left hζU (by positivity)).trans ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
  have hMul : N ^ (nativeGradientV * (3 : ℕ)) * (w * N ^ (-canonicalBFLGamma)) =
      w * N ^ (3 * nativeGradientV - canonicalBFLGamma) := by
    rw [← mul_assoc, mul_comm _ w, mul_assoc, ← Real.rpow_add hn0]
    push_cast
    ring_nf
  rw [hMul]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hlargeExp) hw.le

private theorem forecast_error_sum (ζ w ρ x y : ℝ)
    (hz : ζ ≤ w * ρ) (hx : x ≤ ρ) (hy : y ≤ ρ) :
    ζ + 2 * x + y ≤ (w + 3) * ρ := by
  linarith only [hz, hx, hy]

private theorem forecast_stripe_budget (a ζ w ρ : ℝ)
    (ha : a * ζ ≤ w * ρ) (hw : 0 ≤ w) (hr : 0 ≤ ρ) :
    1000 * a * ζ ≤ (1001 * w + 9) * ρ := by
  linarith only [ha, mul_nonneg hw hr, hr]

private theorem forecast_shift_budget (w ρ x y : ℝ)
    (hxy : x ≤ y) (hy : y ≤ w * ρ) (hw : 0 ≤ w) (hr : 0 ≤ ρ) :
    2 * (4 * ρ) + x ≤ (1001 * w + 9) * ρ := by
  linarith only [hxy, hy, mul_nonneg hw hr, hr]

private theorem forecast_final_sum (B E w ρ : ℝ) :
    28 * (B * ρ) + 3 * (E * ρ) + 2 * (w * ρ) =
      (3 * E + 28 * B + 2 * w) * ρ := by
  ring

-- This part is independent of the graph and the limiting suffix field.
set_option maxHeartbeats 4500000 in
private theorem forecast_numerical_bounds (n : ℕ) (hN : 12 ≤ n) (c : ℝ)
    (hc : |c-nativeDegreeScale n/(n:ℝ)|≤
      4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ))) :
  let w₀ := bflSignedWeight canonicalBFLM 1 0
  let B : ℝ := 1001*w₀+9
  let E : ℝ := w₀+3
  let i := lowerCommonSteps n
  let N := (n:ℝ)
  let ρ := nativePrefixCenterRadius n
  let p := sharedBFLp n i
  let h := sharedBFLD n i
  let ζ := nativeDegreeMovingStripe n i
  let R := degreeGateModelQ h 1
  let ε := ζ+2*N^(-canonicalBFLError)+1/N
  ρ ≤ min (1/B) (min (1/E) (1/4)) →
  0 ≤ B*ρ ∧ B*ρ ≤ 1 ∧ ε ≤ 1 ∧ |c/R-p| ≤ (B*ρ)*p ∧
  1000*(N^nativeGradientV)^3*ζ ≤ B*ρ ∧
  28*(B*ρ)+3*ε+2*p/h ≤ (3*E+28*B+2*w₀)*ρ := by
  intro w₀ B E i N ρ p h ζ R ε hSmall
  let b := terminalUniformDegreeExponent/2
  have hw : 0<w₀ := by
    as_aux_lemma =>
      unfold w₀ bflSignedWeight; positivity
  have hB : 0<B := by
    as_aux_lemma =>
      dsimp [B]; positivity
  have hE : 0<E := by
    as_aux_lemma =>
      dsimp [E]; positivity
  have hV : 0<nativeGradientV := by
    as_aux_lemma =>
      norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  have hn1 : 1≤N := by
    as_aux_lemma =>
      dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<N := zero_lt_one.trans_le hn1
  have hrho0 : 0≤ρ := Real.rpow_nonneg hn0.le _
  have hi : i≤lowerCommonSteps n := le_rfl
  obtain ⟨hh,_,hInv,hSqrt,hζU⟩ := native_moving_stripe_pointwise n hN i hi
  have hp : 0<p := native_degree_grid_p_pos hN hi
  have hp1 : p≤1 := by
    as_aux_lemma =>
      unfold p sharedBFLp bflNoiseDensity
      have hpC : (0:ℝ)<(n.choose 2:ℝ) := by
        exact_mod_cast Nat.choose_pos (show 2≤n by omega)
      apply (div_le_iff₀ hpC).2
      linarith only [Nat.cast_nonneg (α:=ℝ) i]
  have hlargeExp : 3*nativeGradientV-canonicalBFLGamma≤ -b := by
    as_aux_lemma =>
      norm_num [b,nativeGradientV,terminalUniformDegreeExponent,terminalUniformDegreeA,
        canonicalBFLGamma,canonicalBFLM]
  have hSmallExp : -canonicalBFLError≤ -b := by
    as_aux_lemma =>
      norm_num [b,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLError,
        canonicalBFLGamma,canonicalBFLM]
  have hb1 : (-1:ℝ)≤ -b := by
    as_aux_lemma =>
      norm_num [b,terminalUniformDegreeExponent,terminalUniformDegreeA,canonicalBFLGamma,canonicalBFLM]
  have hρL : 1/N≤ρ := by
    as_aux_lemma =>
      rw [one_div,←Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hn1 hb1
  have hRhoGamma : N^(-canonicalBFLGamma)≤ρ :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by change -canonicalBFLGamma≤ -b; linarith only [hlargeExp,hV])
  have hζR : ζ≤w₀*ρ := hζU.trans (mul_le_mul_of_nonneg_left hRhoGamma hw.le)
  have hInvR : 1/h≤w₀*ρ := (hInv.trans hSqrt).trans hζR
  have hXa : (N^nativeGradientV)^3*ζ≤w₀*ρ :=
    forecast_weighted_stripe N w₀ ζ b hn1 hw hζU hlargeExp
  have hεU : ε≤E*ρ := by
    have hE' := Real.rpow_le_rpow_of_exponent_le hn1 hSmallExp
    change N^(-canonicalBFLError)≤ρ at hE'
    exact forecast_error_sum ζ w₀ ρ (N^(-canonicalBFLError)) (1/N) hζR hE' hρL
  have hB1 : B*ρ≤1 := (le_div_iff₀ hB).mp (hSmall.trans (min_le_left _ _)) |> fun H=>by
    simpa only [mul_comm] using H
  have hE1 : E*ρ≤1 := (le_div_iff₀ hE).mp
    ((hSmall.trans (min_le_right _ _)).trans (min_le_left _ _)) |> fun H=>by
      simpa only [mul_comm] using H
  have hShift := native_center_relative_shift_of_nominal hn0 hp hh (show h=N*p^2 by rfl)
    (show 0≤4*ρ by positivity) hc
  have hInv' : 1/(2*h)≤1/h := by
    apply div_le_div_of_nonneg_left (by norm_num) (zero_lt_one.trans_le hh)
    exact le_mul_of_one_le_left (zero_lt_one.trans_le hh).le (by norm_num)
  change |c/R-p|≤(2*(4*ρ)+1/(2*h))*p at hShift
  have hδ : 1000*(N^nativeGradientV)^3*ζ≤B*ρ :=
    forecast_stripe_budget ((N^nativeGradientV)^3) ζ w₀ ρ hXa hw.le hrho0
  have hShift' : |c/R-p|≤(B*ρ)*p :=
    hShift.trans (mul_le_mul_of_nonneg_right
      (forecast_shift_budget w₀ ρ (1/(2*h)) (1/h) hInv' hInvR hw.le hrho0) hp.le)
  refine ⟨mul_nonneg hB.le hrho0, hB1, hεU.trans hE1, hShift', hδ, ?_⟩
  have hLast : 2*p/h≤2*(w₀*ρ) := by
    rw [div_eq_mul_inv]
    have H := mul_le_mul_of_nonneg_right (show 2*p≤2 by linarith only [hp1])
      (inv_nonneg.mpr (zero_lt_one.trans_le hh).le)
    have I : h⁻¹≤w₀*ρ := by simpa only [one_div] using hInvR
    exact H.trans (mul_le_mul_of_nonneg_left I (by norm_num))
  calc
    _ ≤ 28*(B*ρ)+3*(E*ρ)+2*(w₀*ρ) :=
      add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hεU (by norm_num))) hLast
    _ = _ := forecast_final_sum B E w₀ ρ


set_option maxHeartbeats 4500000 in
private theorem forecast_pointwise {n r : ℕ} {g : Graph} (hN : 12 ≤ n)
    (hg : degreeGateStrongPrefix n r nativeGradientA (lowerCommonSteps n) g)
    (m : CutEdge g → ℝ) (c : ℝ)
    (hc : |c-nativeDegreeScale n/(n:ℝ)|≤
      4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ))) :
  let w₀ := bflSignedWeight canonicalBFLM 1 0
  let B : ℝ := 1001*w₀+9
  let E : ℝ := w₀+3
  let C : ℝ := 3*E+28*B+2*w₀
  let i := lowerCommonSteps n
  let ρ := nativePrefixCenterRadius n
  let h := sharedBFLD n i
  let ζ := nativeDegreeMovingStripe n i
  let R := degreeGateModelQ h 1
  ρ ≤ min (1/B) (min (1/E) (1/4)) →
  (∀ e, |m e-R| ≤ R*(1000*((n:ℝ)^nativeGradientV)^3*ζ)) →
  let A := signedCenter (adjacentNativePrivateAdjacency n g m) c
  (∀ x,A x x=0) ∧
  (∀ x y,x≠y→(∑ z,|A x z*A z y|)≤28) ∧
  (∀ x y,x≠y→|∑ z,A x z*A z y|≤C*ρ) ∧
  (∀ x y z,|A x z*A z y|≤16/h) := by
  intro w₀ B E C i ρ h ζ R hSmall hm A
  obtain ⟨hδ0, hδ1, hε, hShift, hδ, hBound⟩ := forecast_numerical_bounds n hN c hc hSmall
  have hPay (e : CutEdge g) : |m e-R|≤R*(B*ρ) :=
    (hm e).trans (mul_le_mul_of_nonneg_left hδ (by unfold R degreeGateModelQ; positivity))
  have hGr := native_adjacent_gram_of_common_edge_field hN hg m c (B*ρ)
    hδ0 hδ1 hε hShift hPay
  dsimp only at hGr
  exact ⟨hGr.1,hGr.2.1,fun x y hxy => (hGr.2.2.1 x y hxy).trans hBound,hGr.2.2.2⟩

-- Work with an abstract terminal catalog until the very last specialization.
private def forecast_catalog_bound (n : ℕ) (g : Graph) (T : Finset Offer)
    (hw : ∀ U∈T,Eligible g U) (C : ℝ) : Prop :=
      let Γ := physicalCatalog g T hw
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ)),Tendsto Γ.depthMap atTop (𝓝 K) →
      |nativePrefixMeanDensity n g-nativeDegreeScale n/(n:ℝ)|≤
        4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
      let B := signedCenter (adjacentNativePrivateAdjacency n g
          (fun e=>Γ.survive (extendMap K) e 1)) (nativePrefixMeanDensity n g)
      (∀ x,B x x=0) ∧
      (∀ x y,x≠y→(∑ z,|B x z*B z y|)≤28) ∧
      (∀ x y,x≠y→|∑ z,B x z*B z y|≤C*nativePrefixCenterRadius n) ∧
      (∀ x y z,|B x z*B z y|≤16/(sharedBFLD n (lowerCommonSteps n)))

set_option maxHeartbeats 4500000 in
private theorem forecast_all_catalogs :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g,degreeGateStrongPrefix n r nativeGradientA (lowerCommonSteps n) g →
      ∀ (T : Finset Offer),T=liveProposals (physicalCompleteOffers n) g →
      ∀ (hw : ∀ U∈T,Eligible g U), forecast_catalog_bound n g T hw C := by
  let w₀ := bflSignedWeight canonicalBFLM 1 0
  let B : ℝ := 1001*w₀+9
  let E : ℝ := w₀+3
  let C : ℝ := 3*E+28*B+2*w₀
  have hw : 0<w₀ := by
    as_aux_lemma =>
      unfold w₀ bflSignedWeight; positivity
  have hB : 0<B := by
    as_aux_lemma =>
      dsimp [B]; positivity
  have hE : 0<E := by
    as_aux_lemma =>
      dsimp [E]; positivity
  have hC : 0<C := by
    as_aux_lemma =>
      dsimp [C]; positivity
  have hA : 0<nativeGradientA := by
    as_aux_lemma =>
      norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have hAε : nativeGradientA/4≤2*sharedCutEta := by
    as_aux_lemma =>
      norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hV : 0<nativeGradientV := by
    as_aux_lemma =>
      norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  have hVε : nativeGradientV≤canonicalBFLGamma/10000 := by
    as_aux_lemma =>
      norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  let b := terminalUniformDegreeExponent/2
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hrho : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop
  have hSmall := hrho.eventually (eventually_le_nhds (show 0 < min (1/B) (min (1/E) (1/4)) by positivity))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_adjacent_native_terminal_field_profile hA hAε hV hVε,
    hSmall,eventually_ge_atTop (12:ℕ)] with n hField hSmall hN
  intro r g hg T hT hwT
  let Γ := physicalCatalog g T hwT
  exact fun K hK hc => forecast_pointwise hN hg (fun e=>Γ.survive (extendMap K) e 1)
    (nativePrefixMeanDensity n g) hc hSmall
    (hField r (lowerCommonSteps n) g hg T hT hwT K hK)

set_option maxHeartbeats 4500000 in
theorem eventually_adjacent_native_gram_at_forecast :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g,degreeGateStrongPrefix n r nativeGradientA (lowerCommonSteps n) g →
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hU=>suffixCatalog_eligible _ _ _ hU)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),Tendsto Γ.depthMap atTop (𝓝 K) →
      |nativePrefixMeanDensity n g-nativeDegreeScale n/(n:ℝ)|≤
        4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
      let B := signedCenter (adjacentNativePrivateAdjacency n g
          (fun e=>Γ.survive (extendMap K) e 1)) (nativePrefixMeanDensity n g)
      (∀ x,B x x=0) ∧
      (∀ x y,x≠y→(∑ z,|B x z*B z y|)≤28) ∧
      (∀ x y,x≠y→|∑ z,B x z*B z y|≤C*nativePrefixCenterRadius n) ∧
      (∀ x y z,|B x z*B z y|≤16/(sharedBFLD n (lowerCommonSteps n))) := by
  obtain ⟨C,hC,h⟩ := forecast_all_catalogs
  refine ⟨C,hC,h.mono ?_⟩
  intro n hn r g hg os
  exact hn r g hg os.toFinset (adjacent_native_suffix_equals_live_catalog n g)
    (fun _ hU=>suffixCatalog_eligible _ _ _ hU)

#print axioms eventually_adjacent_native_gram_at_forecast
end
end JSP960.TrueFourCycle
