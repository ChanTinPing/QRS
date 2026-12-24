module

public import TrueFourCycleNativePrefixGramOffdiag
public import TrueFourCyclePrefixSignedGradientRank
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter JSP960.TerminalDegreeAdaptive
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.CriticalQuery.FixedSample JSP960.BookSingleSurvival.PrefixMixture JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section

private theorem prefix_gram_weighted_stripe (N w ζ b : ℝ) (hn1 : 1 ≤ N)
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

private theorem prefix_gram_error_sum (ζ w ρ x y : ℝ)
    (hz : ζ ≤ w * ρ) (hx : x ≤ ρ) (hy : y ≤ ρ) :
    ζ + 2 * x + y ≤ (w + 3) * ρ := by
  linarith only [hz, hx, hy]

private theorem prefix_gram_stripe_budget (a ζ w ρ : ℝ)
    (ha : a * ζ ≤ w * ρ) (hw : 0 ≤ w) (hr : 0 ≤ ρ) :
    1000 * a * ζ ≤ (1001 * w + 9) * ρ := by
  linarith only [ha, mul_nonneg hw hr, hr]

private theorem prefix_gram_shift_budget (w ρ x y : ℝ)
    (hxy : x ≤ y) (hy : y ≤ w * ρ) (hw : 0 ≤ w) (hr : 0 ≤ ρ) :
    2 * (4 * ρ) + x ≤ (1001 * w + 9) * ρ := by
  linarith only [hxy, hy, mul_nonneg hw hr, hr]

private def prefix_gram_W : ℝ := bflSignedWeight canonicalBFLM 1 0
private def prefix_gram_B : ℝ := 1001*prefix_gram_W+9
private def prefix_gram_E : ℝ := prefix_gram_W+3
private def prefix_gram_C : ℝ := 3*prefix_gram_E+28*prefix_gram_B+2*prefix_gram_W

private theorem prefix_gram_W_pos : 0 < prefix_gram_W := by
  unfold prefix_gram_W bflSignedWeight
  positivity

private theorem prefix_gram_B_pos : 0 < prefix_gram_B := by
  have hw := prefix_gram_W_pos
  unfold prefix_gram_B
  positivity

private theorem prefix_gram_E_pos : 0 < prefix_gram_E := by
  have hw := prefix_gram_W_pos
  unfold prefix_gram_E
  positivity

private theorem prefix_gram_C_pos : 0 < prefix_gram_C := by
  have hw := prefix_gram_W_pos
  have hB := prefix_gram_B_pos
  have hE := prefix_gram_E_pos
  unfold prefix_gram_C
  positivity

private theorem prefix_gram_radius_limit : Tendsto nativePrefixCenterRadius atTop (𝓝 0) := by
  have hb : 0 < terminalUniformDegreeExponent/2 :=
    div_pos terminalUniformDegreeExponent_pos (by norm_num)
  exact (tendsto_rpow_neg_atTop hb).comp tendsto_natCast_atTop_atTop

private theorem prefix_gram_radius_small (B E : ℝ) (hB : 0 < B) (hE : 0 < E) :
    ∀ᶠ n in atTop, nativePrefixCenterRadius n ≤ min (1/B) (min (1/E) (1/4)) := by
  exact prefix_gram_radius_limit.eventually (eventually_le_nhds
    (show 0 < min (1/B) (min (1/E) (1/4)) by positivity))

private theorem prefix_gram_a_pos : 0 < nativeGradientA := by
  norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]

private theorem prefix_gram_a_le : nativeGradientA/4 ≤ 2*sharedCutEta := by
  norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]

private theorem prefix_gram_v_pos : 0 < nativeGradientV := by
  norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]

private theorem prefix_gram_v_le : nativeGradientV ≤ canonicalBFLGamma/10000 := by
  norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]

private def prefix_gram_estimate_at (N : ℕ) : Prop :=
    ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix N r nativeGradientA i g →
      let p := sharedBFLp N i
      let h := sharedBFLD N i
      let ζ := nativeDegreeMovingStripe N i
      let R := degreeGateModelQ h 1
      let ε := ζ + 2*(N:ℝ)^(-canonicalBFLError) + 1/N
      ∀ (δ c : ℝ), 1000*((N:ℝ)^nativeGradientV)^3*ζ≤δ → δ≤1 → ε≤1 →
        0≤c → |c/R-p|≤δ*p → ∀ (base : Offer) (u w : Fin N),u≠w →
      |signedSquare (signedCenter (nativePrefixGradientField N g base) c) u w|≤
        3*ε+28*δ+2*p/h

private theorem prefix_gram_eventual_estimate : ∀ᶠ n : ℕ in atTop, prefix_gram_estimate_at n :=
  native_prefix_gram_offdiag_bound prefix_gram_a_pos prefix_gram_a_le prefix_gram_v_pos prefix_gram_v_le

private def prefix_gram_goal (C : ℝ) (n : ℕ) : Prop :=
      ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix n r nativeGradientA i g →
      ∀ c : ℝ, |c-nativeDegreeScale n/(n:ℝ)|≤
          4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
        ∀ base : Offer, ∀ u w : Fin n, u≠w →
        |signedSquare (signedCenter (nativePrefixGradientField n g base) c) u w|≤
          C*nativePrefixCenterRadius n

private theorem prefix_gram_rescale (e B E w y ρ : ℝ) (he : e ≤ E*ρ)
    (hy : y ≤ 2*(w*ρ)) :
    3*e+28*(B*ρ)+y ≤ (3*E+28*B+2*w)*ρ := by
  calc
    _ ≤ 3*(E*ρ)+28*(B*ρ)+2*(w*ρ) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num)) le_rfl) hy
    _ = _ := by ring

set_option maxHeartbeats 4500000 in
private theorem prefix_gram_step (n : ℕ) (hN : 12 ≤ n)
    (hs : nativePrefixCenterRadius n ≤ min (1/prefix_gram_B) (min (1/prefix_gram_E) (1/4)))
    (hGrad : prefix_gram_estimate_at n) : prefix_gram_goal prefix_gram_C n := by
  unfold prefix_gram_goal
  intro r i g hg c hc base u z huz
  let w₀ := bflSignedWeight canonicalBFLM 1 0
  let B : ℝ := 1001*w₀+9
  let E : ℝ := w₀+3
  let C : ℝ := 3*E+28*B+2*w₀
  have hw : 0<w₀ := prefix_gram_W_pos
  have hB : 0<B := prefix_gram_B_pos
  have hE : 0<E := prefix_gram_E_pos
  have hV := prefix_gram_v_pos
  let b := terminalUniformDegreeExponent/2
  let N := (n:ℝ)
  let ρ := nativePrefixCenterRadius n
  let p := sharedBFLp n i
  let h := sharedBFLD n i
  let ζ := nativeDegreeMovingStripe n i
  let R := degreeGateModelQ h 1
  let ε := ζ+2*N^(-canonicalBFLError)+1/N
  have hSmall : ρ ≤ min (1/B) (min (1/E) (1/4)) := hs
  have hn1 : 1≤N := by
    as_aux_lemma =>
      dsimp [N]; exact_mod_cast (show 1≤n by omega)
  have hn0 : 0<N := zero_lt_one.trans_le hn1
  have hrho0 : 0≤ρ := Real.rpow_nonneg hn0.le _
  have hi : i≤lowerCommonSteps n := hg.1.1.1.1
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
    prefix_gram_weighted_stripe N w₀ ζ b hn1 hw hζU hlargeExp
  have hεU : ε≤E*ρ := by
    have hE' := Real.rpow_le_rpow_of_exponent_le hn1 hSmallExp
    change N^(-canonicalBFLError)≤ρ at hE'
    exact prefix_gram_error_sum ζ w₀ ρ (N^(-canonicalBFLError)) (1/N) hζR hE' hρL
  have hB1 : B*ρ≤1 := (le_div_iff₀ hB).mp (hSmall.trans (min_le_left _ _)) |> fun H=>by
    simpa only [mul_comm] using H
  have hE1 : E*ρ≤1 := (le_div_iff₀ hE).mp
    ((hSmall.trans (min_le_right _ _)).trans (min_le_left _ _)) |> fun H=>by
      simpa only [mul_comm] using H
  have hFour : 4*ρ≤1 := by
    have H := (hSmall.trans (min_le_right _ _)).trans (min_le_right _ _)
    linarith only [H]
  have hc0 : 0≤c := by
    have hNat : 0≤nativeDegreeScale n/N := by unfold nativeDegreeScale; positivity
    nlinarith only [(abs_le.mp hc).1,mul_le_of_le_one_left hNat hFour]
  have hShift := native_center_relative_shift_of_nominal hn0 hp hh (show h=N*p^2 by rfl)
    (show 0≤4*ρ by positivity) hc
  have hInv' : 1/(2*h)≤1/h := by
    apply div_le_div_of_nonneg_left (by norm_num) (zero_lt_one.trans_le hh)
    exact le_mul_of_one_le_left (zero_lt_one.trans_le hh).le (by norm_num)
  change |c/R-p|≤(2*(4*ρ)+1/(2*h))*p at hShift
  have hδ : 1000*(N^nativeGradientV)^3*ζ≤B*ρ :=
    prefix_gram_stripe_budget ((N^nativeGradientV)^3) ζ w₀ ρ hXa hw.le hrho0
  have hShift' : |c/R-p|≤(B*ρ)*p :=
    hShift.trans (mul_le_mul_of_nonneg_right
      (prefix_gram_shift_budget w₀ ρ (1/(2*h)) (1/h) hInv' hInvR hw.le hrho0) hp.le)
  refine (hGrad r i g hg (B*ρ) c hδ hB1 (hεU.trans hE1) hc0 hShift' base u z huz).trans ?_
  change 3*ε+28*(B*ρ)+2*p/h≤C*ρ
  have hPow : 2*p/h≤2*(w₀*ρ) := by
    rw [div_eq_mul_inv]
    have H := mul_le_mul_of_nonneg_right (show 2*p≤2 by linarith only [hp1])
      (inv_nonneg.mpr (zero_lt_one.trans_le hh).le)
    have I : h⁻¹≤w₀*ρ := by simpa only [one_div] using hInvR
    exact H.trans (mul_le_mul_of_nonneg_left I (by norm_num : (0:ℝ)≤2))
  exact prefix_gram_rescale ε B E w₀ (2*p/h) ρ hεU hPow

-- Abstract both the filter argument and the existential witness. The numerical
-- value of the bound is irrelevant when combining the three eventual facts.
private theorem prefix_gram_lift (P Q : ℕ → Prop) (R : ℝ → ℕ → Prop)
    (c : ℝ) (hc : 0 < c)
    (hP : ∀ᶠ n in atTop, P n) (hQ : ∀ᶠ n in atTop, Q n)
    (step : ∀ n, 12 ≤ n → Q n → P n → R c n) :
    ∃ C>0, ∀ᶠ n in atTop, R C n := by
  refine ⟨c,hc,?_⟩
  filter_upwards [hP,hQ,eventually_ge_atTop (12:ℕ)] with n hp hq hn
  exact step n hn hq hp

private theorem prefix_gram_small_at_top :
    ∀ᶠ n : ℕ in atTop, nativePrefixCenterRadius n ≤ min (1/prefix_gram_B) (min (1/prefix_gram_E) (1/4)) :=
  prefix_gram_radius_small prefix_gram_B prefix_gram_E prefix_gram_B_pos prefix_gram_E_pos

set_option maxHeartbeats 2200000 in
theorem native_gram_guard_power :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      ∀ r i : ℕ, ∀ g, degreeGateStrongPrefix n r nativeGradientA i g →
      ∀ c : ℝ, |c-nativeDegreeScale n/(n:ℝ)|≤
          4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
        ∀ base : Offer, ∀ u w : Fin n, u≠w →
        |signedSquare (signedCenter (nativePrefixGradientField n g base) c) u w|≤
          C*nativePrefixCenterRadius n := by
  exact prefix_gram_lift prefix_gram_estimate_at
    (fun n => nativePrefixCenterRadius n ≤ min (1/prefix_gram_B) (min (1/prefix_gram_E) (1/4)))
    prefix_gram_goal prefix_gram_C prefix_gram_C_pos prefix_gram_eventual_estimate
    prefix_gram_small_at_top prefix_gram_step

def nativeC4LeftGram (n : ℕ) (r : OriginalRank n) (base : Offer) (u v : Fin n) : ℝ :=
  signedSquare (signedCenter (nativePrefixGradientField n
    (host (physicalCompleteGraph n) (nativeC4OriginalPrefix n r)) base)
    (nativeC4PrefixPredictedDensity n r)) u v

set_option maxHeartbeats 1700000 in
theorem native_C4_prefix_gram_rank_power :
    ∃ C>0, ∀ᶠ n : ℕ in atTop,
      prob (actualRankLaw (physicalCompleteOffers n)) (fun r=>decide
        (∃ (base : Offer) (u v : Fin n), u≠v ∧ C*nativePrefixCenterRadius n <
          |nativeC4LeftGram n r base u v|)) ≤
        7*(n:ℝ)^(-1:ℝ)+8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ) := by
  obtain ⟨C,hC,hPower⟩ := native_gram_guard_power
  have hA : 0<nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have hAγ : nativeGradientA<canonicalBFLGamma := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  let c := nativeGradientA/12
  have hc : 0<c := by unfold c; positivity
  have h6 : 6*c≤nativeGradientA := by unfold c; linarith
  have h6ε : 6*c≤2*sharedCutEta := by norm_num [c,nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have h6m : 6*c≤1/2 := by norm_num [c,nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  obtain ⟨k,hK⟩ := degree_gate_strong_prefix_base_loss hc h6 h6ε h6m 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  filter_upwards [hPower,hK,t4_eventually_cut_gate hA hAγ 1 (by norm_num),
    native_prefix_center_polynomial_any_cut] with n hPower hK hBase hCenter
  let T := physicalCompleteOffers n
  let g := physicalCompleteGraph n
  let H := lowerCommonSteps n
  let P := actualRankLaw T
  let A := actualRankGate T H g (t4ActualGood n nativeGradientA)
  let B := actualRankGate T H g (degreeGateStrongPrefix n k nativeGradientA)
  let D := fun r : OriginalRank n => decide (4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ))≤
    |nativePrefixCenterAt n H r-nativeDegreeScale n/(n:ℝ)|)
  let F := fun r : OriginalRank n=>decide (∃ (base : Offer) (u v : Fin n), u≠v ∧ C*nativePrefixCenterRadius n <
          |nativeC4LeftGram n r base u v|)
  change prob P F≤_
  have hBase' : prob P (fun r=>!A r)≤5*(n:ℝ)^(-1:ℝ) := hBase
  have hK' : prob P (fun r=>A r && !B r)≤2*(n:ℝ)^(-1:ℝ) := hK
  have hStrong : prob P (fun r=> !B r)≤7*(n:ℝ)^(-1:ℝ) := by
    have hm := prob_mono_on P (fun r=> !B r) (fun r=> (!A r) || (A r && !B r)) (by
      intro r _ h
      cases hA : A r <;> simp_all only [Bool.not_false,Bool.false_or,Bool.true_or,
        Bool.true_and,Bool.not_true])
    refine hm.trans ((finite_prob_or_bound P (fun r=>!A r) (fun r=>A r && !B r)).trans ?_)
    linarith only [hBase',hK']
  have hM := prob_mono_on P F (fun r=> (!B r) || D r) (by
    intro r hr hF
    by_cases hB : B r=true
    · by_cases hD : D r=true
      · simp [hD]
      · exfalso
        obtain ⟨base,u,v,huv,hV⟩ := of_decide_eq_true hF
        have hGoodTrace : traceGood (degreeGateStrongPrefix n k nativeGradientA) 0 g
            (nativeC4OriginalPrefix n r) := of_decide_eq_true hB
        have hGood := traceGood_final_guard _ 0 g _ hGoodTrace
        rw [Nat.zero_add] at hGood
        have hD' : |nativeC4PrefixPredictedDensity n r-nativeDegreeScale n/(n:ℝ)| ≤
            4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) := by
          apply le_of_not_gt
          intro hD''
          exact hD (decide_eq_true hD''.le)
        exact (not_lt_of_ge (hPower k H _ hGood _ hD' base u v huv)) hV
    · cases h : B r <;> simp_all)
  refine hM.trans ((finite_prob_or_bound P (fun r=>!B r) D).trans ?_)
  have hD' : prob P D≤8*nativePrefixCenterRadius n+4*(n:ℝ)^(-2:ℝ) := hCenter H
  linarith only [hStrong,hD']

#print axioms native_gram_guard_power
#print axioms native_C4_prefix_gram_rank_power
end
end JSP960.TrueFourCycle
