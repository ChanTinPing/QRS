module

-- Source-only: stochastic inputs are the already tracked true prefix, forecast and triple guards.
public import TrueFourCycleAdjacentOpenNativePrivateMask
public import TrueFourCycleAdjacentNativeGramForecast
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Set Finset Filter JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookSingleSurvival.FirstMoment
open scoped Classical BigOperators Topology
noncomputable section

theorem adjacent_open_forecast_safe_envelope {N c ρ : ℝ} (hN : 0<N) (hρ : 0≤ρ ∧ ρ≤1/16)
    (h : |c-Real.sqrt (N/2)/N|≤4*ρ*(Real.sqrt (N/2)/N)) :
    0≤c ∧ c≤1/Real.sqrt N := by
  let q := Real.sqrt (N/2)/N
  have hq : 0≤q := by unfold q; positivity
  have hq' : q≤(3/4:ℝ)/Real.sqrt N := by
    have hTwo : Real.sqrt ((1:ℝ)/2)≤3/4 := by
      have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤1/2)
      nlinarith only [h,Real.sqrt_nonneg ((1:ℝ)/2)]
    have hs : 0<Real.sqrt N := Real.sqrt_pos.2 hN
    calc
      q=Real.sqrt (1/2:ℝ)/Real.sqrt N := by
        unfold q
        rw [show N/2=N*(1/2:ℝ) by ring,Real.sqrt_mul hN.le]
        rw [div_eq_div_iff hN.ne' hs.ne']
        linear_combination Real.sqrt (1/2:ℝ)*(Real.sq_sqrt hN.le)
      _≤_ := div_le_div_of_nonneg_right hTwo hs.le
  have hh : |c-q|≤q/4 := h.trans (by nlinarith only [mul_le_mul_of_nonneg_right hρ.2 hq])
  refine ⟨by linarith only [(abs_le.mp hh).1,hq],?_⟩
  have hS := mul_le_mul_of_nonneg_left hq' (show (0:ℝ)≤5/4 by norm_num)
  have hz : 0≤1/Real.sqrt N := by positivity
  have hA : (5/4:ℝ)*((3/4:ℝ)/Real.sqrt N)=(15/16:ℝ)*(1/Real.sqrt N) := by ring
  rw [hA] at hS
  linarith only [(abs_le.mp hh).2,hS,hz]

set_option maxHeartbeats 700000 in
theorem eventually_adjacent_open_native_mask_at_forecast :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ g,degreeGateStrongPrefix n r nativeGradientA (lowerCommonSteps n) g →
      let os := suffixCatalog (physicalCompleteOffers n) g
      let Γ := physicalCatalog g os.toFinset (fun _ hU=>suffixCatalog_eligible _ _ _ hU)
      ∀ (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),Tendsto Γ.depthMap atTop (𝓝 K) →
      |nativePrefixMeanDensity n g-nativeDegreeScale n/(n:ℝ)|≤
        4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
      (∀ R : Fin 3↪Fin n,(tripleNeighbourFinset g R).card≤20) →
      let B := signedCenter (adjacentNativePrivateAdjacency n g
          (fun e=>Γ.survive (extendMap K) e 1)) (nativePrefixMeanDensity n g)
      ∀ w : AdjacentWedgeKey n,
      (∑ z : Fin n,if edge w.v.val z.val∈g then |B w.c z*B z w.a| else 0)≤
        10*sharedBFLp n (lowerCommonSteps n)+80/sharedBFLD n (lowerCommonSteps n) := by
  have hA : 0<nativeGradientA := by norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM]
  have hAε : nativeGradientA/4≤2*sharedCutEta := by
    norm_num [nativeGradientA,canonicalBFLGamma,canonicalBFLM,sharedCutEta]
  have hV : 0<nativeGradientV := by norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  have hVε : nativeGradientV≤canonicalBFLGamma/10000 := by
    norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  have hErr : 0<canonicalBFLError := by
    norm_num [canonicalBFLError,canonicalBFLGamma,canonicalBFLM]
  have hDegN := eventual_const_rpow_absorption (c:=(2:ℝ))
    (a:= -canonicalBFLError) (b:=0) (by linarith only [hErr])
  have hRho : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos terminalUniformDegreeExponent_pos (by norm_num))).comp
      tendsto_natCast_atTop_atTop
  have hS := hRho.eventually (eventually_le_nhds (show (0:ℝ)<1/16 by norm_num))
  filter_upwards [eventually_adjacent_native_terminal_field_profile hA hAε hV hVε,
    native_moving_stripe_jet_feasible nativeGradientV hV hVε,
    hDegN,hS,eventually_ge_atTop (12:ℕ)] with n hField hSafe hDegN hSmall hN
  intro r g hg os Γ K hK hForecast hTriple B w
  let p := sharedBFLp n (lowerCommonSteps n)
  let D := sharedBFLD n (lowerCommonSteps n)
  let ζ := nativeDegreeMovingStripe n (lowerCommonSteps n)
  have hn₀ : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hp : 0<p := native_degree_grid_p_pos hN le_rfl
  have hD : 0<D := zero_lt_one.trans_le (native_moving_stripe_pointwise n hN _ le_rfl).1
  obtain ⟨hnd,_,hGeo⟩ := complete_accepted_geometry hg.1.1.1.2.1
  have hc : Canonical g := fun e he=>(hGeo e he).1
  obtain ⟨_,_,_,_,_,_,hSmallζ,_,_⟩ := hSafe (lowerCommonSteps n) le_rfl
  change 2200*((n:ℝ)^nativeGradientV)^3*ζ≤1 at hSmallζ
  have hNZ : 0≤ζ := by
    exact (by positivity : 0≤1/Real.sqrt D).trans (native_moving_stripe_pointwise n hN _ le_rfl).2.2.2.1
  have hBase : 1≤((n:ℝ)^nativeGradientV)^3 := by
    have hn₁ : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
    exact one_le_pow₀ (Real.one_le_rpow hn₁ hV.le)
  have hζ : ζ≤1 := by nlinarith only [hSmallζ,mul_le_mul_of_nonneg_right hBase hNZ]
  have hRatio : 1000*((n:ℝ)^nativeGradientV)^3*ζ≤1 := by
    nlinarith only [hSmallζ,mul_nonneg (pow_nonneg (Real.rpow_nonneg hn₀.le nativeGradientV) 3) hNZ]
  have hDg : (degree g w.v.val:ℝ)≤2*(n:ℝ)*p := by
    have h := (lt_of_not_ge (fun H => hg.1.1.2.2 ⟨w.v.val,mem_range.mpr w.v.isLt,le_rfl,H⟩)).le
    have hBound : 2*(n:ℝ)^(-canonicalBFLError)≤1 := by
      simpa only [Real.rpow_zero] using hDegN
    change |(degree g w.v.val:ℝ)-(n:ℝ)*p|≤2*(n:ℝ)^(-canonicalBFLError)*((n:ℝ)*p) at h
    linarith only [(abs_le.mp h).2,
      mul_le_mul_of_nonneg_right hBound (mul_nonneg hn₀.le hp.le)]
  have hPr (x : Fin n) (hx : x≠w.v) : signedSquare (prefixAdjacency g) w.v x≤2*D := by
    rw [prefixAdjacency_square g hx.symm]
    have h := le_of_not_gt (fun H=>hg.2 (Or.inl ⟨w.v,x,hx.symm,H⟩))
    change |((allPairWedges (physicalCompleteOffers n) g
      (canonicalEdge w.v.val x.val)).card:ℝ)-D|≤ζ*D at h
    nlinarith only [(abs_le.mp h).2,mul_le_mul_of_nonneg_right hζ hD.le]
  have hm (e : CutEdge g) : |Γ.survive (extendMap K) e 1|≤2/Real.sqrt D := by
    let Q := degreeGateModelQ D 1
    have hδ := hField r (lowerCommonSteps n) g hg os.toFinset
      (adjacent_native_suffix_equals_live_catalog n g)
      (fun _ hU=>suffixCatalog_eligible _ _ _ hU) K hK e
    have hQ : 0≤Q := by unfold Q degreeGateModelQ; positivity
    have hAbs : |Γ.survive (extendMap K) e 1|≤|Γ.survive (extendMap K) e 1-Q|+|Q| := by
      simpa only [sub_add_cancel] using abs_add_le (Γ.survive (extendMap K) e 1-Q) Q
    rw [abs_of_nonneg hQ] at hAbs
    have hq : Q≤(Real.sqrt D)⁻¹ := by
      simpa only [one_div] using degree_gate_model_q_le_inverse_sqrt hD
    have hM : |Γ.survive (extendMap K) e 1-Q|≤Q :=
      hδ.trans ((mul_le_mul_of_nonneg_left hRatio hQ).trans_eq (mul_one Q))
    refine hAbs.trans ((add_le_add hM hq).trans ?_)
    rw [div_eq_mul_inv]
    linarith only [hq]
  exact adjacent_open_native_private_mask_same_field g w (fun e=>Γ.survive (extendMap K) e 1)
    hc hnd (fun e he=>(hGeo e he).2) hn₀ hD hp.le rfl
    (adjacent_open_forecast_safe_envelope hn₀
      ⟨Real.rpow_nonneg hn₀.le _,hSmall⟩ hForecast)
    hm hDg hPr hTriple

#print axioms eventually_adjacent_open_native_mask_at_forecast
end
end JSP960.TrueFourCycle
