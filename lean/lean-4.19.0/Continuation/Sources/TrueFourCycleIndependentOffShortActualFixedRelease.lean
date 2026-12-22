module

public import TrueFourCycleIndependentOffShortActualReleaseRowCap
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory JSP960.TrueFourCycle JSP960.TerminalDegreeAdaptive JSP960.BookPrivateCavity
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookSingleSurvival.PrefixMixture
open JSP960.CodegreeMomentAssembly JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut
open scoped Classical Topology BigOperators Interval ENNReal
noncomputable section

def offShortReadyDepth (N i D : ℕ) : Prop :=
    let h := sharedBFLD N i
    let S := degreeGateNormHorizon h
    let ζ := offShortReleaseStripe N i
    let X := (N:ℝ)^offShortReleaseV
    let E := degreeGateCavityError h S (1000*X^3*ζ) ζ 2 X
    let ρ := 8*S/h
    ∀ G : Graph,G.Sublist (physicalCompleteGraph N)→ offDeepWheelGood N i G →
      let T := liveProposals (physicalCompleteOffers N) G
      let hw : ∀ τ∈T,Eligible G τ := fun _ ht=>(mem_filter.mp ht).2
      let K := degreeGateEdgeCatalog T
      let C := physicalCatalog G T hw
      ∀ j≥D,∀ (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)],
      (∀ (e : CutEdge G) (Z : Finset Offer),Z.card≤3→∀ t∈Icc (0:ℝ) 1,
        |(∏ q∈(K.offers e.1)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q t).toReal))-
            degreeGateModelQ h t|≤((1+6*ρ)*Real.exp E-1+ζ)*degreeGateModelQ h t) ∧
      (∀ (e : CutEdge G) (q : CutFace T),q∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q.1 t).toReal≤ρ+ζ)

def offShortReadyBase (N i : ℕ) : ℕ :=
  if h : ∃ D,offShortReadyDepth N i D then Classical.choose h else 0

def offShortReleaseDepth (L N i : ℕ) : ℕ :=
  offShortReadyBase N i+offShortReleaseCutoff L N+2

def offShortReleaseFixedPrice (B L N i : ℕ) : ℝ :=
  let h := wheelCutDensity N (lowerCommonM₀ N) i
  let U := offShortReleasePortWidth N L h
  (2*offShortReleaseGradientBound N i/offShortReleaseLiveFloor N i)*
    offShortActualEndpointBudget N i ((N:ℝ)^offShortReleaseV*U) (degreeGateModelQ h 1*U)
      (offShortReleaseRelativeEta N i) (offShortReleaseMAt B L N i) (offShortReleaseCutoff L N+1)

/-- Per-host absolute estimate for the original short injective
score, valid at every deterministic depth above the release depth. -/
theorem off_short_actual_fixed_injective_dial_price
    (B L : ℕ) (base : Offer) (depth : ℕ→ℕ→ℕ)
    (hDepthLower : ∀ N i,offShortReleaseDepth L N i≤depth N i)
    (s : ℝ) (hs : |s|=1) :
    ∀ᶠ N : ℕ in atTop,∀ i<lowerCommonSteps N,∀ b∈Icc (0:ℝ) 1,
      guardedHostMean (physicalCompleteOffers N) (offShortReleaseGood N)
        (fun G=>|offNativeRetainedDialScore N (depth N i) G
          (offShortActualAllRootRoster N (depth N i) B L (offShortReleaseCutoff L N) G base)
          (fun e=>s*offShortReleaseActualGradient N base G e) b|)
        i 0 (physicalCompleteGraph N)≤offShortReleaseFixedPrice B L N i := by
  let J (N i : ℕ) := offShortReleaseCutoff L N
  let K (N _i : ℕ) (G : Graph) (e : Edge) := s*offShortReleaseActualGradient N base G e
  let h (N i : ℕ) := wheelCutDensity N (lowerCommonM₀ N) i
  let U (N i : ℕ) := offShortReleasePortWidth N L (h N i)
  let V (N i : ℕ) := (N:ℝ)^offShortReleaseV*U N i
  let P (N i : ℕ) := degreeGateModelQ (h N i) 1*U N i
  let v := offShortReleaseV
  have hv : 0<v := off_short_release_exponents.1
  have hv5 : 5*v<offDeepGamma := by
    norm_num [v,offShortReleaseV,offDeepEta,offDeepGamma,offDeepM]
  have hStopped : OffShortActualStoppedInputs v B L base depth J (fun n i=>J n i+1)
      offShortReleaseGood K offShortReleaseGradientBound offShortReleaseLiveFloor V P
      offShortReleaseRelativeEta (offShortReleaseMAt B L) := by
    have hApos : 0<offDeepA := by norm_num [offDeepA]
    have hOldDecay := ((tendsto_rpow_neg_atTop (show 0<offDeepA/2 by linarith)).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)).const_mul 2
    rw [mul_zero] at hOldDecay
    filter_upwards [hOldDecay.eventually_le_const (show (0:ℝ)<1 by norm_num),off_short_release_actual_all_dial_depth,
      off_short_release_actual_all_stopped_local_width L base,off_short_release_actual_eta L,
      off_short_release_actual_gradient_bound,off_short_release_deep_guard_live_lower,
      off_short_release_actual_harmonic_grid,off_fresh_short_deep_gradient_parameters hv hv5,
      eventually_ge_atTop (12:ℕ)]
      with N hOldSmall hDepth hWidth hEta hGrad hLive hGrid hNums hN
    intro i hi h0
    let d := depth N i
    have hLo : offShortReleaseDepth L N i≤d := hDepthLower N i
    let D := offShortReadyBase N i
    let ζ := offShortReleaseStripe N i
    let S := degreeGateNormHorizon h0
    let q := degreeGateModelQ h0 1
    let X := (N:ℝ)^v
    let E := degreeGateCavityError h0 S (1000*X^3*ζ) ζ 2 X
    let ρ := 8*S/h0
    let δ := (1+6*ρ)*Real.exp E-1+ζ
    let η := offShortReleaseRelativeEta N i
    have hi' : i≤actualCut offDeepEta N := by
      have hLe := hi.le
      norm_num [lowerCommonSteps,sharedCutEta,offDeepEta] at hLe ⊢
      exact hLe
    have hHEq : sharedBFLD N i=h0 := by
      change sharedBFLD N i=wheelCutDensity N (lowerCommonM₀ N) i
      rw [lowerCommonM₀_matches_completeMass,wheel_completeMass_choose]
      rfl
    obtain ⟨hX,hSX,hh,hInv,hζ1,_,hNum⟩ := hNums i hi'
    rw [hHEq] at hh hInv hSX
    change 1≤X at hX
    change S≤X at hSX
    change 1/h0≤ζ at hInv
    change 3200*X^2*(1000*X^3*ζ)≤1 at hNum
    change 2*(N:ℝ)^(-(offDeepA/2))≤1 at hOldSmall
    rw [←neg_div] at hOldSmall
    have hh' : 0<h0 := by linarith
    have hS : 0<S := degree_gate_normal_horizon_pos h0 hh'
    have hq : 0≤q := Real.exp_nonneg _
    have hζ : 0≤ζ := (div_nonneg (by norm_num) hh'.le).trans hInv
    have hSmall : ζ*S≤1 := by
      have hX5 : X≤X^5 := by
        simpa only [pow_one] using pow_le_pow_right₀ hX (show 1≤5 by decide)
      have hScale : (3200000:ℝ)*(X^5*ζ)≤1 := by nlinarith only [hNum]
      calc
        _ ≤ ζ*X := mul_le_mul_of_nonneg_left hSX hζ
        _ = X*ζ := mul_comm _ _
        _ ≤ X^5*ζ := mul_le_mul_of_nonneg_right hX5 hζ
        _ ≤ 1 := by linarith only [hScale]
    have hA : 0<offDeepA := by norm_num [offDeepA]
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hδa : (N:ℝ)^(-offDeepA)≤1 := by
      simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_le hN1 (by linarith : -offDeepA≤0)
    -- The first-old cost uses the coarser live-row tolerance, still
    -- multiplied by the same logarithmic horizon.
    have hSmallOld : 2*(N:ℝ)^(-offDeepA)*S≤1 := by
      have hvA : v≤offDeepA/2 := by norm_num [v,offShortReleaseV,offDeepEta,offDeepA]
      have hDecay := Real.rpow_le_rpow_of_exponent_le hN1 (show v-offDeepA≤ -offDeepA/2 by linarith)
      have hh2 : 2*(N:ℝ)^(-offDeepA)*S≤2*(N:ℝ)^(-offDeepA/2) := by
        refine (mul_le_mul_of_nonneg_left hSX (by positivity)).trans ?_
        unfold X
        rw [mul_assoc,←Real.rpow_add (show 0<(N:ℝ) by linarith)]
        exact mul_le_mul_of_nonneg_left (by convert hDecay using 2; ring) (by norm_num)
      exact hh2.trans hOldSmall
    have hClock : 2*S=Real.log (1+2*h0) := by unfold S degreeGateNormHorizon; ring
    have hReady : offShortReadyDepth N i D := by
      have hD : ∃ j,offShortReadyDepth N i j := hDepth i hi.le
      unfold D offShortReadyBase
      rw [dite_eq_left hD]
      exact Classical.choose_spec hD
    have hLo' : D+J N i+2≤d := hLo
    have hFuel : J N i<d := by omega
    obtain ⟨hδ0,hδ1,hη0,hη1,hEtaU⟩ := hEta i hi.le
    rw [hHEq] at hδ0 hδ1 hEtaU
    have hGeom (G : Graph) (hg : offShortReleaseGood N i G) :
        G.toFinset⊆(physicalCompleteGraph N).toFinset ∧ ∀ f : CutEdge G,f.val.1≤f.val.2 := by
      have hs := hg.2.2.subset
      exact ⟨fun e he=>List.mem_toFinset.mpr (hs (List.mem_toFinset.mp he)),
        fun f=>(physicalCompleteGraph_labels N (hs (List.mem_toFinset.mp f.property))).1.le⟩
    have hRows G (hg : offShortReleaseGood N i G) :=
      off_short_release_actual_trunk_row hN i G hg
    obtain ⟨hTransport,hTail⟩ := off_short_release_actual_transport_and_tail N i d B L (J N i)
      base 0 h0 ζ v rfl hh hζ hSmall hClock hq (offShortReleaseGood N)
      (fun G hg=>(hGeom G hg).2) hRows (hWidth i hi.le d)
    refine ⟨by unfold offShortReleaseGradientBound bflSignedWeight; positivity,
      ?_,hS.le,hq,fun G hg=>⟨hg.1,(hGeom G hg).2⟩,
      (fun G hg e _=>by
        simpa only [K,abs_mul,hs,one_mul] using hGrad i G hg.1 base e),
      fun G hg=>hLive i G hg.1,hTransport,?_⟩
    · unfold offShortReleaseLiveFloor wheelCutMass
      have hiR : (i:ℝ)≤(lowerCommonSteps N:ℝ) := by exact_mod_cast hi.le
      have hm : 0<lowerCommonM₀ N-3*(i:ℝ) := by linarith [hGrid.1]
      exact div_pos (mul_pos hm hh') (by norm_num)
    · intro b hb
      let a := ENNReal.ofReal b
      have ha : a.toReal=b := ENNReal.toReal_ofReal hb.1
      let : Fact (a≤1) := ⟨by unfold a; simpa using ENNReal.ofReal_le_ofReal hb.2⟩
      have hFirst := off_short_release_actual_relative_moment N i d B L (J N i) base b
        h0 ζ η rfl hFuel (offShortReleaseGood N) hGeom hh hζ hSmall hClock hη0 hq
        hRows (hWidth i hi.le d) (fun G hg e τ hτ k hk l hl r hr=>?_ )
      · have hSecond := off_short_release_actual_relaxation_moment N i d B L (J N i)
          (offShortReleaseOldCap L N) base b h0 ζ rfl hFuel (offShortReleaseGood N)
          (fun _ hg=>hg.1) hGeom hh hζ hSmall hClock hq hδa hSmallOld
          (fun G _ a ha b hb p=>off_short_release_actual_old_cap N d L G base a b ha hb p)
          hRows (hWidth i hi.le d)
        have hMEq : (12*Real.exp 1)*offShortReleaseMAt B L N i*S=
          offShortReleaseRelaxationPrice B L N h0 ζ := by
          change (12*Real.exp 1)*(offShortReleaseRelaxationPrice B L N h0 ζ/(12*Real.exp 1*S))*S =
            offShortReleaseRelaxationPrice B L N h0 ζ
          have hPositive : 0 < 12*Real.exp 1*S := mul_pos (by positivity) hS
          rw [mul_comm (12*Real.exp 1),mul_assoc,div_mul_cancel₀ _ hPositive.ne']
        refine ⟨hFirst,?_,?_⟩
        · rw [hMEq]
          exact hSecond
        · exact hTail
      · have hk' := Finset.mem_range.mp hk
        have hLegal (z : DegreeGateHostMarkedObject)
            (hz : z∈offShortActualOrderedLengthCell N d k B L (J N i) l r G base τ e (hGeom G hg).2) :
            B≤k ∧ k+1+l+r≤J N i := by
          obtain ⟨hU,hL,hR⟩ := Finset.mem_filter.mp hz
          have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
            Finset.mem_filter.mpr ⟨(hGeom G hg).1 e.property,List.mem_toFinset.mp e.property⟩
          obtain ⟨_,_,_,hW,_,_⟩ := off_short_literal_ordered_union_read N d k B L (J N i) G base τ e
            (hGeom G hg).2 he z hU
          exact ⟨hW.1,by have := hW.2.2.2; omega⟩
        by_cases hK : k+1+l+r≤J N i
        · have he : e.val∈(physicalCompleteGraph N).toFinset.filter (fun e=>e∈G) :=
            Finset.mem_filter.mpr ⟨(hGeom G hg).1 e.property,List.mem_toFinset.mp e.property⟩
          have hRow := hReady G hg.2.2 hg.1
          rw [hHEq] at hRow
          rw [←ha]
          exact off_short_actual_ordered_cell_calibration N d D k B L (J N i) l r G base τ e
            (hGeom G hg).2 he a h0 δ (ρ+ζ) η hh' hδ0 hδ1 (by unfold ρ; positivity)
            (by omega)
            (by omega)
            (hEtaU _ (by unfold J at hK; omega)) hη1
            (fun τ j hj e Z hZ s hs=>(hRow j hj τ a).1 e Z hZ s hs)
            (fun τ j hj e t ht s hs=>(hRow j hj τ a).2 e t ht s hs)
        · have hEmpty : offShortActualOrderedLengthCell N d k B L (J N i) l r G base τ e (hGeom G hg).2=∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            exact fun z hz=>hK (hLegal z hz).2
          simp [hEmpty]
  exact off_short_actual_injective_retained_dial_price v hv B L base depth J (fun n i=>J n i+1)
    offShortReleaseGood K offShortReleaseGradientBound offShortReleaseLiveFloor V P
    offShortReleaseRelativeEta (offShortReleaseMAt B L) hStopped

/-- The literal retained short injective score in a fixed orientation.
One pre-rank depth lower bound works in both orientations. -/
theorem off_short_actual_fixed_injective_retained_oriented
    (B L : ℕ) (base : Offer) (depth : ℕ→ℕ→ℕ)
    (hDepthLower : ∀ N i,offShortReleaseDepth L N i≤depth N i)
    (s : ℝ) (hs : |s|=1) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (depth N i) G
          (offShortActualAllRootRoster N (depth N i) B L
            (offShortReleaseCutoff L N) G base)
          (fun e=>s*offShortReleaseActualGradient N base G e) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  exact off_short_native_retained_lower_tail offShortReleaseGood depth
    (fun N i G=>offShortActualAllRootRoster N (depth N i) B L (offShortReleaseCutoff L N) G base)
    (fun N _ G e=>s*offShortReleaseActualGradient N base G e) (offShortReleaseFixedPrice B L)
    (off_short_actual_fixed_injective_dial_price B L base depth hDepthLower s hs)
    (off_short_release_endpoint_fixed_hSum B L) off_short_release_actual_guard_failure ε hε


theorem off_short_actual_fixed_injective_retained_one_sided
    (B L : ℕ) (base : Offer) (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
        let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
        (1-b)*offNativeRetainedDialScore N (offShortReleaseDepth L N i) G
          (offShortActualAllRootRoster N (offShortReleaseDepth L N i) B L
            (offShortReleaseCutoff L N) G base)
          (offShortReleaseActualGradient N base G) b)
        < -(ε*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
  simpa only [one_mul] using off_short_actual_fixed_injective_retained_oriented B L base
    (offShortReleaseDepth L) (fun _ _=>le_rfl) 1 (by norm_num) ε hε

def offShortActualRetainedSignedPath (B L : ℕ) (base : Offer)
    (N : ℕ) (depth : ℕ→ℕ) (z : PrefixTrace (lowerCommonSteps N)) : ℝ :=
  ∑ i∈range (lowerCommonSteps N),∫ b in (0:ℝ)..1,
    let G := offTraceHostAt (lowerCommonSteps N) i (physicalCompleteGraph N) z
    (1-b)*offNativeRetainedDialScore N (depth i) G
      (offShortActualAllRootRoster N (depth i) B L (offShortReleaseCutoff L N) G base)
      (offShortReleaseActualGradient N base G) b

theorem off_short_actual_fixed_injective_retained_abs_tail
    (B L : ℕ) (base : Offer) (depth : ℕ→ℕ→ℕ)
    (hLo : ∀ N i,offShortReleaseDepth L N i≤depth N i)
    (ε : ℝ) (hε : 0<ε) :
    Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (ε*(N:ℝ)^(3/2:ℝ)≤|offShortActualRetainedSignedPath B L base N (depth N) z|)))
      atTop (𝓝 0) := by
  let F := fun N => offShortActualRetainedSignedPath B L base N (depth N)
  have hUpper : Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      ((ε/2)*(N:ℝ)^(3/2:ℝ)<F N z))) atTop (𝓝 0) := by
    have h := off_short_actual_fixed_injective_retained_oriented B L base depth hLo
      (-1) (by norm_num) (ε/2) (by positivity)
    simp only [neg_mul,one_mul,offNativeRetainedDialScore,Finset.sum_neg_distrib,mul_neg,
      neg_div,intervalIntegral.integral_neg,neg_lt_neg_iff] at h
    simpa [F,offShortActualRetainedSignedPath,offNativeRetainedDialScore] using h
  have hLower : Tendsto (fun N=>prob (independentOffPrefixLaw N) (fun z=>decide
      (F N z < -((ε/2)*(N:ℝ)^(3/2:ℝ))))) atTop (𝓝 0) := by
    simpa only [F,offShortActualRetainedSignedPath,one_mul] using
      off_short_actual_fixed_injective_retained_oriented B L base depth hLo
        1 (by norm_num) (ε/2) (by positivity)
  have hLim := hLower.add hUpper
  simp only [add_zero] at hLim
  refine squeeze_zero' (Eventually.of_forall (fun N=>?_)) ?_ hLim
  · unfold prob
    exact sum_nonneg (fun w hw=>mul_nonneg ((independentOffPrefixLaw N).weight_nonneg w hw)
      (by unfold bit; split <;> norm_num))
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    let t := (ε/2)*(N:ℝ)^(3/2:ℝ)
    refine (prob_mono_on (independentOffPrefixLaw N) _ (fun w=>decide (F N w < -t) ||
      decide (t < F N w)) ?_).trans (finite_prob_or_bound _ _ _)
    intro w _ hw
    have h := of_decide_eq_true hw
    have hT : t<ε*(N:ℝ)^(3/2:ℝ) := mul_lt_mul_of_pos_right (by linarith only [hε])
      (Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by omega)) _)
    have hRange : t < |F N w| := hT.trans_le h
    apply Bool.or_eq_true_iff.mpr
    by_cases hFw : 0≤F N w
    · exact Or.inr (decide_eq_true (by rwa [abs_of_nonneg hFw] at hRange))
    · exact Or.inl (decide_eq_true (by rw [abs_of_neg (lt_of_not_ge hFw)] at hRange; linarith only [hRange]))

#print axioms off_short_actual_fixed_injective_retained_abs_tail
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
