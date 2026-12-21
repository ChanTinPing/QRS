module

-- Source only. Jointly-open adjacent conditional numerator on the true prefix.
public import TrueFourCycleAdjacentOpenActualSignedKernel
public import TrueFourCycleAdjacentOpenActualPrivateContract
public import TrueFourCycleAdjacentOpenActualDegreeCorridor
public import TrueFourCycleAdjacentOpenActualContractionPowers
public import TrueFourCycleRawProxyAdjacentLocalWitness
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalActualSource
@[expose] public section

namespace JSP960.TrueFourCycle
open Filter Finset Set MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess
open JSP960.RemovalTerminalLaw JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.Catalog JSP960.TerminalDegreeAdaptive
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open JSP960.BookPrivateCavity.SameM JSP960.CodegreeMomentAssembly
open scoped Classical BigOperators Topology
noncomputable section
local instance (n : ℕ) : Fintype (AdjacentWedgeKey n) := by
  unfold AdjacentWedgeKey
  exact Fintype.ofFinite _

set_option maxHeartbeats 14000000 in
/-- The joined adjacent endpoint requires no whole-edge x→private L1.
It uses the actual C4 and gradient guards, literal local source (4),
forecast and raw-error gates on the same accepted prefix. -/
theorem eventually_native_adjacent_open_local_paid_close (r₀ : ℕ) :
    ∃ σ>0, ∀ᶠ n : ℕ in atTop,∀ r₁ : ℕ,∀ hist : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) hist
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) hist →
      degreeGateStrongPrefix n r₀ nativeC4CutA (lowerCommonSteps n) g →
      degreeGateStrongPrefix n r₁ nativeGradientA (lowerCommonSteps n) g →
      |nativePrefixMeanDensity n g-nativeDegreeScale n/(n:ℝ)|≤
        4*nativePrefixCenterRadius n*(nativeDegreeScale n/(n:ℝ)) →
      (∀ j : Fin 3↪Fin n,(tripleNeighbourFinset g j).card≤20) →
      nativeRawProxyErrorAmount n hist≤(n:ℝ)^(7/8:ℝ) →
      |cycleFold (nativeAdjacentOpenAllRim n g)|≤
        4*(nativeAdjacentGenuineTransferDebt n hist+61673*(n:ℝ)^((3/2:ℝ)-σ)) := by
  let v := nativeGradientV
  have hv : 0<v := by unfold v; norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  have hvη : v≤canonicalBFLGamma/10000 := by
    unfold v; norm_num [nativeGradientV,canonicalBFLGamma,canonicalBFLM]
  have ha := native_c4_cut_a_pos
  have haη : nativeC4CutA/4≤2*sharedCutEta := by
    have H := native_c4_cut_a_thin
    norm_num [sharedCutEta] at H ⊢
    linarith only [H]
  obtain ⟨C,hC,hMask⟩ := eventually_adjacent_open_actual_private_masked_contraction
  obtain ⟨σ,hσ,hPowers⟩ := eventually_adjacent_open_actual_contraction_powers C hC
  have hδ : 0<σ/2 := by positivity
  refine ⟨σ,hσ,?_⟩
  have hRho : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (div_pos terminalUniformDegreeExponent_pos (by norm_num))).comp
      tendsto_natCast_atTop_atTop
  have hRhoSmall := hRho.eventually (eventually_le_nhds (show (0:ℝ)<1/16 by norm_num))
  filter_upwards [eventually_adjacent_open_actual_signed_kernel ha haη hv hvη hδ 5,
    eventually_native_raw_proxy_adjacent_local_witness ha haη hv hvη,
    eventually_effective_proxy_actual_local_source_fixed_triple hv hvη r₀,
    eventually_adjacent_open_local_box_count_guard (a:=nativeC4CutA) hv hvη,
    eventually_adjacent_open_native_coarse_passive_rows,
    eventually_adjacent_open_actual_degree_corridor,eventually_canonical_native_C4_handoff,
    effective_proxy_cutoff_numbers hv hvη,hRhoSmall,hMask,hPowers,
    eventually_ge_atTop (12:ℕ)] with n hKer hWitness hLoc hBox hRows hDegree hHost hCut hRho hMask hPowers hn
  intro r₁ hist g hG₀ hg hg₁ hF hTriple hError
  let N := (n:ℝ)
  let D := lowerCommonD n
  let p := lowerCommonP n
  let Q := effectiveLinkPhysicalProfile D 1
  let c := nativePrefixMeanDensity n g
  let H := adjacentLocalLiveNbr (n:=n) g
  let T := physicalCompleteOffers n
  let os := suffixCatalog T g
  let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
  let Γ₀ := rawProxyRefCatalog n hist
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  have hDmax : 768≤D := hDval.symm ▸ (hCut (lowerCommonSteps n) le_rfl).1
  have hD : 0<D := by linarith only [hDmax]
  have hD₁ : 1≤D := by linarith only [hDmax]
  have hn₁ : 1≤N := by unfold N; exact_mod_cast (show 1≤n by omega)
  have hn₀ : 0<N := zero_lt_one.trans_le hn₁
  have hStep : nativeC4Strong n (lowerCommonSteps n) g := by
    simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) hist hG₀
  obtain ⟨hEnd,_⟩ := hHost g hStep.1.1.1 hStep.1.2 (native_c4_wheels_restrict hStep.1.1.2)
  let J := 3*Real.sqrt N*Real.sqrt D
  obtain ⟨hJ,hJ',hHd⟩ := hDegree r₀ nativeC4CutA g hg
  obtain ⟨K,K',hK,_hPr,hSupp,hDebt,hMass⟩ :=
    hKer r₀ hist hg hG₀ hEnd hTriple hHd
  obtain ⟨K₀,hK₀,hWit⟩ := hWitness r₀ hist hg
    (complete_accepted_geometry hg.1.1.1.2.1).1 hG₀ hError
  obtain ⟨L,hL,hL₁,hLdata⟩ := hLoc hist hG₀ hg
  have hLdata' : EffectiveProxyLocalSource Γ₀ D L (rawProxyRefΨ n hist) (rawProxyRefC n hist) := hLdata
  obtain ⟨x,hXdiff,hXQ,hMQ,hLocal⟩ := hWit L hL hL₁ hLdata'
  let m := fun e=>Γ.survive (extendMap K) e 1
  have hCommon := adjacent_raw_proxy_private_survival_eq_suffix hist K₀ K hK₀ hK
  have hSame (e : CutEdge g) : Γ₀.survive (extendMap K₀) e 1=m e :=
    congrFun (congrFun hCommon e) 1
  have hmQ (e : CutEdge g) : m e∈Set.Icc 0 (2*Q) := by
    rw [←hSame]
    exact hMQ e
  have hEq (e : CutEdge g) : |x e-m e|≤Q*D^(-(1/4):ℝ) := by
    rw [←hSame]
    exact hLocal e
  have hF' : |c-Real.sqrt (N/2)/N|≤4*nativePrefixCenterRadius n*(Real.sqrt (N/2)/N) := hF
  have hc := adjacent_open_forecast_safe_envelope hn₀
    ⟨by unfold nativePrefixCenterRadius;positivity,hRho⟩ hF'
  have hc₁ : c∈Set.Icc (0:ℝ) 1 := ⟨hc.1,hc.2.trans (by
    have hr : 1≤Real.sqrt N := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hn₁
    exact (div_le_one (Real.sqrt_pos.mpr hn₀)).mpr hr)⟩
  have hQ₂ : 2*Q≤1 := by
    unfold Q effectiveLinkPhysicalProfile
    rw [mul_one_div,div_le_one (Real.sqrt_pos.mpr (by positivity))]
    have hR : (2:ℝ)≤Real.sqrt (1+2*D*1) := by
      exact (show (2:ℝ)=Real.sqrt (2^2:ℝ) by rw [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]).le.trans
        (Real.sqrt_le_sqrt (by linarith only [hDmax]))
    exact hR
  have hxUnit (e : CutEdge g) : x e∈Set.Icc (0:ℝ) 1 := ⟨(hXQ e).1,(hXQ e).2.trans hQ₂⟩
  let X := adjacentLocalCentered (n:=n) g x c
  let B := adjacentLocalCentered (n:=n) g m c
  let δ := 14*D^(-(1/4):ℝ)
  have hBox' (w : AdjacentWedgeKey n) :
      (∑ d,|X w.c d*X d w.a-B w.c d*B d w.a|)≤δ :=
    hBox r₀ g hg c hc x m hXQ hmQ hEq w.c w.a w.property.2.2.symm
  have hZero (w : AdjacentWedgeKey n) (hEdge : edge w.a.val w.c.val∈g) : K' w=0 :=
    hSupp w (fun h=>h.2.2 (List.mem_toFinset.mpr hEdge))
  let G := C*nativePrefixCenterRadius n+10*p+96/D
  let M := ∑ w,|K' w|
  obtain ⟨hBabs,hEndMask⟩ := hMask r₁ g hg₁ K hK hF hTriple K' hZero
  have hδ₁ : δ≤14 := by
    have h := Real.rpow_le_rpow_of_exponent_le hD₁ (show -(1/4:ℝ)≤0 by norm_num)
    rw [Real.rpow_zero] at h
    exact (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ)≤14)).trans_eq (by ring)
  have hAbs (w : AdjacentWedgeKey n) : (∑ d,|X w.c d*X d w.a|)≤42 := by
    refine (sum_le_sum (fun d _=>?_) : (∑ d,|X w.c d*X d w.a|)≤
      ∑ d,(|X w.c d*X d w.a-B w.c d*B d w.a|+|B w.c d*B d w.a|)).trans ?_
    · have hh := abs_sub_le (X w.c d*X d w.a) (B w.c d*B d w.a) 0
      simpa only [sub_zero] using hh
    · rw [sum_add_distrib]
      exact (add_le_add ((hBox' w).trans hδ₁) (hBabs w)).trans_eq (by norm_num)
  let E := N^(1/1000+7/8:ℝ)
  let R := N^(1/100:ℝ)
  let A := ∑ w,|nativeAdjacentEffectiveByKey w hist-K' w|
  obtain ⟨hZeroK,hRow⟩ := hRows hist hG₀ hEnd hD
  have hRaw := adjacent_open_actual_paid_contract_with_local_box n hist hG₀ K' x m J R E
    42 δ (G*M) hc₁ hxUnit hXdiff hJ (by positivity) hHd hZeroK
      (fun rev u j _=>hRow rev u j) hAbs hBox' hEndMask
  have hNum := hPowers J R E A M hJ hJ' (by positivity) le_rfl (by positivity) le_rfl
    hDebt (sum_nonneg fun w _=>abs_nonneg _) hMass
  refine hRaw.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  simpa only [G,δ,A,M,D,p,add_assoc] using add_le_add (le_refl (nativeAdjacentGenuineTransferDebt n hist)) hNum

#print axioms eventually_native_adjacent_open_local_paid_close
end
end JSP960.TrueFourCycle
