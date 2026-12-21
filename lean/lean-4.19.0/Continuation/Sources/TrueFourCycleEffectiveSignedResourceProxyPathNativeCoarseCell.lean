module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeCoarseRows
public import TrueFourCycleEffectiveSignedResourceProxyPathHomogeneousLife
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeConeReadout
@[expose] public section

namespace JSP960.TrueFourCycle
open Finset Set Filter MeasureTheory JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.PreparedCalibration JSP960.BookSingleSurvival.OffPathTiming
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 10500000 in
/-- Before any log² cutoff, dominate a literal effective native
cone by homogeneous positive probes. Every actual row loses at
most two *additional* named types after the seed has been removed.
Uniform scope is the whole q/4 effective roster, not just short
cones and not the true/ownership half-brace. -/
theorem effective_proxy_actual_cone_coarse_positive :
    ∀ᶠ n : ℕ in atTop,∀ (T : Offer) (L v : ℕ) (xs : Fin (L+1)↪ℕ)
      (roots : Fin 3→{e // e∈faceEdges T}) (t : Fin 3→ℝ)
      (h : PrefixTrace (lowerCommonSteps n)),
      let g := host (physicalCompleteGraph n) h
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h → Eligible g T →
      (OwnedMarkedCore.cone v L xs).valid T g (roots 0).val →
      4*L≤nativeTerminalDepth n →
      let T' := nativeConeCanonicalHorizons roots t v xs
      (∀ i,T' i∈Icc (0:ℝ) 1) →
      let D := lowerCommonD n
      0<D →
      let q := fun _ : EffectivePathLifeKey L=>effectiveProxyHomogeneousLife D
      let μ := fun _ : Fin L=>clockMeasure
      let C := (2:ℝ)^(Fintype.card (EffectivePathLifeKey L))
      |nativeConeCanonicalEffectiveCell n T v xs roots t h|≤
        2*effectiveProxySafeProfile D (T' 2)*
          (C*effectiveProxyPositiveMainBill μ q (T' 0) (T' 1)+
            C^2*effectiveProxyIndepOverlapBill μ q (T' 0) (T' 1)) := by
  filter_upwards [eventually_canonical_native_long_ordinary_cfg_is_actual,
    eventually_canonical_native_C4_handoff,
    eventually_native_core_port_coarse_tail native_c4_cut_a_pos native_c4_cut_a_thin 2]
    with n hCfg hHost hCoarse
  intro T L v xs roots t h g hGood hT hV hDepth T' hTimes D hD q μ C
  have hEnd : nativeC4Strong n (lowerCommonSteps n) g := by
    simpa only [zero_add] using native_c4_trace_endpoint (nativeC4Strong n) h hGood
  have hG : NativeTerminalEndpoint n nativeC4CutA (physicalCompleteOffers n) g :=
    (hHost _ hEnd.1.1.1 hEnd.1.2 (native_c4_wheels_restrict hEnd.1.1.2)).1
  obtain ⟨y,hy,hyTime⟩ := hCfg T L v xs T' h hV.1 hV.2.1 hG
    hV.2.2.2.1 hV.2.2.2.2.1
  let Q := nativeTerminalDepth n
  let l := Q/2-1
  let os := seedDisabledCatalog (physicalCompleteOffers n) g T
  let ban := nativeLongConeBan os (conePathCore v xs)
  let P (e : HostEdge g) := nativeEffectivePortLifeLaw (os:=os) (B:=2*Q) ban l e
  have hRows (e : CutEdge g) : (incidence (os.toFinset\(trimOffers os ban).toFinset) e.val).card≤2 :=
    effective_proxy_native_cone_local_ban_rows y hV.2.1 e.val
  have hProd (e : HostEdge g) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      offLifetimeTail (P e) s≤2*effectiveProxySafeProfile D s := by
    have h₁ : Q/2≤l+1 := by unfold l;omega
    have h₂ : l≤2*Q := by unfold l;omega
    have H := hCoarse (physicalCompleteOffers n) g hG T ban hRows (2*Q) l h₁ h₂ e s hs
    simpa only [P,D,effectiveProxySafeProfile,max_eq_right hs.1,effectiveLinkPhysicalProfile,
      benchmark,one_div] using H
  let ν (i : EffectivePathLifeKey L) := P (nativePathPort (NativeConeCfg.spoke y) (NativeConeCfg.rim y) i)
  let ρ := P y.e₂
  letI : IsProbabilityMeasure clockMeasure := clockMeasure_isProbability
  letI : ∀ i,IsProbabilityMeasure (μ i) := fun _=>by unfold μ;infer_instance
  letI : ∀ i,IsProbabilityMeasure (q i) := fun _=>by unfold q;infer_instance
  letI : ∀ i,IsProbabilityMeasure (ν i) := fun i=>native_effective_port_life_probability _ _ _
  letI : IsProbabilityMeasure ρ := native_effective_port_life_probability _ _ _
  have hM : ∀ᵐ w ∂Measure.pi μ,∀ j,w j∈Icc (0:ℝ) 1 :=
    (iid_clock_coordinates_unit (I:=Fin L)).mono (fun _ hw j=>Ioc_subset_Icc_self (hw j))
  have hν (i) (s) (hs : s∈Icc (0:ℝ) 1) :
      offLifetimeTail (ν i) s≤2*offLifetimeTail (q i) s := by
    rw [show offLifetimeTail (q i) s=effectiveProxySafeProfile D s from
      effective_proxy_homogeneous_life_tail hD s]
    exact hProd _ s hs
  have hc := effective_proxy_coarse_covariance_positive_dominance μ ν q
    (by norm_num : (1:ℝ)≤2) hν hM (hTimes 0) (hTimes 1)
  rw [effective_proxy_native_canonical_cone_readout n T v xs roots t h
    hGood hT hV hDepth y hy,hyTime]
  change |effectivePassiveConeMoment μ ν ρ (T' 0) (T' 1) (T' 2)|≤_
  have hI : (fun w : ℝ=>pathBoolWeight (decide (T' 2<w)))=
      (Ioi (T' 2)).indicator (fun _=>(1:ℝ)) := by
    funext w
    by_cases hw : T' 2<w <;> simp [pathBoolWeight,hw,Set.indicator]
  have hTail : (∫ w,pathBoolWeight (decide (T' 2<w)) ∂ρ)=offLifetimeTail ρ (T' 2) := by
    rw [hI,integral_indicator measurableSet_Ioi,integral_const]
    simp [offLifetimeTail,Measure.real]
  have hMoment : effectivePassiveConeMoment μ ν ρ (T' 0) (T' 1) (T' 2) =
      offLifetimeTail ρ (T' 2)*effectiveProxyPathCovariance μ ν (T' 0) (T' 1) := by
    unfold effectivePassiveConeMoment effectiveProxyPathCovariance
    rw [hTail]
    dsimp only
    rw [effective_finite_path_covariance_expansion (T' 0) (T' 1) μ ν]
  rw [hMoment]
  rw [abs_mul,abs_of_nonneg (effective_lifetime_tail_bounds ρ (T' 2)).1]
  exact mul_le_mul (hProd y.e₂ _ (hTimes 2)) hc (abs_nonneg _)
    ((effective_lifetime_tail_bounds ρ (T' 2)).1.trans (hProd y.e₂ _ (hTimes 2)))

#print axioms effective_proxy_actual_cone_coarse_positive
end
end JSP960.TrueFourCycle
