module

public import TrueFourCycleEffectiveSignedResourceProxyPathMixedActualRetained
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedSlotRemainder
public import TrueFourCycleEffectiveSignedResourceProxyTetraAllNativeSlots
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 750000 in
/-- Mixed absolute source on the literal accepted host. Its coefficients
are in the physical units needed by the Volterra normalization:
A·D·Q(s) for the active source and B·D for the neutral source. No
bound on a true original distinguished marginal is used here.
The short-wheel and tetra stop guards are separate from the same-field
proof and are supplied by actual stopped spread. -/
theorem effective_proxy_mixed_actual_whole {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let all := physicalCompleteOffers n
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      NativeTerminalEndpoint n a all g →
      NativeTerminalEndpoint n nativeC4CutA all g →
      let T := liveProposals all g
      let D := lowerCommonD n
      let os := suffixCatalog all g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (J S₀ : ℕ) (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
        EffectiveProxyPhysicalOperatorPackage g D n J S₀ (effectiveProxyPrivateClampedRatio Γ K D) →
        (∀ k<S₀,effectiveCountOccupiedWheels n k g≤(n:ℝ)^v*(n:ℝ)*D^(k+3)) →
        ((effectiveProxyTetraOccupiedTuples n T g).card:ℝ)≤(n:ℝ)^v*(n:ℝ)*D^3 →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
      ∀ U∈Icc 0 (degreeGateNormHorizon D),∀ s∈Icc (0:ℝ) (effectiveLinkPhysicalTime D U),
      let t := effectiveLinkPhysicalTime D U
      let c := effectiveProxyNativeShortCoefficient
      let W := c*(1+Real.log (n:ℝ))^2
      let P := (4*c+4)*(1+Real.log (n:ℝ))^4
      let Z := 4*(1+(S₀:ℝ)*10^S₀)
      let A := (32*W*P*Z+5376)*(n:ℝ)^v*n+3
      let B := (8*W*P*Z+1536)*(n:ℝ)^v*n+3
      ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t s|)≤
        A*D*effectiveProxySafeProfile D s) ∧
      ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h s|)≤B*D) := by
  classical
  filter_upwards [effective_proxy_mixed_actual_retained ha haε hv hvε,
    effective_proxy_mixed_slot_remainder 1,effective_proxy_tetra_actual_all_slots,
    effective_proxy_mixed_actual_phase_scale,native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hKeep hSum hTet hPhase hNum hn
  intro r h g all hG hGood hHost hHost₄ T D os Γ J S₀ K hK hPr hOp hWheel hK₄ law hInst hLaw U hU s hs t c W P Z A B
  letI : ∀ e,IsProbabilityMeasure (law e) := hInst
  have hD : 1≤D := hNum.1
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hNR : (1:ℝ)≤n := by exact_mod_cast hn
  have hNV : 0≤(n:ℝ)^v := by positivity
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  have hW : 0≤W := by unfold W; positivity
  have hP : 0≤P := by unfold P; positivity
  have hZ : 0≤Z := by unfold Z; positivity
  have ht : t∈Icc (0:ℝ) 1 := effective_proxy_phase_in_closed_unit hD₀ hU
  have hs₀ : s∈Icc (0:ℝ) 1 := ⟨hs.1,hs.2.trans ht.2⟩
  obtain ⟨V,hV,hEq⟩:=effective_proxy_phase_surj hD₀ hs₀
  have hVU : V≤U := by
    have hLe : effectiveLinkPhysicalTime D V≤effectiveLinkPhysicalTime D U := by
      rw [hEq]
      exact hs.2
    unfold effectiveLinkPhysicalTime at hLe
    have H := (div_le_div_iff_of_pos_right (show 0<2*D by positivity)).mp hLe
    exact (by linarith only [Real.exp_le_exp.mp (by linarith only [H] :
      Real.exp (2*V)≤Real.exp (2*U))])
  have hSQ : effectiveProxySafeProfile D s=Real.exp (-V) := by
    rw [←hEq,effective_proxy_safe_profile_phase hD₀ hV.1]
  have hS₀ : 0≤effectiveProxySafeProfile D s := by rw [hSQ];positivity
  have hSQ₁ : (effectiveProxySafeProfile D s)^2≤effectiveProxySafeProfile D s := by
    rw [hSQ]
    have H := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV.1)
    simpa only [pow_two,one_mul] using mul_le_mul_of_nonneg_right H (Real.exp_nonneg (-V))
  have hAdmiss (q : Offer) (hq : q∈T) : q.c<n := by
    have hElig : Eligible g q := (mem_filter.mp hq).2
    exact hHost₄.bounded (q.b,q.c) (List.mem_toFinset.mpr ((eligible_iff_edges.mp hElig) (q.b,q.c) (by simp [Offer.edges])))
  let r₁ (q : CutFace T) (i : Fin 3) := nativeGateRootOrder q.val (nativePhysicalRoleSwap i)
  let r₂ (q : CutFace T) (i : Fin 3) := r₁ q i∘nativeNeutralRootPerm
  let hr₁ (q : CutFace T) (i : Fin 3) := native_gate_root_order_injective q.val (nativePhysicalRoleSwap i)
  let hr₂ (q : CutFace T) (i : Fin 3) := (hr₁ q i).comp nativeNeutralRootPerm.injective
  have hT := hTet h hHost₄ hAdmiss hD₀ _ hNV hK₄ r₁ r₂ hr₁ hr₂ hU.1 hV.1 hVU rfl hEq.symm ht hs₀
  let X := P*Z*(n:ℝ)^v*n*D
  have hX : 0≤X := by unfold X;positivity
  have hKA (j : Fin 2) (L : ℕ) (hL : L∈effectiveProxyMixedRetainedLengths n) :=
    (hKeep r h hG hGood hHost J S₀ K hK hPr hOp hWheel law hLaw U hU V hV L hL).1 j
  have hKC (L : ℕ) (hL : L∈effectiveProxyMixedRetainedLengths n) :=
    (hKeep r h hG hGood hHost J S₀ K hK hPr hOp hWheel law hLaw U hU V hV L hL).2
  have hTA :
      (∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyMixedActiveTetra n q.val i h t s|)≤
        (5376*(n:ℝ)^v*n*D)*effectiveProxySafeProfile D s := by
    rw [hSQ] at hSQ₁
    have HH := hT.1.trans (mul_le_mul_of_nonneg_left hSQ₁ (by positivity))
    rw [hSQ]
    simp only [effectiveProxyMixedActiveTetra,←Fin.sum_univ_eq_sum_range,r₁,hr₁] at HH ⊢
    exact HH
  have hTC :
      (∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyMixedNeutralTetra n q.val i h s|)≤
        1536*(n:ℝ)^v*n*D := by
    have H := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hV.1)
    have HH := hT.2.trans (by simpa only [mul_one] using
      mul_le_mul_of_nonneg_left H (show 0≤1536*(n:ℝ)^v*n*D by positivity))
    simpa only [effectiveProxyMixedNeutralTetra,←Fin.sum_univ_eq_sum_range,r₂,r₁,hr₂,hr₁] using HH
  have h' := hSum h hGood t s ht hs₀
    (16*X*effectiveProxySafeProfile D s) (8*X) _ _
    (fun j L hL=>by rw [←hEq]; exact hKA j L hL) (fun L hL=>by rw [←hEq]; exact hKC L hL) hTA hTC
  have hCard : ((effectiveProxyMixedRetainedLengths n).card:ℝ)≤W :=
    (effective_proxy_mixed_retained_size hn).1
  have hInv : (n:ℝ)^(-1:ℝ)≤effectiveProxySafeProfile D s := by
    rw [Real.rpow_neg (by positivity : 0≤(n:ℝ)),Real.rpow_one,hSQ]
    exact (hPhase V hV).2
  have hInv' : (n:ℝ)^(-1:ℝ)≤1 := by
    rw [Real.rpow_neg (by positivity : 0≤(n:ℝ)),Real.rpow_one]
    exact inv_le_one_of_one_le₀ hNR
  constructor
  · refine h'.1.trans ?_
    have H := mul_le_mul_of_nonneg_right hCard
      (show 0≤32*X*effectiveProxySafeProfile D s by positivity)
    have HH := mul_le_mul_of_nonneg_right hD hS₀
    unfold A
    unfold X at H ⊢
    linarith only [H,HH,hInv]
  · refine h'.2.trans ?_
    have H := mul_le_mul_of_nonneg_right hCard (show 0≤8*X by positivity)
    unfold B
    unfold X at H ⊢
    linarith only [H,hD,hInv']

#print axioms effective_proxy_mixed_actual_whole
end
end JSP960.TrueFourCycle
