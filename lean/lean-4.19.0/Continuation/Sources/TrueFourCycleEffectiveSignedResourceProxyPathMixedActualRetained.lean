module

public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActiveFixedMixed
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralFixedMixed
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedPhysicalLength
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedScale
public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareFull
public import TrueFourCycleEffectiveSignedResourceProxyPathRetainedNearUnit
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

/-- Mixed source, all retained lengths on one true accepted host.
The only extra finite-size event is the genuine bounded list of
short wheel counts. The unbanned link field and the two raw
root configurations share one K by uniqueness of the depth limit. -/
theorem effective_proxy_mixed_actual_retained {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let all := physicalCompleteOffers n
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      NativeTerminalEndpoint n a all g →
      let T := liveProposals all g
      let D := lowerCommonD n
      let os := suffixCatalog all g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ (J S₀ : ℕ) (K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ)),
        Tendsto Γ.depthMap atTop (𝓝 K) →
        EffectiveProxyPrivateData Γ (extendMap K) D →
        EffectiveProxyPhysicalOperatorPackage g D n J S₀ (effectiveProxyPrivateClampedRatio Γ K D) →
        (∀ k<S₀,effectiveCountOccupiedWheels n k g≤(n:ℝ)^v*(n:ℝ)*D^(k+3)) →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e t,t∈Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
      ∀ U∈Icc 0 (degreeGateNormHorizon D),∀ V∈Icc 0 (degreeGateNormHorizon D),
      let t := effectiveLinkPhysicalTime D U
      let s := effectiveLinkPhysicalTime D V
      let P := (4*effectiveProxyNativeShortCoefficient+4)*(1+Real.log (n:ℝ))^4
      let X := P*(4*(1+(S₀:ℝ)*10^S₀))*(n:ℝ)^v*(n:ℝ)*D
      ∀ L∈effectiveProxyMixedRetainedLengths n,
      (∀ j : Fin 2,(∑ q : CutFace T,∑ i : Fin 3,
        |effectiveProxyActualActiveBranch n q.val i j h L t s|)≤16*X*effectiveProxySafeProfile D s) ∧
      ((∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyActualNeutralBranch n q.val i h L s|)≤8*X) := by
  classical
  let c := effectiveProxyNativeShortCoefficient
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  filter_upwards [effective_proxy_native_active_fixed_mixed ha haε hv hvε hc,
    effective_proxy_native_neutral_fixed_mixed ha haε hv hvε hc,
    effective_proxy_actual_bare_full_bound ha hc,
    effective_proxy_actual_retained_near_unit ha haε hv hvε hc,
    effective_proxy_mixed_actual_phase_scale,native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hA hC hLong hBand hScale hNum hn
  intro r h g all hg hGood hHost T D os Γ J S₀ K hK hPrivate hOp hWheels law hlawInst hLaw U hU V hV t s P X L hL
  letI : ∀ e,IsProbabilityMeasure (law e) := hlawInst
  have hD : 1≤D := hNum.1
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hNR : (1:ℝ)≤n := by exact_mod_cast hn
  have hN₀ : 0<(n:ℝ) := zero_lt_one.trans_le hNR
  have hNV : (1:ℝ)≤(n:ℝ)^v := Real.one_le_rpow hNR hv.le
  obtain ⟨k,hkE,hk,hDepth,hLen⟩ := (effective_proxy_mixed_retained_size hn).2 L hL
  subst L
  have h₃ : 3≤k+2 := by omega
  have hDepth' : k+2≤2*nativeTerminalDepth n := by omega
  have hSort : ∀ e∈g.toFinset,e.1<e.2 :=
    fun e he=>hHost.canonical e (List.mem_toFinset.mp he)
  have hBound : ∀ e∈g.toFinset,e.2<n := hHost.bounded
  have hVertex : (Fintype.card (GraphVertex g):ℝ)≤n := by
    let f (u : GraphVertex g) : Fin n :=
      ⟨u.val,effective_physical_graph_vertex_bound n g u hSort hBound⟩
    have hi : Function.Injective f := fun _ _ h=>Subtype.ext (congrArg Fin.val h)
    exact_mod_cast (Fintype.card_le_of_injective f hi).trans_eq (Fintype.card_fin n)
  obtain ⟨K₁,hK₁,_,hAct⟩ := hA r h hg hGood hD
  obtain ⟨K₂,hK₂,_,hNeu⟩ := hC r h hg hGood hD
  have hk₁ := tendsto_nhds_unique hK₁ hK
  have hk₂ := tendsto_nhds_unique hK₂ hK
  subst K₁
  subst K₂
  obtain ⟨κ,hκ,hκQ,hκL⟩ := hBand r g hg K hK
  have hTail (e : CutEdge g) (w : ℝ) (hw : w∈Icc (0:ℝ) 1) :
      offLifetimeTail (law e) w≤κ*effectiveProxySafeProfile D w := by
    rw [hLaw e w hw]
    exact hκQ e w hw
  have hPower := hκL (k+2) (by linarith only [hLen])
  have hκ₂ : κ≤2 := by
    exact (by simpa only [pow_one] using (pow_le_pow_right₀ hκ
      (show (1:ℕ)≤2*(k+2)+1 by omega)) : κ≤κ^(2*(k+2)+1:ℕ)).trans hPower
  have ht := effective_proxy_phase_in_closed_unit hD₀ hU
  have hs := effective_proxy_phase_in_closed_unit hD₀ hV
  let Z := 4*(1+(S₀:ℝ)*10^S₀)
  let R := D*Z
  let Q := (n:ℝ)^v*(n:ℝ)*D
  let C := κ*effectiveProxySafeProfile D s
  have hZ : 1≤Z := by
    unfold Z
    nlinarith only [show 0≤(S₀:ℝ)*10^S₀ by positivity]
  have hR : 0≤R := mul_nonneg hD₀.le (zero_le_one.trans hZ)
  have hQ : 0≤Q := by unfold Q; positivity
  have hP : 0≤P := by unfold P; unfold c at hc; positivity
  have hC₀ : 0≤C := by
    unfold C s
    rw [effective_proxy_safe_profile_phase hD₀ hV.1]
    positivity
  have hC₂ : C≤2*effectiveProxySafeProfile D s := by
    unfold C s
    rw [effective_proxy_safe_profile_phase hD₀ hV.1]
    exact mul_le_mul_of_nonneg_right hκ₂ (by positivity)
  have hShort (hks : k+2<S₀) : effectiveCountOccupiedWheels n k g≤Q*D^(k+2) := by
    refine (hWheels k (by omega)).trans_eq ?_
    unfold Q
    rw [show k+3=(k+2)+1 by omega,pow_succ]
    ring
  have hLong₂ (hks : S₀≤k+2) (u : GraphVertex g) :
      (∑ x : effectivePhysicalSpoke g u,∑ z : Fin (k+2)→effectivePhysicalSpoke g u,
      (D*effectivePhysicalLink g u D ((Fin.cons (α:=fun _ : Fin (k+3)=>effectivePhysicalSpoke g u) x z) (Fin.last (k+2))) x)*
        effectiveProxyStaticWordWeight (effectivePhysicalLink g u D) x z)≤R :=
    (hLong g all (CutFace os.toFinset) Γ K J S₀ hD₀ hHost hPrivate hOp u (k+2) hks hLen).trans_eq
      (by unfold R Z;ring)
  have hBoth : (if k+2<S₀ then Q else (n:ℝ)*R)≤Z*Q := by
    split
    · exact le_mul_of_one_le_left hQ hZ
    · have H := mul_le_mul_of_nonneg_right hNV
        (mul_nonneg hN₀.le hR)
      unfold Q R at *
      nlinarith only [show (n:ℝ)*(D*Z)≤(n:ℝ)^v*((n:ℝ)*(D*Z)) by simpa only [one_mul] using H]
  have hBoth₀ : 0≤(if k+2<S₀ then Q else (n:ℝ)*R) := by split <;> positivity
  have hAmp (W : ℝ) (hW : W∈Icc (0:ℝ) (degreeGateNormHorizon D)) :
      (((k+2+1:ℕ):ℝ)*(2*(W+V+W*V))+((k+2:ℕ):ℝ)*(2*min W V)+4*D⁻¹)≤P :=
    effective_proxy_mixed_word_scale hNR hD hc ⟨hW.1,(hScale W hW).1⟩
      ⟨hV.1,(hScale V hV).1⟩ (k+2) hLen
  constructor
  · intro j
    let F := ∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyActualActiveBranch n q.val i j h (k+2) t s|
    have H := hAct law hLaw k h₃ hDepth' hLen hSort hBound j t s C ht hs hC₀
      (fun e=>hTail e s hs)
    have hB := effective_proxy_mixed_physical_length hD hU.1 hV.1 hκ n k S₀
      hPower ht hs law hTail hSort hBound hVertex F (8*C) R Q
      (by positivity) hR hShort hLong₂ H.1 H.2
    refine hB.trans ?_
    have hR₁ := mul_le_mul (hAmp U hU) hBoth hBoth₀ hP
    have hR₂ := mul_le_mul_of_nonneg_left hR₁ (show 0≤8*C by positivity)
    refine hR₂.trans ?_
    have hXeq : P*(Z*Q)=X := by unfold Q Z X;ring
    rw [hXeq]
    have hX₀ : 0≤X := by rw [←hXeq];positivity
    nlinarith only [mul_le_mul_of_nonneg_right hC₂ hX₀]
  · let F := ∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyActualNeutralBranch n q.val i h (k+2) s|
    have H := hNeu law hLaw k h₃ hDepth' hLen hSort hBound s hs
    have hB := effective_proxy_mixed_physical_length hD hV.1 hV.1 hκ n k S₀
      hPower hs hs law hTail hSort hBound hVertex F 8 R Q
      (by norm_num) hR hShort hLong₂ H.1 H.2
    refine hB.trans ?_
    have hR₁ := mul_le_mul (hAmp V hV) hBoth hBoth₀ hP
    have hR₂ := mul_le_mul_of_nonneg_left hR₁ (show (0:ℝ)≤8 by norm_num)
    exact hR₂.trans_eq (by unfold X Q Z;ring)

#print axioms effective_proxy_mixed_actual_retained
end
end JSP960.TrueFourCycle
