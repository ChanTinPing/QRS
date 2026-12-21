module

public import TrueFourCycleEffectiveSignedResourceProxyPathRetainedNearUnit
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeActiveFixedSignedError
public import TrueFourCycleEffectiveSignedResourceProxyPathNativeNeutralFixedSignedError
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedPhysicalLength
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedScale
public import TrueFourCycleEffectiveSignedResourceProxyPathActualBareFull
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

set_option maxHeartbeats 1200000 in
/-- Signed equal-time actual→unbanned replacement error, at the required
raw physical scales Q² (active) and Q (neutral). This is a difference
bound, not an absolute proof of the signed common-sector main term. -/
theorem effective_proxy_signed_actual_retained_error {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let all := physicalCompleteOffers n
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      ∀ hHost : NativeTerminalEndpoint n a all g,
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
      ∀ U∈Icc 0 (degreeGateNormHorizon D),
      let t := effectiveLinkPhysicalTime D U
      let P := (4*effectiveProxyNativeShortCoefficient+4)*(1+Real.log (n:ℝ))^4
      let X := P*(4*(1+(S₀:ℝ)*10^S₀))*(n:ℝ)^v*(n:ℝ)*D
      let hSort : ∀ e∈g.toFinset,e.1<e.2 :=
        fun e he=>hHost.canonical e (List.mem_toFinset.mp he)
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let ρA (j : Fin 2) (_ : T) (i : Fin 3) := effectiveProxyActualActiveOrientation i (decide (j.val=1))
      let ρC (_ : T) (i : Fin 3) := effectiveProxyActualNeutralOrientation i
      let q₀ := effectiveProxySafeProfile D t
      ∀ L∈effectiveProxyMixedRetainedLengths n,
      (∀ j : Fin 2,(∑ q : CutFace T,∑ i : Fin 3,
        |effectiveProxyActualActiveBranch n q.val i j h L t t-
          effectiveProxySignedChosenCommon g T hw D (L-2) hSort (ρA j) false law t t q i|)≤6*X*q₀^2) ∧
      ((∑ q : CutFace T,∑ i : Fin 3,|effectiveProxyActualNeutralBranch n q.val i h L t-
          effectiveProxySignedChosenCommon g T hw D (L-2) hSort ρC true law t t q i|)≤3*X*q₀) := by
  classical
  let c := effectiveProxyNativeShortCoefficient
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  filter_upwards [effective_proxy_native_active_fixed_signed_error ha haε hv hvε hc,
    effective_proxy_native_neutral_fixed_signed_error ha haε hv hvε hc,
    effective_proxy_actual_bare_full_bound ha hc,
    effective_proxy_actual_retained_near_unit ha haε hv hvε hc,
    effective_proxy_mixed_actual_phase_scale,effective_proxy_short_trim_scalar_eventually hc,
    native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hA hC hLong hBand hScale hTrim hNum hn
  intro r h g all hg hGood hHost T D os Γ J S₀ K hK hPrivate hOp hWheels law hlawInst hLaw U hU t P X hSort hw ρA ρC q₀ L hL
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
  let Z := 4*(1+(S₀:ℝ)*10^S₀)
  let R := D*Z
  let Q := (n:ℝ)^v*(n:ℝ)*D
  let C := κ*q₀
  have hZ : 1≤Z := by
    unfold Z
    nlinarith only [show 0≤(S₀:ℝ)*10^S₀ by positivity]
  have hR : 0≤R := mul_nonneg hD₀.le (zero_le_one.trans hZ)
  have hQ : 0≤Q := by unfold Q; positivity
  have hP : 0≤P := by unfold P; unfold c at hc; positivity
  have hC₀ : 0≤C := by
    unfold C
    unfold q₀ t
    rw [effective_proxy_safe_profile_phase hD₀ hU.1]
    positivity
  have hC₂ : C≤2*q₀ := by
    unfold C
    unfold q₀ t
    rw [effective_proxy_safe_profile_phase hD₀ hU.1]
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
  have hAmp :
      (((k+2+1:ℕ):ℝ)*(2*(U+U+U*U))+((k+2:ℕ):ℝ)*(2*min U U)+4*D⁻¹)≤P :=
    effective_proxy_mixed_word_scale hNR hD hc ⟨hU.1,(hScale U hU).1⟩
      ⟨hU.1,(hScale U hU).1⟩ (k+2) hLen
  let δ := 61481*((n:ℝ)^(-sharedCutEta/2)/Real.sqrt D)
  let Δ := 13*(2*((k+2:ℕ):ℝ)+5)*δ
  have hδ : 0≤δ := by unfold δ;positivity
  have hΔ : 0≤Δ := by unfold Δ;positivity
  have hQexp : q₀=Real.exp (-U) := effective_proxy_safe_profile_phase hD₀ hU.1
  have hQ₀ : 0≤q₀ := by rw [hQexp];positivity
  have hΔQ : Δ≤3*q₀ := by
    have T₀ := (hTrim (k+2) (by linarith only [hLen]) hD hU).2
    have T₁ : (n:ℝ)^(-sharedCutEta/4)≤1 := by
      rw [←Real.rpow_zero (n:ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hNR (by norm_num [sharedCutEta])
    have T₂ := mul_le_mul_of_nonneg_right (T₀.trans T₁) hQ₀
    have hExp : Real.exp U*q₀=1 := by rw [hQexp,←Real.exp_add,add_neg_cancel,Real.exp_zero]
    change (5*(2*((k+2:ℕ):ℝ)+5)*δ)*Real.exp U*q₀≤1*q₀ at T₂
    rw [mul_assoc,hExp,mul_one,one_mul] at T₂
    unfold Δ
    linarith only [T₂,hQ₀]
  have hXeq : P*(Z*Q)=X := by unfold Q Z X;ring
  have hX₀ : 0≤X := by rw [←hXeq];positivity
  have hFrame :
      (((k+2+1:ℕ):ℝ)*(2*(U+U+U*U))+((k+2:ℕ):ℝ)*(2*min U U)+4*D⁻¹)*
        (if k+2<S₀ then Q else (n:ℝ)*R)≤X := by
    rw [←hXeq]
    exact mul_le_mul hAmp hBoth hBoth₀ hP
  have hKsub : k+2-2=k := by omega
  simp only [hKsub]
  constructor
  · intro j
    let F := ∑ q : CutFace T,∑ i : Fin 3,
      |effectiveProxyActualActiveBranch n q.val i j h (k+2) t t-
        effectiveProxySignedChosenCommon g T hw D k hSort (ρA j) false law t t q i|
    have H := hAct law hLaw k h₃ hDepth' hLen hSort hBound j t t C ht ht hC₀
      (fun e=>hTail e t ht)
    have hB := effective_proxy_mixed_physical_length hD hU.1 hU.1 hκ n k S₀
      hPower ht ht law hTail hSort hBound hVertex F (C*Δ) R Q
      (mul_nonneg hC₀ hΔ) hR hShort hLong₂ H.1 H.2
    refine hB.trans ((mul_le_mul_of_nonneg_left hFrame (mul_nonneg hC₀ hΔ)).trans ?_)
    have HH := mul_le_mul_of_nonneg_right (mul_le_mul hC₂ hΔQ hΔ (by positivity)) hX₀
    exact HH.trans_eq (by ring)
  · let F := ∑ q : CutFace T,∑ i : Fin 3,
      |effectiveProxyActualNeutralBranch n q.val i h (k+2) t-
        effectiveProxySignedChosenCommon g T hw D k hSort ρC true law t t q i|
    have H := hNeu law hLaw k h₃ hDepth' hLen hSort hBound t ht
    have hB := effective_proxy_mixed_physical_length hD hU.1 hU.1 hκ n k S₀
      hPower ht ht law hTail hSort hBound hVertex F Δ R Q
      hΔ hR hShort hLong₂ H.1 H.2
    exact hB.trans ((mul_le_mul_of_nonneg_left hFrame hΔ).trans
      ((mul_le_mul_of_nonneg_right hΔQ hX₀).trans_eq (by ring)))

#print axioms effective_proxy_signed_actual_retained_error
end
end JSP960.TrueFourCycle
