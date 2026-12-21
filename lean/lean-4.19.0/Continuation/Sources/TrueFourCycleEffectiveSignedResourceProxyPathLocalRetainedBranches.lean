module

public import TrueFourCycleEffectiveSignedResourceProxyPathLocalActiveSeed
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalNeutralSeed
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalRebasedSeedBill
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalNearUnitRows
public import TrueFourCycleEffectiveSignedResourceProxyPathMixedScale
public import BookPrivateCavitySameMStaticTrueDegreeGateTripleCut
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open Set Filter Finset MeasureTheory Matrix
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 9000000 in
/-- Both actual branch types have a per-seed D⁻² budget on each retained
length (the active branch additionally retains its later private tail).
The bound does not divide a global mixed roster estimate by its size. -/
theorem effective_proxy_native_retained_local_branches {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let all := physicalCompleteOffers n
      let T := liveProposals all g
      let D := lowerCommonD n
      let os := suffixCatalog all g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      degreeGateStrongPrefix n r a (lowerCommonSteps n) g →
      NativeTerminalEndpoint n a all g →
      ∀ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e t,t∈Set.Icc 0 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
      ∀ U∈Set.Icc 0 (degreeGateNormHorizon D),∀ V∈Set.Icc 0 (degreeGateNormHorizon D),
      ∀ L∈effectiveProxyMixedRetainedLengths n,
      let t := effectiveLinkPhysicalTime D U
      let s := effectiveLinkPhysicalTime D V
      let c := effectiveProxyNativeShortCoefficient
      let P := (4*c+4)*(1+Real.log (n:ℝ))^4
      ∀ (q : CutFace T) (i : Fin 3),
      (∀ j : Fin 2,|effectiveProxyActualActiveBranch n q.val i j h L t s|≤
        32*P*((r:ℝ)/D^2)*Real.exp (-V)) ∧
      |effectiveProxyActualNeutralBranch n q.val i h L s|≤16*P*((r:ℝ)/D^2) := by
  classical
  let c := effectiveProxyNativeShortCoefficient
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  have hγ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
  have hvγ : v<canonicalBFLGamma := by linarith
  filter_upwards [effective_proxy_native_active_fixed_seed ha haε hv hvε hc,
    effective_proxy_native_neutral_fixed_seed ha haε hv hvε hc,
    effective_proxy_local_retained_near_unit_rows hc hv hvγ,
    effective_proxy_actual_retained_near_unit ha haε hv hvε hc,
    effective_proxy_mixed_actual_phase_scale,native_terminal_integer_bounds,
    eventually_ge_atTop (12:ℕ)] with n hActive hNeutral hRow hBand hScale hNum hn
  intro r h g all T D os Γ hGood hg hHost K hK law hLI hLaw U hU V hV L hL t s c' P q i
  letI : ∀ e,IsProbabilityMeasure (law e) := hLI
  have hD : 1≤D := hNum.1
  have hD₀ : 0<D := zero_lt_one.trans_le hD
  have hDeq : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  have ht := effective_proxy_phase_in_closed_unit hD₀ hU
  have hs := effective_proxy_phase_in_closed_unit hD₀ hV
  have hn' : 1≤n := by omega
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn'
  obtain ⟨k,hEq,hk,hDepth,hSize⟩ := (effective_proxy_mixed_retained_size hn').2 L hL
  subst L
  have hShort : ((k+2:ℕ):ℝ)≤c*(1+Real.log (n:ℝ))^2 := by linarith only [hSize]
  have hKlt : (k:ℝ)≤c*(1+Real.log (n:ℝ))^2 := by push_cast at hSize; linarith only [hSize]
  have hL₀ : 3≤k+2 := by omega
  have hL₁ : k+2≤2*nativeTerminalDepth n := by omega
  let hSort : ∀ e∈g.toFinset,e.1<e.2 := fun e he=>hHost.canonical e (List.mem_toFinset.mp he)
  have hLate := degree_gate_early_cut_le_shared n hn
  obtain ⟨κ,hκ,hκQ,hκL⟩ := hBand r g hg K hK
  have hPower := hκL (k+2) hShort
  have hκ₂ : κ≤2 := by simpa only [Nat.mul_zero,zero_add,pow_one] using hκL 0 (by rw [Nat.cast_zero]; positivity)
  have hTail (e : CutEdge g) (z : ℝ) (hz : z∈Set.Icc (0:ℝ) 1) :
      offLifetimeTail (law e) z≤κ*effectiveProxySafeProfile D z := by
    rw [hLaw e z hz]
    exact hκQ e z hz
  have hCtail (e : CutEdge g) : offLifetimeTail (law e) s≤2*Real.exp (-V) := by
    refine (hTail e s hs).trans ?_
    change κ*effectiveProxySafeProfile D (effectiveLinkPhysicalTime D V)≤_
    rw [effective_proxy_safe_profile_phase hD₀ hV.1]
    exact mul_le_mul_of_nonneg_right hκ₂ (Real.exp_nonneg _)
  obtain ⟨K₁,hK₁,_hPr₁,hAct⟩ := hActive r h hg hGood hD
  obtain ⟨K₂,hK₂,_hPr₂,hNeu⟩ := hNeutral r h hg hGood hD
  have hK₁' := tendsto_nhds_unique hK₁ hK
  have hK₂' := tendsto_nhds_unique hK₂ hK
  subst K₁
  subst K₂
  have hOrdinary (u : GraphVertex g) (x y : effectivePhysicalSpoke g u)
      (Z W : ℝ) (hZ : Z∈Set.Icc 0 (degreeGateNormHorizon D))
      (hW : W∈Set.Icc 0 (degreeGateNormHorizon D)) :
      let μ := fun _ : Fin (k+2)=>clockMeasure
      let I := EffectiveProxyOccupiedWordFibre (D:=D) k u x y hSort
      let F (w : I) := effectiveLabelPathLifetimes w.val (fun e=>law e.val) (effectiveProxyFullRimLaw g u law)
      (∑ w : I,(effectiveProxyPositiveMainBill μ (F w)
        (effectiveLinkPhysicalTime D Z) (effectiveLinkPhysicalTime D W)+
        effectiveProxyIndepOverlapBill μ (F w)
        (effectiveLinkPhysicalTime D Z) (effectiveLinkPhysicalTime D W)))≤2*P*((r:ℝ)/D^2) := by
    intro μ I F
    have H := effective_proxy_local_occupied_positive (k:=k) hn hLate hg u x y hSort
      hZ.1 hW.1 hκ hPower
    rw [←hDeq] at H
    have H' := H hD (effective_proxy_phase_in_closed_unit hD₀ hZ)
      (effective_proxy_phase_in_closed_unit hD₀ hW) law hTail
    have hPoly := effective_proxy_mixed_word_scale hn1 hD hc
      ⟨hZ.1,(hScale Z hZ).1⟩ ⟨hW.1,(hScale W hW).1⟩ (k+2) hSize
    have hR := hRow k hKlt
    have hStripe : 0 ≤ nativeDegreeMovingStripe n (lowerCommonSteps n) :=
      le_trans (by positivity) (native_moving_stripe_pointwise n hn _ le_rfl).2.2.2.1
    have hPoly' : _ ≤ P := hPoly
    have hP : 0 ≤ P := by unfold P c'; unfold c at hc; positivity
    refine le_trans ?_ (H'.trans ((mul_le_mul_of_nonneg_right
      (mul_le_mul hPoly' hR (by positivity) hP) (by positivity)).trans_eq ?_))
    · exact sum_le_sum fun _ _ => le_abs_self _
    · rw [mul_comm P]
  constructor
  · intro j
    obtain ⟨u,x,y,H⟩ := hAct law hLaw k hL₀ hL₁ hSize hSort hHost.bounded
      j t s (2*Real.exp (-V)) ht hs (by positivity) hCtail q i
    exact H.trans ((mul_le_mul_of_nonneg_left (hOrdinary u x y U V hU hV)
      (by positivity : 0≤8*(2*Real.exp (-V)))).trans_eq (by ring))
  · obtain ⟨u,x,y,H⟩ := hNeu law hLaw k hL₀ hL₁ hSize hSort hHost.bounded s hs q i
    exact H.trans ((mul_le_mul_of_nonneg_left (hOrdinary u x y V V hV hV)
      (by norm_num : (0:ℝ)≤8)).trans_eq (by ring))

#print axioms effective_proxy_native_retained_local_branches
end
end JSP960.TrueFourCycle
