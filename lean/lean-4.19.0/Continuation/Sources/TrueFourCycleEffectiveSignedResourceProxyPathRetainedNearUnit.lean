module

public import TrueFourCycleEffectiveSignedResourceProxyPathBareLinkFromField
public import TrueFourCycleEffectiveRelativeCoreBanGrowth
public import TrueFourCycleEffectiveSignedResourceProxyTetraTimeBills
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory Matrix
open JSP960.BookPrivateCavity JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline
open JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.Catalog
open scoped Classical Topology BigOperators
open JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
noncomputable section

set_option maxHeartbeats 9500000 in
/-- All fixed-word retained positive amplitudes can use a single
near-unit κ on the same stopped private field. Multiplying up to
2L+1 factors for L=O(log² N) costs at most 2, not 2^L. -/
theorem effective_proxy_actual_retained_near_unit
    {a v c : ℝ} (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) (hc : 0≤c) :
    ∀ᶠ N : ℕ in atTop,∀ r : ℕ,∀ g,
      degreeGateStrongPrefix N r a (lowerCommonSteps N) g →
      let D := lowerCommonD N
      let os := suffixCatalog (physicalCompleteOffers N) g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      ∀ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) →
      ∃ κ : ℝ,1≤κ ∧
        (∀ e t,t∈Icc (0:ℝ) 1→Γ.survive (extendMap K) e t≤κ*effectiveProxySafeProfile D t) ∧
        ∀ (L : ℕ),(L:ℝ)≤c*(1+Real.log (N:ℝ))^2→κ^(2*L+1:ℕ)≤2 := by
  have hField := effective_native_phase_family_of_strong_prefix ha haε hv hvε
  have hNum := native_moving_stripe_uniform_small v 1000 (Real.log 2) 4
    (by norm_num) (Real.log_pos (by norm_num))
    (by norm_num; linarith only [hvε,show 0<canonicalBFLGamma by norm_num [canonicalBFLGamma,canonicalBFLM]])
  have hLog := effective_core_polylog_ban_admitted (v:=v) (c:=2*c+1) hv (by positivity)
  filter_upwards [hField,hNum,hLog,eventually_ge_atTop (12:ℕ)] with N hField hNum hLog hn
  intro r g hg D os Γ K hK
  let i := lowerCommonSteps N
  let ζ := nativeDegreeMovingStripe N i
  let X := (N:ℝ)^v
  let ε := 1000*X^3*ζ
  let κ := 1+ε
  let T := liveProposals (physicalCompleteOffers N) g
  have hDeq : D=sharedBFLD N i := by
    unfold D i
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  obtain ⟨hD₀,_,_,hζ,_⟩ := native_moving_stripe_pointwise N hn i le_rfl
  have hD : 0<D := hDeq.symm ▸ zero_lt_one.trans_le hD₀
  have hζ₀ : 0≤ζ := (show 0≤1/Real.sqrt (sharedBFLD N i) by positivity).trans hζ
  have hε : 0≤ε := by unfold ε;positivity
  have hκ : 1≤κ := by unfold κ;linarith
  have hMove (Q : Finset Offer) (hQ : Q=T) (hOk : ∀ q∈Q,Eligible g q) :
      let A := physicalCatalog g Q hOk
      ∃ τ : CutFace Q,
      ∃ M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace Q)),
      Tendsto (A.degreeGateParameterContinuousDepth τ) atTop (𝓝 M)∧
      ∀ e t,|effectiveCavityPhaseRatio A τ M D (degreeGateNormHorizon D) e t-1|≤ε := by
    subst Q
    intro A
    obtain ⟨τ,M,hM,_,hClose⟩ := hField r i g hg
    refine ⟨τ,M,hM,?_⟩
    simpa only [hDeq,ε,ζ,X] using hClose
  obtain ⟨τ,M,hM,hClose⟩ := hMove os.toFinset (by simp [os,T,suffixCatalog])
    (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
  refine ⟨κ,hκ,?_,?_⟩
  · intro e t ht
    obtain ⟨u,hu,rfl⟩ := effective_proxy_phase_surj hD ht
    rw [effective_proxy_safe_profile_phase hD hu.1,
      effective_proxy_operator_is_same_private_field Γ τ K hK M hM hD hu e]
    have H := (abs_le.mp (hClose e u)).2
    exact (mul_le_mul_of_nonneg_left (show _≤κ by unfold κ;linarith only [H]) (by positivity)).trans_eq
      (mul_comm _ _)
  · intro L hL
    have hN1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
    have hZ : 1≤(1+Real.log (N:ℝ))^2 := by
      have := Real.log_nonneg hN1
      nlinarith
    have hI : ((2*L+1:ℕ):ℝ)≤X := by
      push_cast
      exact (show 2*(L:ℝ)+1≤(2*c+1)*(1+Real.log (N:ℝ))^2 by linarith only [hL,hZ]).trans hLog
    have hS : ((2*L+1:ℕ):ℝ)*ε≤Real.log 2 := by
      refine (mul_le_mul_of_nonneg_right hI hε).trans ?_
      have H := hNum i le_rfl
      refine (show X*ε≤1000*X^4*(ζ+1/Real.sqrt (sharedBFLD N i)) from ?_).trans H
      unfold ε
      have z : 0≤1/Real.sqrt (sharedBFLD N i) := by positivity
      nlinarith only [mul_nonneg (show 0≤1000*X^4 by positivity) z]
    calc
      _ ≤ (Real.exp ε)^(2*L+1:ℕ) := pow_le_pow_left₀ (by linarith)
        (by unfold κ;simpa only [add_comm] using Real.add_one_le_exp ε) _
      _ = Real.exp (((2*L+1:ℕ):ℝ)*ε) := by rw [Real.exp_natCast_mul]
      _ ≤ _ := by rw [←Real.exp_log (by norm_num : 0<(2:ℝ))]; exact Real.exp_le_exp.mpr hS

#print axioms effective_proxy_actual_retained_near_unit
end
end JSP960.TrueFourCycle
