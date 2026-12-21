module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRawSourcesRank
public import TrueFourCycleEffectiveSignedResourceProxyPathActualGlobalFromRawBounds
public import TrueFourCycleEffectiveSignedResourceProxyPathSignedRankCoefficients
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 9000000 in
/-- The actual global forcing fields at the fixed accepted cutoff. One
true-rank gate covers short occupied wheels, tetra and induced-chord
charges. The accepted strong prefix conditions remain explicit. -/
theorem effective_proxy_actual_global_rank {v : ℝ} (hv : 0<v)
    (hvε : v≤canonicalBFLGamma/10000) :
    ∃ W : ℕ,
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (fun r=>decide (effectiveProxySignedRankBad n W nativeC4CutA v r))) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ ξ : ActualRank (physicalCompleteOffers n),
      let h := t4ActualPrefixTrace n ξ
      let g := t4ActualPrefixHost n ξ
      traceGood (t4ActualGood n nativeC4CutA) 0 (physicalCompleteGraph n) h →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) g →
      ¬effectiveProxySignedRankBad n W nativeC4CutA v ξ →
      let T := liveProposals (physicalCompleteOffers n) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      let D := lowerCommonD n
      let Ξ := effectiveProxyLiteralCatalogueSources n h
      let P := (n:ℝ)^(1+2*v)
      let R := (n:ℝ)^(1+3*v)
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧
        EffectiveProxyPrivateData Γ (extendMap K) D ∧
        EffectiveProxyGlobalSource g T hw (extendMap K) D (6*R) (4*P) (3*P) Ξ.1 Ξ.2 := by
  classical
  let c := effectiveProxyNativeShortCoefficient
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  obtain ⟨s,W,hGate,hRaw⟩ := effective_proxy_actual_raw_sources_rank hv hvε
  refine ⟨max s W,hGate,?_⟩
  filter_upwards [hRaw,effective_proxy_mixed_rank_coefficients hv s hc,
    effective_proxy_signed_rank_coefficients hv s,
    eventually_effective_proxy_actual_global_from_raw_bounds,native_terminal_integer_bounds]
    with n hRaw hMixed hSigned hGlobal hNum
  intro r ξ h g ht4 hGood hG hSafe T hw Γ D Ξ P R
  have hD : 0<D := zero_lt_one.trans_le hNum.1
  obtain ⟨K,_law,hK,hPriv,_hLI,_hLC,_hLaw,hM,hS⟩ := hRaw r ξ ht4 hGood hG hSafe
  let os := suffixCatalog (physicalCompleteOffers n) g
  have hP : 0≤P := by unfold P; positivity
  have hAct (u : ℝ) (hu : u∈Icc 0 (degreeGateNormHorizon D))
      (w : ℝ) (hw' : w∈Icc (0:ℝ) (effectiveLinkPhysicalTime D u)) :
      (∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h (effectiveLinkPhysicalTime D u) w|)
        ≤P*D*effectiveProxySafeProfile D w := by
    have hw'' : w∈Set.Icc (0:ℝ) 1 := ⟨hw'.1,hw'.2.trans (effective_proxy_phase_in_closed_unit hD hu).2⟩
    have hp : 0≤effectiveProxySafeProfile D w := by
      obtain ⟨z,hz,rfl⟩ := effective_proxy_phase_surj hD hw''
      rw [effective_proxy_safe_profile_phase hD hz.1]
      positivity
    exact (hM u hu w hw').1.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hMixed.1 hD.le) hp)
  have hNeu (u : ℝ) (hu : u∈Icc 0 (degreeGateNormHorizon D))
      (w : ℝ) (hw' : w∈Icc (0:ℝ) (effectiveLinkPhysicalTime D u)) :
      (∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h w|)≤P*D :=
    (hM u hu w hw').2.trans (mul_le_mul_of_nonneg_right hMixed.2 hD.le)
  have hEqual (u : ℝ) (hu : u∈Icc 0 (degreeGateNormHorizon D)) :
      let t := effectiveLinkPhysicalTime D u
      ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeΨ n q.val i h t t|)≤R*D*(Real.exp (-u))^2) ∧
      ((∑ q : CutFace T,∑ i : Fin 3,|rawProxyNativeC n q.val i h t|)≤R*D*Real.exp (-u)) :=
    ⟨(hS u hu).1.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hSigned D hD).1 hD.le) (sq_nonneg _)),
      (hS u hu).2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hSigned D hD).2 hD.le) (Real.exp_nonneg _))⟩
  have hSwap (Q : Finset Offer) (hEq : Q=T) (hOk : ∀ q∈Q,Eligible g q) :
      let G := physicalCatalog g Q hOk
      ∀ Z : C(ClockWindow,(CutEdge g×CutFace Q)→ℝ),
        Tendsto G.depthMap atTop (𝓝 Z) →
        EffectiveProxyPrivateData G (extendMap Z) D →
      ∃ Z' : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 Z') ∧ EffectiveProxyPrivateData Γ (extendMap Z') D ∧
        EffectiveProxyGlobalSource g T hw (extendMap Z') D (6*R) (4*P) (3*P) Ξ.1 Ξ.2 := by
    subst Q
    intro G Z hZ hZp
    refine ⟨Z,hZ,hZp,?_⟩
    have hGlob := hGlobal h (extendMap Z) hD hZp hP hP hAct hNeu hEqual
    rwa [show 2*R+4*R=6*R by ring,show P+2*P=3*P by ring] at hGlob
  exact hSwap os.toFinset (by simp [os,T,suffixCatalog])
    (fun _ hq=>suffixCatalog_eligible _ _ _ hq) K hK hPriv

#print axioms effective_proxy_actual_global_rank
end
end JSP960.TrueFourCycle
