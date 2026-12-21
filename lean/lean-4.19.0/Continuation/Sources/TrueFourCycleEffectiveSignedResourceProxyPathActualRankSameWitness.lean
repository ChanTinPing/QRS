module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualGlobalRank
public import TrueFourCycleEffectiveSignedResourceProxyAcceptL1SameWitness
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Finset Filter Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 9000000 in
/-- The actual mixed/signed fields supply the global forcing of the
same-witness accepted proxy. Only the literal local source is still an
input here: the conclusion does not use a second existential solver. -/
theorem effective_proxy_actual_rank_same_witness_from_local {v : ℝ} (hv : 0<v)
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
      let X := (n:ℝ)^v
      ∀ p : ℝ,0≤p→p≤X→EffectiveProxyLocalSource Γ D p Ξ.1 Ξ.2 →
      let U := effectiveProxyMixedSource Ξ.1
      let V := effectiveProxyNeutralSource Ξ.2
      let Ψ₀ := fun t e q=>Ξ.1 t t e q
      ∃ (K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ))
        (x : ℝ→EffectiveProxyState (CutEdge g) (CutFace T)),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        x 0=(fun _=>1,fun _ _=>0) ∧ ContinuousOn x (Icc 0 1) ∧
        (∀ t∈Set.Ioo (0:ℝ) 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
          (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right U V Ψ₀ Ξ.2 t (x t))) t) ∧
        (∀ t∈Icc (0:ℝ) 1,
          max ‖effectiveProxyNativeZ Γ (extendMap K) (x t) t‖
            ‖effectiveProxyNativeG Γ (extendMap K) (x t) t‖≤D^(-(1/4):ℝ)/2 ∧
          (∀ e,(x t).1 e∈Icc 0 (2*effectiveLinkPhysicalProfile D t)) ∧
          (∀ e q,effectiveProxyOrdinaryOmitted U V t (x t) e q∈
            Icc 0 (2*effectiveLinkPhysicalProfile D t)) ∧
          ∀ e q,1/2≤1-(x t).2 e q-V t e q) ∧
        ∀ t∈Icc (0:ℝ) 1,
          (∑ e,|(x t).1 e-Γ.survive (extendMap K) e t|)≤4455*(n:ℝ)^(1+4*v) := by
  classical
  have ha := native_c4_cut_a_pos
  have hThin : nativeC4CutA/4≤2*sharedCutEta := by
    have H := native_c4_cut_a_thin
    norm_num [sharedCutEta] at H ⊢
    linarith
  obtain ⟨W,hGate,hGlo⟩ := effective_proxy_actual_global_rank hv hvε
  refine ⟨W,hGate,?_⟩
  filter_upwards [hGlo,effective_proxy_accepted_l1_same_witness ha hThin hv hvε,
    native_terminal_integer_bounds,eventually_ge_atTop (1:ℕ)] with n hGlo hSolve hNum hn
  intro r ξ h g ht4 hGood hG hSafe T hw Γ D Ξ X p hp hpX hLoc U V Ψ₀
  obtain ⟨K,hK,hPriv,hGlob⟩ := hGlo r ξ ht4 hGood hG hSafe
  obtain ⟨K',hK',hUse⟩ := hSolve r (lowerCommonSteps n) g hG
  have heq : K'=K := tendsto_nhds_unique hK' hK
  subst K'
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  rw [←hDval] at hUse
  let P := (n:ℝ)^(1+2*v)
  let R := (n:ℝ)^(1+3*v)
  have hP : 0≤P := by unfold P; positivity
  have hR : 0≤R := by unfold R; positivity
  obtain ⟨x,hZero,hCont,hDer,hBox,hL₁⟩ :=
    hUse Ξ.1 Ξ.2 p (6*R) (4*P) (3*P) hp hpX
      (by positivity) (by positivity) (by positivity) hLoc hGlob
  refine ⟨K,x,hK,hPriv,hZero,hCont,hDer,hBox,?_⟩
  intro t ht
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
  have hDP : 1≤Real.sqrt D := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_le_sqrt hNum.1
  have hpP : p*P≤R := by
    refine (mul_le_mul_of_nonneg_right hpX hP).trans_eq ?_
    unfold X P R
    rw [←Real.rpow_add hn0]
    congr 1
    ring
  have hPR : P≤R :=
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hRoot : (3*P)/Real.sqrt D≤3*R := by
    apply ((div_le_iff₀ (zero_lt_one.trans_le hDP)).mpr ?_).trans
      (mul_le_mul_of_nonneg_left hPR (by norm_num : (0:ℝ)≤3))
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hDP (show 0≤3*P by positivity)
  have hL : 6*R+156*p*(4*P)+384*(3*P)/Real.sqrt D≤1782*R := by
    have hRoot' : 384*(3*P)/Real.sqrt D≤384*(3*R) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hRoot (by norm_num)
    nlinarith only [hpP,hRoot']
  calc
    _ ≤ (5/2)*X*(6*R+156*p*(4*P)+384*(3*P)/Real.sqrt D) := hL₁ t ht
    _ ≤ (5/2)*X*(1782*R) := mul_le_mul_of_nonneg_left hL (by unfold X;positivity)
    _ = 4455*(n:ℝ)^(1+4*v) := by
      have hPower : X*R=(n:ℝ)^(1+4*v) := by
        unfold X R
        rw [←Real.rpow_add hn0]
        congr 1
        ring
      calc
        _ = 4455*(X*R) := by ring
        _ = _ := by rw [hPower]

#print axioms effective_proxy_actual_rank_same_witness_from_local
end
end JSP960.TrueFourCycle
