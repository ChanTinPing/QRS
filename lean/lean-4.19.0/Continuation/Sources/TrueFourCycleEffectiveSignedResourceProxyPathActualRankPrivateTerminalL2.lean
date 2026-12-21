module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualRankPrivateTerminalL1
public import TrueFourCycleEffectiveSignedResourceProxyPathActualSquareLedger
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Matrix MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 9000000 in
/-- Same accepted safe witness on both sides of the triangle inequality:
original conditional terminal rates to that x, then x to the same
canonical analytic K. The native raw-history gate is still explicit. -/
theorem effective_proxy_actual_rank_private_terminal_l2 {v : ℝ}
    (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) (r : ℕ) :
    ∃ W : ℕ,
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (fun r=>decide (effectiveProxySignedRankBad n W nativeC4CutA v r))) atTop (𝓝 0) ∧
    ∀ᶠ n : ℕ in atTop,∀ ξ : ActualRank (physicalCompleteOffers n),
      let h := t4ActualPrefixTrace n ξ
      let g := t4ActualPrefixHost n ξ
      traceGood (t4ActualGood n nativeC4CutA) 0 (physicalCompleteGraph n) h →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) g →
      ¬effectiveProxySignedRankBad n W nativeC4CutA v ξ →
      nativeRawProxyErrorAmount n h≤(n:ℝ)^(7/8:ℝ) →
      let Γ := rawProxyRefCatalog n h
      let D := lowerCommonD n
      ∃ K : C(ClockWindow,(RawProxyEdge n h×RawProxyFace n h)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧ EffectiveProxyPrivateData Γ (extendMap K) D ∧
        ((∑ e : RawProxyEdge n h,
          |mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
            (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) -
            Γ.survive (extendMap K) e 1|)≤(n:ℝ)^(1/1000+7/8:ℝ)+4455*(n:ℝ)^(1+4*v)) ∧
        (∑ e : RawProxyEdge n h,
          (mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
            (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) -
            Γ.survive (extendMap K) e 1)^2)≤
          6*(n:ℝ)^(1/1000+7/8:ℝ)+
          8910*effectiveLinkPhysicalProfile D 1*D^(-(1/4):ℝ)*(n:ℝ)^(1+4*v) := by
  classical
  have ha := native_c4_cut_a_pos
  have hThin : nativeC4CutA/4≤2*sharedCutEta := by
    have H := native_c4_cut_a_thin
    norm_num [sharedCutEta] at H ⊢
    linarith
  obtain ⟨W,hGate,hWin⟩ := effective_proxy_actual_rank_same_witness hv hvε r
  refine ⟨W,hGate,?_⟩
  filter_upwards [hWin,eventually_effective_proxy_actual_local_source_fixed_triple hv hvε r,
    eventually_native_raw_proxy_rank_reference_endpoint,effective_proxy_cutoff_numbers hv hvε,
    effective_core_physical_numbers hv hvε,effective_core_physical_inputs ha hThin hv hvε]
    with n hWin hLoc hRaw hCut hNum hRows
  intro ξ h g ht4 hGood hg hSafe hRawGood Γ D
  have hSrc := effective_proxy_literal_sources_are_raw_reference n h
  obtain ⟨K,x,hK,hPr,hZero,hCont,hDer,hBox,hL₁⟩ := hWin ξ ht4 hGood hg hSafe
  rw [hSrc.1,hSrc.2] at hDer hBox
  have hWindow : RawProxyNativeWindow n h D x :=
    native_raw_proxy_window_of_same_effective n h D x hZero hCont hDer
      (fun t ht=> (hBox t ht).2.1) (fun t ht=>(hBox t ht).2.2.1)
      (fun t ht=>(hBox t ht).2.2.2)
  have hDval : D=sharedBFLD n (lowerCommonSteps n) := by
    unfold D
    rw [lowerCommonD_matches_wheelDensity,wheel_completeMass_choose]
    rfl
  have hD : 768≤D := hDval.symm ▸ (hCut (lowerCommonSteps n) le_rfl).1
  obtain ⟨p,hp,hpX,hP⟩ := hLoc h hGood hg
  rw [hSrc.1,hSrc.2] at hP
  obtain ⟨hD₀,hX,_,_,_,hSmall,_,_⟩ := hNum (lowerCommonSteps n) le_rfl
  rw [←hDval] at hD₀ hSmall
  have hpD : p≤D := by
    have hPow : (n:ℝ)^v≤((n:ℝ)^v)^5 := by
      simpa only [pow_one] using pow_le_pow_right₀ hX (by decide : (1:ℕ)≤5)
    have H := (div_le_iff₀ hD₀).mp hSmall
    linarith only [hpX,hPow,H,hD₀.le]
  have hC (t : ℝ) (ht : t∈Icc (0:ℝ) 1) (e : RawProxyEdge n h) (j : RawProxyFace n h) :
      |rawProxyRefC n h t e j|≤D⁻¹ := by
    refine (hP.cCap t ht e j).trans ?_
    calc
      _ ≤ D/D^2 := div_le_div_of_nonneg_right hpD (sq_nonneg _)
      _ = _ := by field_simp [hD₀.ne']; ring
  obtain ⟨hLive,_,_⟩ := hRows r (lowerCommonSteps n) g hg
  have hR (e : RawProxyEdge n h) : rawProxyWeightedRow (rawProxyRefIncidence n h)
      (fun _=>1) e≤2*D := by
    have hC : rawProxySlotRow (rawProxyRefIncidence n h) (fun _ _=>(1:ℝ)) e =
        (∑ j∈Γ.offers e,(1:ℝ)) :=
      raw_proxy_physical_catalog_row (rawProxyHost n h) (rawProxyFaces n h)
        (raw_proxy_faces_eligible n h) e (fun _ _=>1)
    have hRw : rawProxyWeightedRow (rawProxyRefIncidence n h) (fun _=>1) e=
        rawProxySlotRow (rawProxyRefIncidence n h) (fun _ _=>(1:ℝ)) e := rfl
    rw [hRw,hC]
    have H : ((Γ.offers e).card:ℝ)≤2*sharedBFLD n (lowerCommonSteps n) := hLive e
    simpa only [←hDval,sum_const,nsmul_eq_mul,mul_one] using H
  have hNodup : (rawProxyHost n h).Nodup := (complete_accepted_geometry hg.1.1.1.2.1).1
  have hTruth := hRaw.2 h x (by linarith only [hD]) hNodup hGood hWindow hR hC hRawGood
  have hAt := hL₁ 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨K,hK,hPr,?_,?_⟩
  · calc
      _ ≤ (∑ e : RawProxyEdge n h,
            |mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
              (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) -
              (x 1).1 e|)+(∑ e : RawProxyEdge n h,|(x 1).1 e-Γ.survive (extendMap K) e 1|) := by
        rw [←sum_add_distrib]
        exact sum_le_sum fun _ _=>abs_sub_le _ _ _
      _ ≤ _ := add_le_add hTruth hAt

  · let F := suffixLaw (physicalCompleteOffers n) (rawProxyHost n h)
    let p (e : RawProxyEdge n h) := mean F
      (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w))
    let m := fun e=>Γ.survive (extendMap K) e 1
    let Q := effectiveLinkPhysicalProfile D 1
    let ρ := D^(-(1/4):ℝ)
    have hQ : Q∈Icc (0:ℝ) 1 := by
      unfold Q effectiveLinkPhysicalProfile
      have hS : 1≤Real.sqrt (1+2*D*1) := by
        conv_lhs => rw [←Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by nlinarith only [hD₀.le])
      exact ⟨by positivity, by linarith only [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hS]⟩
    have hOne : (1:ℝ)∈Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
    have hP (e : RawProxyEdge n h) : p e∈Icc (0:ℝ) 1 := by
      unfold p mean
      constructor
      · exact sum_nonneg fun w hw=>mul_nonneg (F.weight_nonneg w hw)
          (by dsimp only [pind]; split <;> norm_num)
      · calc
          _ ≤ ∑ w∈F.outcomes,F.weight w := sum_le_sum fun w hw=>by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (show pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)≤1
                from by dsimp only [pind]; split <;> norm_num) (F.weight_nonneg w hw)
          _ = _ := F.total
    have hr (e : RawProxyEdge n h) : |p e-(x 1).1 e|≤3 := by
      rw [abs_le]
      have H := (hBox 1 hOne).2.1 e
      change (x 1).1 e∈Set.Icc (0:ℝ) (2*Q) at H
      exact ⟨by linarith only [(hP e).1,H.2,hQ.2],by linarith only [(hP e).2,H.1]⟩
    have hM (e : RawProxyEdge n h) : 0 < m e ∧ m e≤2*Q := by
      obtain ⟨u,hu,ht⟩:=effective_proxy_phase_surj hD₀ hOne
      have H := hPr.bounds u hu e
      have hS := effective_link_physical_profile_time D u hD₀
      rw [ht] at hS H
      exact ⟨(div_pos (Real.exp_pos _) (by norm_num)).trans_le H.1,
        H.2.1.trans (by unfold Q; rw [hS]; nlinarith only [Real.exp_pos (-u)])⟩
    have hrho : 0≤ρ := by unfold ρ; positivity
    have hin := effective_proxy_safe_terminal_absolute Γ (extendMap K) (x 1) 1 hrho
      (hBox 1 hOne).1 hM
    have H := effective_proxy_same_witness_square_ledger p (x 1).1 m hr hin hTruth hAt
      (by norm_num) (mul_nonneg hQ.1 hrho)
    exact H.trans_eq (by unfold Q ρ; ring)

#print axioms effective_proxy_actual_rank_private_terminal_l2
end
end JSP960.TrueFourCycle
