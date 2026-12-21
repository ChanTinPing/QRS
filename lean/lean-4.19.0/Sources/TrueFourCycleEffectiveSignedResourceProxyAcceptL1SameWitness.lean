module

public import TrueFourCycleEffectiveSignedResourceProxyPhysicalL1SameWitness
public import TrueFourCycleEffectiveSignedResourceProxyAcceptPrivate
public import TrueFourCycleEffectiveSignedResourceProxyL1Numbers
@[expose] public section

namespace JSP960.TrueFourCycle
open Real Finset Filter Set Matrix NormedSpace JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical Topology BigOperators
noncomputable section

set_option maxHeartbeats 6500000 in
/-- Full conditional accepted-prefix proxy-to-private transfer. Actual
host, same K, and all cutoff exponents are internal. The supplied
hypotheses are only the local and global effective source envelopes. -/
theorem effective_proxy_accepted_l1_same_witness {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ N : ℕ in atTop,∀ r i : ℕ,∀ g,degreeGateStrongPrefix N r a i g →
      let D := sharedBFLD N i
      let X := (N:ℝ)^v
      let T := liveProposals (physicalCompleteOffers N) g
      let hw : ∀ q∈T,Eligible g q := fun _ hq=>(mem_filter.mp hq).2
      let Γ := physicalCatalog g T hw
      ∃ K : C(ClockWindow,(CutEdge g×CutFace T)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧
        ∀ (Ψ : ℝ→ℝ→CutEdge g→CutFace T→ℝ) (C₀ : ℝ→CutEdge g→CutFace T→ℝ)
          (p B N₀ A : ℝ), 0≤p → p≤X → 0≤B → 0≤N₀ → 0≤A →
          EffectiveProxyLocalSource Γ D p Ψ C₀ →
          EffectiveProxyGlobalSource g T hw (extendMap K) D B N₀ A Ψ C₀ →
          let U := effectiveProxyMixedSource Ψ
          let V := effectiveProxyNeutralSource C₀
          let Ψ₀ := fun t e q=>Ψ t t e q
          ∃ x : ℝ→EffectiveProxyState (CutEdge g) (CutFace T),
            x 0=(fun _=>1,fun _ _=>0) ∧ ContinuousOn x (Set.Icc 0 1) ∧
            (∀ t∈Set.Ioo 0 1,HasDerivAt x (effectiveProxyHistoryMask Γ.offers
              (effectiveProxyOrdinaryField Γ.offers Γ.left Γ.right U V Ψ₀ C₀ t (x t))) t) ∧
            (∀ t∈Set.Icc (0:ℝ) 1,
              max ‖effectiveProxyNativeZ Γ (extendMap K) (x t) t‖
                ‖effectiveProxyNativeG Γ (extendMap K) (x t) t‖≤D^(-(1/4):ℝ)/2 ∧
              (∀ e,(x t).1 e∈Set.Icc 0 (2*effectiveLinkPhysicalProfile D t)) ∧
              (∀ e q,effectiveProxyOrdinaryOmitted U V t (x t) e q∈
                Set.Icc 0 (2*effectiveLinkPhysicalProfile D t)) ∧
              ∀ e q, 1/2≤1-(x t).2 e q-V t e q) ∧
            ∀ t∈Set.Icc (0:ℝ) 1,
              (∑ e,|(x t).1 e-Γ.survive (extendMap K) e t|)≤
                (5/2)*X*(B+156*p*N₀+384*A/Real.sqrt D) := by
  filter_upwards [effective_proxy_accepted_private_data ha haε hv hvε,
    effective_resource_native_weight ha haε hv hvε,
    effective_core_physical_inputs ha haε hv hvε,
    effective_core_physical_numbers hv hvε,
    effective_proxy_cutoff_numbers hv hvε] with N hPriv hW hRows hNum hCut
  intro r i g hg D X T hw Γ
  have hi : i≤lowerCommonSteps N := hg.1.1.1.1
  obtain ⟨K,hK,hPriv⟩ := hPriv r i g hg
  obtain ⟨K',hK',hα,hαBand⟩ := hW r i g hg
  have H : K'=K := tendsto_nhds_unique hK' hK
  subst K'
  obtain ⟨hRows,hFix,_⟩ := hRows r i g hg
  let δ := 2200*X^3*nativeDegreeMovingStripe N i
  obtain ⟨hD,hX,_,_,hδ,hDX,hδX,_⟩ := hNum i hi
  change 0<D at hD
  change 1≤X at hX
  change 0≤δ at hδ
  change X^5/D≤1/10^12 at hDX
  change X^2*δ≤1/1000 at hδX
  have hδ₁ : δ≤1 := by
    have hh := mul_le_mul_of_nonneg_right (show (1:ℝ)≤X^2 by nlinarith only [hX,sq_nonneg (X-1)]) hδ
    nlinarith only [hh,hδX]
  obtain ⟨hD₁,hρ,hρs,hR⟩ := hCut i hi
  refine ⟨K,hK,?_⟩
  intro Ψ C₀ p B N₀ A hp hpX hB hN hA hLoc hGlob
  have hCon := effective_proxy_l1_cutoff_small hD hX hp hpX hδ hDX hδX
  have hPsmall : p/D^2≤1/8 := by
    have hPow : X≤X^5 := by simpa using pow_le_pow_right₀ hX (show (1:ℕ)≤5 by norm_num)
    have H : p/D≤1/10^12 := (div_le_div_of_nonneg_right (hpX.trans hPow) hD.le).trans hDX
    rw [pow_two,←div_div]
    exact ((div_le_div_of_nonneg_left (show 0≤p/D by positivity) zero_lt_one (show 1≤D by linarith)).trans
      (by simpa only [div_one] using H)).trans (by norm_num)
  have hRows' (e : CutEdge g) : ((edgeHitChoices T e.val).card:ℝ)≤2*D := by
    rw [←degree_gate_physical_offers_card_exact g T hw e]
    exact hRows e
  exact effective_proxy_physical_l1_same_witness g T hw K Ψ C₀ hD₁ hp hρ hρs
    ((mul_le_mul_of_nonneg_left hpX (by norm_num)).trans hR) hPsmall hB hN hA (zero_le_one.trans hX)
    hδ hδ₁ hCon.2 hRows' hFix hα hαBand hPriv hLoc hGlob

#print axioms effective_proxy_accepted_l1_same_witness
end
end JSP960.TrueFourCycle

