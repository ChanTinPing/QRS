module

-- Source-only: the open adjacent term needs only the local proxy bootstrap.
public import TrueFourCycleRawProxyEffectiveWindowAdapt
public import TrueFourCycleEffectiveSignedResourceProxyAcceptPrivate
public import TrueFourCycleEffectiveSignedResourceProxyCutoffNumbers
public import TrueFourCycleEffectiveSignedResourceProxyNativeClosure
public import TrueFourCycleEffectiveSignedResourceProxyNativeBoxRoot
public import TrueFourCycleEffectiveSignedResourceProxyNativeDen
public import TrueFourCycleEffectiveRelativeCorePhysicalInputs
@[expose] public section

namespace JSP960.TrueFourCycle
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.PrefixMixture JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity
open JSP960.BookPrivateCavity.SameM.DegreeEnergy
open MeasureTheory Set Filter Finset
open scoped Topology BigOperators Interval Classical
noncomputable section

set_option maxHeartbeats 8500000 in
/-- Construct one literal finite proxy with the actual local source and
return its L1 error against the raw conditional marginal, plus only a
pointwise comparison against the same limiting private catalogue.
No global effective source or proxy-to-private L1 bound is required. -/
theorem eventually_native_raw_proxy_adjacent_local_witness {a v : ℝ}
    (ha : 0<a) (haε : a/4≤2*sharedCutEta) (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ (h : PrefixTrace (lowerCommonSteps n)),
      degreeGateStrongPrefix n r a (lowerCommonSteps n) (rawProxyHost n h) →
      (rawProxyHost n h).Nodup →
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      nativeRawProxyErrorAmount n h ≤ (n:ℝ)^(7/8:ℝ) →
      let D := lowerCommonD n
      let Q := effectiveLinkPhysicalProfile D 1
      let Γ := rawProxyRefCatalog n h
      ∃ K : C(ClockWindow,(RawProxyEdge n h×RawProxyFace n h)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) ∧
        ∀ p : ℝ,0≤p → p≤(n:ℝ)^v →
          EffectiveProxyLocalSource Γ D p (rawProxyRefΨ n h) (rawProxyRefC n h) →
          ∃ s : RawProxyEdge n h → ℝ,
            (∑ e,|nativeRawProxyFull n h e.val 1-s e|)≤(n:ℝ)^(1/1000+7/8:ℝ) ∧
            (∀ e,s e∈Set.Icc 0 (2*Q)) ∧
            (∀ e,Γ.survive (extendMap K) e 1∈Set.Icc 0 (2*Q)) ∧
            ∀ e,|s e-Γ.survive (extendMap K) e 1|≤Q*D^(-(1/4):ℝ) := by
  filter_upwards [eventually_native_raw_proxy_comparison_weighted,eventually_raw_proxy_actual_growth_factor,
    effective_proxy_accepted_private_data ha haε hv hvε,effective_proxy_cutoff_numbers hv hvε,
    effective_core_physical_inputs ha haε hv hvε,eventually_ge_atTop (1:ℕ)] with n hRaw hRate hPriv hCut hRows hn
  intro r h hGood hG hC4 hErr D Q Γ
  let i := lowerCommonSteps n
  let g := rawProxyHost n h
  let Ψ := rawProxyRefΨ n h
  let C₀ := rawProxyRefC n h
  let rho := D^(-(1/4):ℝ)
  have hDn : sharedBFLD n i=D := rfl
  have hCut' : 768≤D ∧ 0<rho ∧ 6*rho≤1/100 ∧
      144*(n:ℝ)^v≤Real.sqrt D*rho := by
    simpa only [hDn,rho] using hCut i (le_rfl)
  obtain ⟨hD,hρ,hρs,hρx⟩ := hCut'
  have hD₀ : 0<D := by linarith only [hD]
  have hD₁ : 1≤D := by linarith only [hD]
  have hρ' : rho≤1/16 := by linarith only [hρs]
  obtain ⟨K,hK,hPr0⟩ := hPriv r i g hGood
  let hit := extendMap K
  have hPr : EffectiveProxyPrivateData Γ hit D := by
    rw [←hDn]
    exact hPr0
  obtain ⟨hOrdRows,_,_⟩ := hRows r i g hGood
  refine ⟨K,hK,?_⟩
  intro p hp hpX hLoc
  have hSmall : 144*p≤Real.sqrt D*rho :=
    (mul_le_mul_of_nonneg_left hpX (by norm_num)).trans hρx
  obtain ⟨x,h0,hCont,hODE,hBox,_⟩ := effective_proxy_full_native_window
    Γ hit Ψ C₀ hD hp hρ hρs hSmall hPr hLoc
  have hBox' (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) :=
    (hBox t ht).1
  have hpD : p≤D := by
    have hSQ : Real.sqrt D≤D := Real.sqrt_le_iff.mpr ⟨hD₀.le,
      by nlinarith only [mul_le_mul_of_nonneg_left hD₁ hD₀.le]⟩
    have hS := mul_le_mul_of_nonneg_left (show rho≤1 by linarith only [hρ'])
      (Real.sqrt_nonneg D)
    nlinarith only [hSQ,hS,hSmall,hD₀]
  have hPD : p/D^2≤D⁻¹ := by
    rw [←one_div D,div_le_div_iff₀ (sq_pos_of_pos hD₀) hD₀]
    nlinarith only [mul_le_mul_of_nonneg_right hpD hD₀.le]
  have hPsmall : p/D^2≤1/8 := hPD.trans (by
    rw [←one_div D]
    exact one_div_le_one_div_of_le (by norm_num) (show (8:ℝ)≤D by linarith only [hD]))
  have hRoot := effective_proxy_native_roots_bounded Γ hit x hD₀ hρ.le hρ' hPr hBox'
  have hDen := effective_proxy_native_full_denominator Γ hit C₀ x hD₀ hp hρ.le hρ'
    hPsmall hPr hLoc.cCont hLoc.cCap hBox'
  have hWin : RawProxyNativeWindow n h D x :=
    native_raw_proxy_window_of_same_effective n h D x h0 hCont hODE hRoot
      (fun t ht e q=> (hBox t ht).2 e q) (fun t ht=>(hDen t ht).1)
  have hRows' (e : RawProxyEdge n h) :
      rawProxyWeightedRow (rawProxyRefIncidence n h) (fun _=>1) e≤2*D := by
    have hC : rawProxySlotRow (rawProxyRefIncidence n h) (fun _ _=>(1:ℝ)) e =
        (∑ j∈Γ.offers e,(1:ℝ)) :=
      raw_proxy_physical_catalog_row (rawProxyHost n h) (rawProxyFaces n h)
        (raw_proxy_faces_eligible n h) e (fun _ _=>1)
    have hRw : rawProxyWeightedRow (rawProxyRefIncidence n h) (fun _=>1) e=rawProxySlotRow
        (rawProxyRefIncidence n h) (fun _ _=>(1:ℝ)) e := rfl
    rw [hRw,hC]
    have HH : ((Γ.offers e).card:ℝ)≤2*sharedBFLD n i := hOrdRows e
    simpa only [hDn,Finset.sum_const,nsmul_eq_mul,mul_one] using HH
  have hNeutral (t : ℝ) (ht : t∈Set.Icc (0:ℝ) 1) (e : RawProxyEdge n h) (j : RawProxyFace n h) :
      |rawProxyRefC n h t e j|≤D⁻¹ := (hLoc.cCap t ht e j).trans hPD
  have hDiff := hRaw h x (show 8≤D by linarith only [hD]) hG hC4 hWin hRows' hNeutral
  have hSrc0 := native_raw_proxy_error_amount_nonneg n h
  have hScale : (∑ e,|nativeRawProxyFull n h e.val 1-(x 1).1 e|) ≤ (n:ℝ)^(1/1000+7/8:ℝ) := by
    have hN : 1≤(n:ℝ) := by exact_mod_cast hn
    refine hDiff.trans ((mul_le_mul hRate hErr hSrc0 (by positivity)).trans_eq ?_)
    rw [←Real.rpow_add (zero_lt_one.trans_le hN)]
  have hOne : (1:ℝ)∈Set.Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  have hM (e : RawProxyEdge n h) : Γ.survive hit e 1∈Set.Icc 0 (2*Q) := by
    obtain ⟨u,hu,ht⟩ := effective_proxy_phase_surj hD₀ hOne
    have hU : Γ.survive hit e (effectiveLinkPhysicalTime D u) ≤ (5/4)*Real.exp (-u) :=
      (hPr.bounds u hu e).2.1
    have hQ : effectiveLinkPhysicalProfile D (effectiveLinkPhysicalTime D u)=Real.exp (-u) :=
      effective_link_physical_profile_time D u hD₀
    rw [ht] at hU hQ
    refine ⟨(effective_proxy_private_physical_bounds Γ hit hD₀ hPr 1 hOne e).1.le,?_⟩
    change Γ.survive hit e 1≤2*effectiveLinkPhysicalProfile D 1
    exact hU.trans (by rw [hQ]; nlinarith only [Real.exp_pos (-u)])
  refine ⟨(x 1).1,hScale,(fun e=>hRoot 1 hOne e),hM,?_⟩
  intro e
  let m := Γ.survive hit e 1
  have hm : 0 < m := (effective_proxy_private_physical_bounds Γ hit hD₀ hPr 1 hOne e).1
  have hAbs : |(x 1).1 e/m-1|≤‖effectiveProxyNativeZ Γ hit (x 1) 1‖ := by
    simpa only [effectiveProxyNativeZ,Real.norm_eq_abs,m] using
      norm_le_pi_norm (effectiveProxyNativeZ Γ hit (x 1) 1) e
  have hRel := hAbs.trans ((le_max_left _ _).trans (hBox' 1 hOne))
  have hEq : ((x 1).1 e/m-1)*m=(x 1).1 e-m := by field_simp [hm.ne']
  change |(x 1).1 e-m|≤Q*rho
  rw [←hEq,abs_mul,abs_of_pos hm]
  exact (mul_le_mul hRel (hM e).2 hm.le (by positivity)).trans_eq (by ring)

#print axioms eventually_native_raw_proxy_adjacent_local_witness
end
end JSP960.TrueFourCycle
