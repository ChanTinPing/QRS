module

public import TrueFourCycleEffectiveSignedResourceProxyPathActualPrivateGradientAlias
public import TrueFourCyclePrefixSignedGradientPairing
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset Real MeasureTheory JSP960.CodegreeMomentAssembly
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.Actual JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookPrivateCavity JSP960.BookPrivateCavity.SameM JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookJointSurvival JSP960.BookJointSurvival.Timeline JSP960.TerminalDegreeAdaptive
open scoped Classical BigOperators Topology
noncomputable section

def nativeProxyConditionalDelta (n : ℕ) (h : PrefixTrace (lowerCommonSteps n))
    (K : C(ClockWindow,(RawProxyEdge n h×RawProxyFace n h)→ℝ)) (e : RawProxyEdge n h) : ℝ :=
  mean (suffixLaw (physicalCompleteOffers n) (rawProxyHost n h))
    (fun w=>pind (e.val∈suffixTerminal (physicalCompleteOffers n) (rawProxyHost n h) w)) -
  (rawProxyRefCatalog n h).survive (extendMap K) e 1

def nativeProxyPrivateGradientOnEdge (n : ℕ) (ξ : ActualRank (physicalCompleteOffers n))
    (base : Offer) (e : Edge) : ℝ :=
  if hh : e.1<n ∧ e.2<n then nativeC4LeftGradient n ξ base ⟨e.1,hh.1⟩ ⟨e.2,hh.2⟩ else 0

/-- The linear part of replacing the true terminal conditional marginals
by the common private field is o(n³ᐟ²), on the same accepted real rank.
The gradient is centered at the true prefix-predicted q_H. -/
theorem effective_proxy_actual_terminal_gradient_pairing
    {v : ℝ} (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∃ W r : ℕ,∃ C>0,
      let bad (n : ℕ) (ξ : ActualRank (physicalCompleteOffers n)) :=
        effectiveProxyActualPrivateRankBad n r W v ξ ∨
        ∃ (base : Offer) (u w : Fin n),C*Real.sqrt (n:ℝ)*nativePrefixCenterRadius n <
          |nativeC4LeftGradient n ξ base u w|
      Tendsto (fun n : ℕ=>prob (actualRankLaw (physicalCompleteOffers n))
        (fun ξ=>decide (bad n ξ))) atTop (𝓝 0) ∧
      ∀ ε>0,∀ᶠ n : ℕ in atTop,∀ ξ : ActualRank (physicalCompleteOffers n),
        ¬bad n ξ →
        let h := t4ActualPrefixTrace n ξ
        let Γ := rawProxyRefCatalog n h
        ∃ K : C(ClockWindow,(RawProxyEdge n h×RawProxyFace n h)→ℝ),
          Tendsto Γ.depthMap atTop (𝓝 K) ∧
          EffectiveProxyPrivateData Γ (extendMap K) (lowerCommonD n) ∧
          ∀ base : Offer,
            |∑ e : RawProxyEdge n h,nativeProxyPrivateGradientOnEdge n ξ base e.val*
              nativeProxyConditionalDelta n h K e|≤ε*(n:ℝ)^(3/2:ℝ) := by
  classical
  obtain ⟨W,r,hRank,hMain⟩ := effective_proxy_actual_rank_private_terminal_l1_whp hv hvε
  obtain ⟨C,hC,hGrad⟩ := native_C4_prefix_gradient_rank_power
  refine ⟨W,r,C,hC,?_⟩
  intro bad
  let b := terminalUniformDegreeExponent/2
  have hb : 0<b := div_pos terminalUniformDegreeExponent_pos (by norm_num)
  have hvSmall : 4*v<b := by
    have hγ : 0<canonicalBFLGamma := by norm_num [canonicalBFLGamma,canonicalBFLM]
    unfold b terminalUniformDegreeExponent terminalUniformDegreeA
    linarith only [hvε,hγ]
  have hCast := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ=>(n:ℝ)) atTop atTop)
  have hRad : Tendsto nativePrefixCenterRadius atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hb).comp hCast
  have hN₁ : Tendsto (fun n : ℕ=>7*(n:ℝ)^(-1:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1)).comp hCast).const_mul 7)
  have hN₂ : Tendsto (fun n : ℕ=>4*(n:ℝ)^(-2:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<2)).comp hCast).const_mul 4)
  constructor
  · have H := hRank.add ((hN₁.add (hRad.const_mul (8:ℝ))).add hN₂)
    simp only [mul_zero,add_zero] at H
    apply squeeze_zero' _ _ H
    · exact Eventually.of_forall fun n=>by
        unfold prob
        exact sum_nonneg fun ξ hξ=>mul_nonneg ((actualRankLaw _).weight_nonneg ξ hξ)
          (by unfold bit; split <;> norm_num)
    · filter_upwards [hGrad] with n hG
      simp only [bad,Bool.decide_or]
      exact (finite_prob_or_bound _ _ _).trans (add_le_add_right hG _)
  · intro ε hε
    have hdiff : 0<b-4*v := sub_pos.mpr hvSmall
    have hLimit := (((tendsto_rpow_neg_atTop hdiff).comp hCast).const_mul (4456*C))
    simp only [mul_zero, Function.comp_apply] at hLimit
    filter_upwards [hMain,hLimit.eventually_le_const hε,
      eventually_ge_atTop (1:ℕ)] with n hMain hSmall hn
    intro ξ hSafe h Γ
    obtain ⟨K,hK,hPr,hL⟩ := hMain ξ (fun H=>hSafe (Or.inl H))
    refine ⟨K,hK,hPr,?_⟩
    intro base
    let G := C*Real.sqrt (n:ℝ)*nativePrefixCenterRadius n
    have hGn : 0≤G := by unfold G nativePrefixCenterRadius; positivity
    have hG (e : RawProxyEdge n h) : |nativeProxyPrivateGradientOnEdge n ξ base e.val| ≤ G := by
      unfold nativeProxyPrivateGradientOnEdge
      split
      next H =>
        exact le_of_not_gt fun hG=>hSafe (Or.inr ⟨base,⟨e.val.1,H.1⟩,⟨e.val.2,H.2⟩,hG⟩)
      next _ => simpa only [abs_zero] using hGn
    have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
    have hn0 : 0<(n:ℝ) := zero_lt_one.trans_le hn1
    have hL' : (∑ e : RawProxyEdge n h,|nativeProxyConditionalDelta n h K e|) ≤ 4456*(n:ℝ)^(1+4*v) := by
      apply hL.trans
      have H := Real.rpow_le_rpow_of_exponent_le hn1
        (show (1/1000+7/8:ℝ)≤1+4*v by linarith only [hv])
      linarith only [H]
    have hAlg : G*(4456*(n:ℝ)^(1+4*v))=
        ((4456*C)*(n:ℝ)^(-(b-4*v)))*(n:ℝ)^(3/2:ℝ) := by
      unfold G nativePrefixCenterRadius
      rw [Real.sqrt_eq_rpow]
      change C*(n:ℝ)^(1/2:ℝ)*(n:ℝ)^(-b)*(4456*(n:ℝ)^(1+4*v))=_
      calc
        _ = (4456*C)*((n:ℝ)^(1/2:ℝ)*(n:ℝ)^(-b)*(n:ℝ)^(1+4*v)) := by ring
        _ = _ := by simp only [mul_assoc,←Real.rpow_add hn0]; congr 2; ring
    exact ((gradient_weighted_pairing_bound _ _ hG).trans
      (mul_le_mul_of_nonneg_left hL' hGn)).trans
      (hAlg.le.trans (mul_le_mul_of_nonneg_right hSmall (by positivity)))

#print axioms effective_proxy_actual_terminal_gradient_pairing
end
end JSP960.TrueFourCycle
