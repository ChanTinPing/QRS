module

public import TrueFourCycleEffectiveSignedResourceProxyPathLocalRetainedBranches
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalTetraSlots
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalTailAbsorb
public import TrueFourCycleEffectiveSignedResourceProxyPathLocalLiteralFromSeedBounds
@[expose] public section

namespace JSP960.TrueFourCycle
open Set Filter Finset MeasureTheory
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookSingleSurvival.IntegerCut JSP960.BookSingleSurvival.PrefixMixture
open JSP960.BookSingleSurvival.Actual JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.BookJointSurvival.Timeline JSP960.BookPrivateCavity.SameM.DegreeEnergy
open JSP960.BookSingleSurvival.FirstMoment (suffixCatalog_eligible)
open scoped Classical BigOperators Topology
noncomputable section

set_option maxHeartbeats 9000000 in
/-- Complete fixed-seed quantitative envelope on the literal actual
catalogue at the shared accepted cutoff. Bounded tetra, summed retained
paths and the all-slot discarded tail remain separate charges. -/
theorem effective_proxy_actual_local_seed_envelopes {v : ℝ}
    (hv : 0<v) (hvε : v≤canonicalBFLGamma/10000) :
    ∀ᶠ n : ℕ in atTop,∀ r : ℕ,∀ h : PrefixTrace (lowerCommonSteps n),
      let g := host (physicalCompleteGraph n) h
      let all := physicalCompleteOffers n
      let T := liveProposals all g
      let D := lowerCommonD n
      let os := suffixCatalog all g
      let Γ := physicalCatalog g os.toFinset (fun _ hq=>suffixCatalog_eligible _ _ _ hq)
      traceGood (nativeC4Strong n) 0 (physicalCompleteGraph n) h →
      degreeGateStrongPrefix n r nativeC4CutA (lowerCommonSteps n) g →
      NativeTerminalEndpoint n nativeC4CutA all g →
      ∀ K : C(ClockWindow,(CutEdge g×CutFace os.toFinset)→ℝ),
        Tendsto Γ.depthMap atTop (𝓝 K) →
      ∀ (law : CutEdge g→Measure ℝ) [∀ e,IsProbabilityMeasure (law e)],
        (∀ e t,t∈Set.Icc (0:ℝ) 1 → offLifetimeTail (law e) t=Γ.survive (extendMap K) e t) →
      let c := effectiveProxyNativeShortCoefficient
      let W := c*(1+Real.log (n:ℝ))^2
      let P := (4*c+4)*(1+Real.log (n:ℝ))^4
      let A := (64*W*P+1792)*(r:ℝ)+3
      (∀ q : CutFace T,∀ i : Fin 3,∀ t∈Icc (0:ℝ) 1,∀ s∈Icc 0 t,
        |rawProxyNativeΨ n q.val i h t s|≤A/D^2*effectiveProxySafeProfile D s) ∧
      (∀ q : CutFace T,∀ i : Fin 3,∀ s∈Icc (0:ℝ) 1,
        |rawProxyNativeC n q.val i h s|≤A/D^2) := by
  classical
  have ha := native_c4_cut_a_pos
  have hThin : nativeC4CutA/4≤2*sharedCutEta := by
    have H := native_c4_cut_a_thin
    norm_num [sharedCutEta] at H ⊢
    linarith
  filter_upwards [effective_proxy_native_retained_local_branches ha hThin hv hvε,
    effective_proxy_tetra_accepted_local_slots,effective_proxy_local_retained_tail_absorb,
    effective_proxy_mixed_retained_tail 4,native_terminal_integer_bounds,
    eventually_ge_atTop (1:ℕ)] with n hPaths hTet hAbs hTail hNum hn
  intro r h g all T D os Γ hGood hg hHost K hK law hLI hLaw c W P A
  let : ∀ e,IsProbabilityMeasure (law e) := hLI
  have hD : 0<D := zero_lt_one.trans_le hNum.1
  have hc : 0≤c := effective_proxy_native_short_coefficient_nonneg
  have hW : 0≤W := mul_nonneg hc (sq_nonneg _)
  have hP : 0≤P := by unfold P; positivity
  let S := effectiveProxyMixedRetainedLengths n
  have hCard : (S.card:ℝ)≤W := (effective_proxy_mixed_retained_size hn).1
  let φ := effectiveLinkPhysicalTime D
  have φ_mono : StrictMono φ := by
    intro u v huv
    unfold φ effectiveLinkPhysicalTime
    exact div_lt_div_of_pos_right (sub_lt_sub_right (Real.exp_lt_exp.mpr (by linarith)) _)
      (by positivity)
  have hBoth (q : CutFace T) (i : Fin 3) (U V : ℝ)
      (hU : U∈Icc 0 (degreeGateNormHorizon D)) (hV : V∈Icc 0 (degreeGateNormHorizon D))
      (hVU : V≤U) :
      |rawProxyNativeΨ n q.val i h (φ U) (φ V)|≤A/D^2*Real.exp (-V) ∧
      |rawProxyNativeC n q.val i h (φ V)|≤A/D^2 := by
    let t := φ U
    let s := φ V
    have ht : t∈Icc (0:ℝ) 1 := effective_proxy_phase_in_closed_unit hD hU
    have hs : s∈Icc (0:ℝ) 1 := effective_proxy_phase_in_closed_unit hD hV
    have hBounds := hPaths r h hGood hg hHost K hK law hLaw U hU V hV
    have hTet' := hTet r h hg hHost q.val i (mem_filter.mp q.property).2
      hU.1 hV.1 hVU ht hs
    have hTail' := hTail h hGood t s ht hs
    let F (j : Fin 2) (L : ℕ) := effectiveProxyActualActiveBranch n q.val i j h L t s
    let G (L : ℕ) := effectiveProxyActualNeutralBranch n q.val i h L s
    let B := (∑ j : Fin 2,∑ L∈S,F j L)
    let C := ∑ L∈S,G L
    let B₀ := effectiveProxyMixedActiveTetra n q.val i h t s
    let C₀ := effectiveProxyMixedNeutralTetra n q.val i h s
    have pick (f : CutFace T → Fin 3 → ℝ) :
        |f q i| ≤ ∑ a, ∑ j, |f a j| := by
      exact (single_le_sum (f:=fun j=>|f q j|) (fun _ _=>abs_nonneg _) (mem_univ i)).trans
        (single_le_sum (f:=fun a=>∑ j,|f a j|) (fun _ _=>sum_nonneg fun _ _=>abs_nonneg _) (mem_univ q))
    have hT₁ : |rawProxyNativeΨ n q.val i h t s-(B+B₀)|≤3*(n:ℝ)^(-4:ℝ) := by
      refine (le_trans ?_ hTail'.1)
      exact pick (fun a j=>rawProxyNativeΨ n a.val j h t s -
        ((∑ l : Fin 2, ∑ L∈S, effectiveProxyActualActiveBranch n a.val j l h L t s) +
          effectiveProxyMixedActiveTetra n a.val j h t s))
    have hT₂ : |rawProxyNativeC n q.val i h s-(C+C₀)|≤3*(n:ℝ)^(-4:ℝ) := by
      refine (le_trans ?_ hTail'.2)
      exact pick (fun a j=>rawProxyNativeC n a.val j h s -
        ((∑ L∈S, effectiveProxyActualNeutralBranch n a.val j h L s) +
          effectiveProxyMixedNeutralTetra n a.val j h s))
    have hB : |B|≤64*W*P*((r:ℝ)/D^2)*Real.exp (-V) := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j : Fin 2,∑ L∈S,32*P*((r:ℝ)/D^2)*Real.exp (-V) := by
          refine sum_le_sum fun j _=>(abs_sum_le_sum_abs _ _).trans
            (sum_le_sum fun L hL=>(hBounds L hL q i).1 j)
        _ = 2*(S.card:ℝ)*(32*P*((r:ℝ)/D^2)*Real.exp (-V)) := by
          simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hCard (by norm_num : (0:ℝ)≤2))
          (by positivity)).trans_eq (by ring)
    have hC : |C|≤16*W*P*((r:ℝ)/D^2) := by
      apply (abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ L∈S,16*P*((r:ℝ)/D^2) := sum_le_sum fun L hL=>(hBounds L hL q i).2
        _ = (S.card:ℝ)*(16*P*((r:ℝ)/D^2)) := by simp only [sum_const,nsmul_eq_mul]
        _ ≤ _ := (mul_le_mul_of_nonneg_right hCard (by positivity)).trans_eq (by ring)
    have hAbs' := hAbs V hV
    have hAdd (f b c : ℝ) : |f|≤|f-(b+c)|+|b|+|c| := by
      have H := (abs_add_le (f-(b+c)) (b+c)).trans (add_le_add_right (abs_add_le b c) _)
      rw [show f-(b+c)+(b+c)=f by ring] at H
      exact H.trans_eq (by ring)
    constructor
    · refine (hAdd _ B B₀).trans ?_
      have H := add_le_add (add_le_add (hT₁.trans hAbs'.1) hB) hTet'.1
      exact H.trans_eq (by unfold A; ring)
    · refine (hAdd _ C C₀).trans ?_
      have H := add_le_add (add_le_add (hT₂.trans hAbs'.2) hC) hTet'.2
      refine H.trans ?_
      have hE : 0≤(48*W*P+1280)*(r:ℝ)/D^2 := by positivity
      unfold A
      unfold D at hE ⊢
      linear_combination hE
  constructor
  · intro q i t ht s hs
    obtain ⟨U,hU,rfl⟩ := effective_proxy_phase_surj hD ht
    obtain ⟨V,hV,hvs⟩ := effective_proxy_phase_surj hD ⟨hs.1,hs.2.trans ht.2⟩
    have hLe : φ V≤φ U := by unfold φ; rw [hvs]; exact hs.2
    rw [←hvs,effective_proxy_safe_profile_phase hD hV.1]
    exact (hBoth q i U V hU hV (φ_mono.le_iff_le.mp hLe)).1
  · intro q i s hs
    obtain ⟨V,hV,rfl⟩ := effective_proxy_phase_surj hD hs
    exact (hBoth q i V V hV hV le_rfl).2

#print axioms effective_proxy_actual_local_seed_envelopes
end
end JSP960.TrueFourCycle
