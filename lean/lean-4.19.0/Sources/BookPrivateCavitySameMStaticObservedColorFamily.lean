module


public import BookPrivateCavitySameMStaticObservedPositiveCancellation
public import BookPrivateCavitySameMStaticObservedNearFamily
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir
open scoped BigOperators Topology

theorem staticCommon_normalizedColor_family_gap
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (k : ℕ→ℕ) (P : ∀ i,StaticParityGraphType (W i) (k i)→ℝ)
    (hP : ∀ i G,0≤P i G)
    (kept : ∀ i,ℕ→StaticParityGraphType (W i) (k i)→Bool)
    (N : ℕ→ℝ) (hN : ∀ᶠ i in atTop,0<N i)
    (hCross : ∀ L≥3,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i L)
      (fun G=>|physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)|)/(N i)) atTop (𝓝 0))
    (hFresh : ∀ L≥3,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i L)
      (fun G=>|lengthTwoFreshCentered G.1 (physicalColorCenter G.1)|)/(N i)) atTop (𝓝 0))
    (hLong : ∀ L≥3,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i L)
      (fun G=>|longFinitePathCentered G.1 (physicalColorCenter G.1) L|)/(N i)) atTop (𝓝 0))
    (hDup : ∀ L≥3,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i L)
      (fun G=>physicalNearDuplicates G.1 (physicalColorCenter G.1) L)/(N i)) atTop (𝓝 0))
    (hFar : ∀ ε>0,∃ L≥3,∀ᶠ i in atTop,staticCommonGatedMoment (P i) (kept i L)
      (fun G=>physicalFarWeights G.1 (physicalColorCenter G.1) L (staticActualComp G))/(N i)≤ε) :
    ∀ ε>0,∃ L≥3, ∀ᶠ i in atTop,staticCommonGatedMoment (P i) (kept i L)
      (fun G=>|4*physicalFullColor G.1-staticCommonColorLead G| / N i)≤ε := by
  intro ε hε
  have hε' : (0:ℝ)<ε/6 := by positivity
  obtain ⟨L,hL,hFar⟩ := hFar (ε/6) hε'
  refine ⟨L,hL,?_⟩
  filter_upwards [hN,hFar,(hCross L hL).eventually_lt_const hε',(hFresh L hL).eventually_lt_const hε',
    (hLong L hL).eventually_lt_const hε',(hDup L hL).eventually_lt_const hε'] with i hNi hA hB hC hD hE
  have h := static_common_color_gap_budget (P i) (hP i) (kept i L) (N i) hNi L (by omega)
  simp only [add_div] at h
  linarith

end JSP960.BookPrivateCavity.SameM

