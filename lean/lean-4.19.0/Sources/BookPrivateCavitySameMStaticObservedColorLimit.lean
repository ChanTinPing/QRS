module


public import BookPrivateCavitySameMStaticObservedBridgeScale
public import BookPrivateCavitySameMStaticObservedColorFamily
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open scoped BigOperators Topology
open Filter
variable {V : Type*} [Fintype V] [DecidableEq V]

theorem staticCommon_fullColor_from_gap_lead {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool) (N b : ℝ) :
    staticCommonGatedMoment P kept (fun G=>|physicalFullColor G.1/N-b^5|) ≤
      (staticCommonGatedMoment P kept (fun G=>|4*physicalFullColor G.1-staticCommonColorLead G|/|N|) +
        staticCommonGatedMoment P kept (fun G=>|staticCommonColorLead G/N-4*b^5|))/4 := by
  refine (staticCommonGatedMoment_mono P hP kept _ (fun G=>(|4*physicalFullColor G.1-staticCommonColorLead G|/|N|+
    |staticCommonColorLead G/N-4*b^5|)/4) ?_).trans_eq ?_
  · intro G _
    have h : (4:ℝ)*(physicalFullColor G.1/N-b^5)=
        ((4:ℝ)*physicalFullColor G.1-staticCommonColorLead G)/N+(staticCommonColorLead G/N-4*b^5) := by
      ring
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<4)).mpr
    rw [mul_comm,←show |(4:ℝ)|=4 by norm_num,←abs_mul,h]
    simpa only [abs_div,show |(4:ℝ)|=4 by norm_num] using abs_add_le (((4:ℝ)*physicalFullColor G.1-staticCommonColorLead G)/N)
      (staticCommonColorLead G/N-4*b^5)
  · simp only [div_eq_inv_mul,staticCommonGatedMoment_mul,staticCommonGatedMoment_add]

theorem staticCommon_color_window_limit_from_family
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (k : ℕ→ℕ) (P : ∀ i,StaticParityGraphType (W i) (k i)→ℝ) (hP : ∀ i G,0≤P i G)
    (kept : ∀ i,ℕ→StaticParityGraphType (W i) (k i)→Bool)
    (N : ℕ→ℝ) (hN : ∀ᶠ i in atTop,0<N i) (b : ℝ) (hb : 0<b)
    (hLoss : ∀ L≥3,Tendsto (fun i=>weightedTest (staticCommonMass (P i)) (fun G=> !kept i L G)) atTop (𝓝 0))
    (hGap : ∀ ε>0,∃ L≥3,∀ᶠ i in atTop,staticCommonGatedMoment (P i) (kept i L)
      (fun G=>|4*physicalFullColor G.1-staticCommonColorLead G| / N i)≤ε)
    (hLead : ∀ L≥3,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i L)
      (fun G=>|staticCommonColorLead G/N i-4*b^5|)) atTop (𝓝 0))
    (hScale : ∀ L≥3,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i L)
      (fun G=>|2*physicalC4BridgeScale G.1/N i-b^5|)) atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (staticCommonMass (P i)) (fun G=>c4StaticWindowBad G.1)) atTop (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε*b^5/512
  have hδ : 0<δ := by unfold δ; positivity
  obtain ⟨L,hL,hGap⟩ := hGap δ hδ
  filter_upwards [hN,hGap,(hLoss L hL).eventually_lt_const (show 0<ε/2 by positivity),
    (hLead L hL).eventually_lt_const hδ,(hScale L hL).eventually_lt_const hδ] with i hNi hGi hLi hVi hSi
  let F (G : StaticParityGraphType (W i) (k i)) := |physicalFullColor G.1/N i-b^5|
  let S (G : StaticParityGraphType (W i) (k i)) := |2*physicalC4BridgeScale G.1/N i-b^5|
  have h0 : 0≤weightedTest (staticCommonMass (P i)) (fun G=>c4StaticWindowBad G.1) := by
    unfold weightedTest
    apply Finset.sum_nonneg
    intro G _
    have hm : 0≤staticCommonMass (P i) G := le_min (hP i G) (uniformMatchingSection_nonneg staticGraphEdgeCount _ (hP i) _)
    split
    · exact hm
    · exact le_rfl
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  have hFull := staticCommon_fullColor_from_gap_lead (P i) (hP i) (kept i L) (N i) b
  rw [abs_of_pos hNi] at hFull
  have hF : staticCommonGatedMoment (P i) (kept i L) F≤δ/2 := by dsimp [F]; linarith only [hFull,hGi,hVi]
  have hWin := staticCommon_color_window_bad_by_markov (P i) (hP i) (kept i L) (N i) b hNi hb F S
    (fun _=>rfl) (fun _=>rfl)
  have hp : 0 ≤64/b^5 := by positivity
  have hAdd : staticCommonGatedMoment (P i) (kept i L) F+staticCommonGatedMoment (P i) (kept i L) S≤δ/2+δ := by
    dsimp [S]
    linarith only [hF,hSi]
  have ht := mul_le_mul_of_nonneg_left hAdd hp
  have hNorm : (64/b^5)*(δ/2+δ)=3*ε/16 := by
    unfold δ
    have hb' := (pow_pos hb 5).ne'
    field_simp
    ring
  rw [hNorm] at ht
  linarith only [hWin,hLi,ht,hε]

end JSP960.BookPrivateCavity.SameM

