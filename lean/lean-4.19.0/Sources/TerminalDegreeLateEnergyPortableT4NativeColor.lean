module

public import TerminalDegreeLateEnergyPortableT4NativeWindow
public import TerminalDegreeLateEnergyPortableT4NativeL2
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology
noncomputable section

set_option maxHeartbeats 1200000 in
theorem actual_static_unrestricted_color_budget
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMain : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0))
    (tol : ℝ) (hTol : 0<tol) :
    ∀ᶠ i in atTop, weightedTest (staticCommonMass (actualPhysicalStaticMass (W i)))
      (fun G=>c4StaticWindowBad G.1)≤tol := by
  classical
  let P (i : ℕ) := actualPhysicalStaticMass (W i)
  let hP (i : ℕ) := actualPhysicalStaticMass_nonneg (W i)
  let hMass (i : ℕ) := actualPhysicalStaticMass_total (W i)
  let b := t4FreeB
  let n (i : ℕ) : ℝ := Fintype.card (W i)
  let N (i : ℕ) := n i^2*Real.sqrt (n i)
  let δ := tol*b^5/512
  have hb : 0<b := by unfold b t4FreeB; positivity
  have hb1 : b≤1 := (sq_le_sq₀ hb.le (by norm_num)).mp (by rw [show b=t4FreeB from rfl,t4_freeB_square];norm_num)
  have hδ : 0<δ := by unfold δ; positivity
  let far (L : ℕ) : ℝ := (16*(200*Real.exp 4)*(13/10)*3)*((117/125:ℝ)^(L+1:ℕ)/(1-117/125))
  have hFarLim : Tendsto far atTop (𝓝 0) := by
    have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤117/125) (by norm_num : (117/125:ℝ)<1)
    have h1 := (h0.comp (tendsto_add_atTop_nat 1)).div_const (1-117/125:ℝ)
    have h2 := h1.const_mul (16*(200*Real.exp 4)*(13/10)*3)
    simpa [far] using h2
  have hFarSeq := hFarLim.eventually (Iio_mem_nhds (show (0:ℝ)<δ/2 by positivity))
  obtain ⟨L,hLfar,hL3⟩ := (hFarSeq.and (eventually_ge_atTop (3:ℕ))).exists
  change far L<δ/2 at hLfar
  let kept (i : ℕ) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) := t4ActualSixKeep L G
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp hInf
  have hN : ∀ᶠ i in atTop,0<N i := by
    filter_upwards [hn.eventually_gt_atTop (0:ℝ)] with i hi
    exact mul_pos (pow_pos hi _) (Real.sqrt_pos.mpr hi)
  have hKeep i G (hG : kept i G=true) : actualStaticFullKeep L G=true := (t4ActualSixKeep_spec L G hG).1
  have hKeepM i G (hG : kept i G=true) : StaticGlobalMainGate G :=
    (actualStaticFullKeep_spec L G (hKeep i G hG)).2.1
  have hLoss := actual_static_six_keep_tends_zero_portable hInf hMain L
  have hDensity := actual_static_scaled_density_L2 hInf
  have hPath j (hj : 0<j) (_ : j≤L) := actual_static_path_L2_finite_cap_portable hInf j hj
  have hFresh j (hj : 2≤j) (_ : j≤L) := actual_static_chord_L2_finite_cap_portable hInf j hj
  have hCrossNear := actualStatic_cross_near_limits hn P hP (fun i=>(hMass i).le) kept L (by omega) hKeep
  have hFin := staticFinite_centered_bounded_interval_limits _ P hP hMass kept hKeepM hn N hN b hb.le L
    (by omega) hDensity hPath hFresh hCrossNear.2.2
  have hFar0 := actualStatic_far_geometry_eventually_from_sixth hn P hP (fun i=>(hMass i).le) kept
    (fun i G hg=>(actualStaticFullKeep_spec L G (hKeep i G hg)).1)
    (.of_forall (fun i G hg=>(t4ActualSixKeep_spec L G hg).2))
  have hFar : ∀ᶠ i in atTop,
      staticCommonGatedMoment (P i) (kept i)
        (fun G=>physicalFarWeights G.1 (physicalColorCenter G.1) L (staticActualComp G))/(N i)≤δ/2 := by
    filter_upwards [hFar0,hN] with i hi hNi
    apply (div_le_iff₀ hNi).mpr
    refine (hi L (by omega)).trans ?_
    change (16*(200*Real.exp 4)*(13/10)*3)*N i*((117/125:ℝ)^(L+1:ℕ)/(1-117/125)) ≤ (δ/2)*N i
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right hLfar.le hNi.le
  have hGap : ∀ᶠ i in atTop,staticCommonGatedMoment (P i) (kept i)
      (fun G=>|4*physicalFullColor G.1-staticCommonColorLead G|/N i)≤δ := by
    have hSmall : 0<δ/8 := by positivity
    filter_upwards [hN,hFar,hCrossNear.1.eventually_lt_const hSmall,hCrossNear.2.1.eventually_lt_const hSmall,
      hFin.1.eventually_lt_const hSmall,hFin.2.eventually_lt_const hSmall] with i hi hF hC hD hFresh hLong
    have h := static_common_color_gap_budget (P i) (hP i) (kept i) (N i) hi L (by omega)
    simp only [add_div] at h
    linarith
  have hNcard := hn.eventually_ge_atTop (4:ℝ)
  have hForced (j : ℕ) (hj : 0<j) (hjL : j≤L) : Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>(forcedPathCount G.1 j/N i-2*b^(2*j+1))^2)) atTop (𝓝 0) := by
    have h := (hPath j hj hjL).const_mul (4:ℝ)
    simp only [mul_zero] at h
    apply h.congr'
    filter_upwards with i
    unfold finiteWeightedMean
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro G _
    dsimp only
    rw [forcedPathCount_eq_labelledAlternatingPath hj _ G.2.2.2.1]
    ring
  have hLead : Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|staticCommonColorLead G/N i-4*b^5|)) atTop (𝓝 0) := by
    have h := (((hForced 1 (by omega) (by omega)).sqrt).add ((((hDensity.sqrt).const_mul (2+b)).add
      (hn.const_div_atTop 8)).const_mul (|2*b^3|))).add ((hForced 2 (by omega) (by omega)).sqrt)
    simp only [Real.sqrt_zero,mul_zero,add_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards with i
      exact normalized_gatedMoment_nonneg (P i) (hP i) (kept i) _ (fun _=>abs_nonneg _)
    · filter_upwards [hNcard] with i hi
      exact staticCommon_color_leading_with_density_L2 (P i) (hP i) (hMass i) (kept i) (hKeepM i) hi (N i) b hb.le
  have hScale : Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|2*physicalC4BridgeScale G.1/N i-b^5|)) atTop (𝓝 0) := by
    have hh := (hDensity.sqrt.const_mul (31:ℝ)).add (hn.const_div_atTop 224)
    simp only [Real.sqrt_zero,mul_zero,add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards with i
      exact normalized_gatedMoment_nonneg (P i) (hP i) (kept i) _ (fun _=>abs_nonneg _)
    · filter_upwards [hNcard] with i hi
      exact staticCommon_bridgeScale_true_density_L2 (P i) (hP i) (hMass i) (kept i) (hKeepM i) hi b hb.le hb1
  filter_upwards [hN,hGap,hLoss.eventually_lt_const (show 0<tol/2 by positivity),
    hLead.eventually_lt_const hδ,hScale.eventually_lt_const hδ] with i hi hg hl hv hs
  let F (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) := |physicalFullColor G.1/N i-b^5|
  let S (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) := |2*physicalC4BridgeScale G.1/N i-b^5|
  have hFull := staticCommon_fullColor_from_gap_lead (P i) (hP i) (kept i) (N i) b
  rw [abs_of_pos hi] at hFull
  have hF : staticCommonGatedMoment (P i) (kept i) F≤δ/2 := by dsimp [F]; linarith only [hFull,hg,hv]
  have hWin := staticCommon_color_window_bad_by_markov (P i) (hP i) (kept i) (N i) b hi hb F S
    (fun _=>rfl) (fun _=>rfl)
  have hAdd : staticCommonGatedMoment (P i) (kept i) F+staticCommonGatedMoment (P i) (kept i) S≤δ/2+δ := by
    dsimp [S]
    linarith only [hF,hs]
  have ht := mul_le_mul_of_nonneg_left hAdd (by positivity : 0≤64/b^5)
  have hNorm : (64/b^5)*(δ/2+δ)=3*tol/16 := by
    unfold δ
    field_simp [(pow_pos hb 5).ne']
    ring
  rw [hNorm] at ht
  linarith only [hWin,hl,ht,hTol]

theorem actual_static_unrestricted_color_limit
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMain : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (staticCommonMass (actualPhysicalStaticMass (W i)))
      (fun G=>c4StaticWindowBad G.1)) atTop (𝓝 0) := by
  classical
  rw [tendsto_order]
  constructor
  · intro a ha
    apply Eventually.of_forall
    intro i
    exact ha.trans_le (Finset.sum_nonneg fun G _=>by
      split
      · exact le_min (actualPhysicalStaticMass_nonneg (W i) G)
          (uniformMatchingSection_nonneg staticGraphEdgeCount _ (actualPhysicalStaticMass_nonneg (W i)) _)
      · rfl)
  · intro a ha
    filter_upwards [actual_static_unrestricted_color_budget hInf hMain (a/2) (by positivity)] with i hi
    exact hi.trans_lt (by linarith)

#print axioms actual_static_unrestricted_color_limit

end
end JSP960.BookPrivateCavity.SameM
