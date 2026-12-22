module

public import TerminalDegreeLateEnergyPortableT4NativeColor
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir JSP960.BookJointSurvival.Timeline
open scoped BigOperators Topology
noncomputable section

def c4ColorAtBad {V : Type*} [Fintype V] [DecidableEq V] (ρ : ℝ) (A : V→V→Bool) : Bool :=
  decide (¬(0<physicalC4BridgeScale A ∧
    |physicalFullColor A-2*physicalC4BridgeScale A|<ρ*physicalC4BridgeScale A))

theorem staticCommon_color_radius_bad_by_markov {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool)
    (N b ρ σ : ℝ) (hN : 0<N) (hb : 0<b) (hσ : 0<σ) (hσ1 : σ≤1/4) (hσρ : σ≤ρ/4)
    (F S : StaticParityGraphType V k→ℝ)
    (hF : ∀ G,F G=|physicalFullColor G.1/N-b^5|)
    (hS : ∀ G,S G=|2*physicalC4BridgeScale G.1/N-b^5|) :
    weightedTest (staticCommonMass P) (fun G=>c4ColorAtBad ρ G.1)≤
      weightedTest (staticCommonMass P) (fun G=> !kept G)+
      (1/(σ*b^5))*(staticCommonGatedMoment P kept F+staticCommonGatedMoment P kept S) := by
  classical
  have hB : 0<b^5 := pow_pos hb _
  have hNotBad (G : StaticParityGraphType V k) (hFS : F G+S G<σ*b^5) :
      c4ColorAtBad ρ G.1=false := by
    rw [hF,hS] at hFS
    let T := physicalC4BridgeScale G.1
    let C := physicalFullColor G.1
    have hC : |C/N-b^5| < σ*b^5 :=
      lt_of_le_of_lt (le_add_of_nonneg_right (abs_nonneg _)) hFS
    have hT : |2*T/N-b^5| < σ*b^5 :=
      lt_of_le_of_lt (le_add_of_nonneg_left (abs_nonneg _)) hFS
    have hT' : b^5-σ*b^5<2*T/N := by linarith [(abs_lt.mp hT).1]
    have hT0 : 0<T := by
      have hBound := mul_le_mul_of_nonneg_right hσ1 hB.le
      have h₁ : 0<2*T/N := by linarith only [hB,hT',hBound]
      have h₂ := (lt_div_iff₀ hN).mp h₁
      linarith
    have hGap : |C-2*T|/N < σ*b^5 := by
      rw [←abs_of_pos hN,←abs_div,sub_div]
      have he : C/N-2*T/N=(C/N-b^5)-(2*T/N-b^5) := by ring
      rw [he]
      have hh : |C/N-b^5-(2*T/N-b^5)|≤|C/N-b^5| + |2*T/N-b^5| := by
        have h := abs_sub_le (C/N-b^5) 0 (2*T/N-b^5)
        simp only [sub_zero,zero_sub,abs_neg] at h
        exact h
      exact hh.trans_lt hFS
    have hGood : |C-2*T|<ρ*T := by
      apply (div_lt_div_iff_of_pos_right hN).mp
      have hh : σ*b^5≤(ρ*T)/N := by
        have hT'' : b^5/4≤T/N := by
          have h := mul_le_mul_of_nonneg_right hσ1 (pow_nonneg hb.le 5)
          linarith only [h,hB,hT',show 2*T/N=2*(T/N) by ring]
        have hρ0 : 0≤ρ := by linarith
        rw [mul_div_assoc]
        exact (mul_le_mul_of_nonneg_right hσρ (pow_nonneg hb.le 5)).trans
          ((show (ρ/4)*b^5=ρ*(b^5/4) by ring).trans_le (mul_le_mul_of_nonneg_left hT'' hρ0))
      exact hGap.trans_le hh
    simp [c4ColorAtBad,hT0,hGood,T,C]
  unfold weightedTest
  rw [←staticCommonGatedMoment_add,←staticCommonGatedMoment_mul]
  unfold staticCommonGatedMoment
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro G _
  have hM : 0≤staticCommonMass P G := le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  have hFS0 : 0≤F G+S G := by rw [hF,hS]; positivity
  cases hg : kept G
  · cases hb : c4ColorAtBad ρ G.1 <;> simp [hg,hb,hM]
  · simp only [hg,Bool.not_true,Bool.false_eq_true,ite_false,ite_true,zero_add]
    by_cases hc : c4ColorAtBad ρ G.1=true
    · rw [ite_eq_left hc]
      have hG : σ*b^5≤F G+S G := le_of_not_gt (fun h=>Bool.noConfusion (hc.symm.trans (hNotBad G h)))
      have h1 : 1≤(1/(σ*b^5))*(F G+S G) := by
        have hs : (1/(σ*b^5))*(σ*b^5)=1 := by field_simp [hB.ne',hσ.ne']
        refine hs.symm.le.trans ?_
        exact mul_le_mul_of_nonneg_left hG (show 0≤1/(σ*b^5) by positivity)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hM
    · rw [ite_eq_right hc]
      exact mul_nonneg hM (mul_nonneg (by positivity) hFS0)
set_option maxHeartbeats 1200000 in
theorem actual_static_arbitrary_radius_color_budget
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMain : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0))
    (ρ tol : ℝ) (hρ : 0<ρ) (hTol : 0<tol) :
    ∀ᶠ i in atTop, weightedTest (staticCommonMass (actualPhysicalStaticMass (W i)))
      (fun G=>c4ColorAtBad ρ G.1)≤tol := by
  classical
  let P (i : ℕ) := actualPhysicalStaticMass (W i)
  let hP (i : ℕ) := actualPhysicalStaticMass_nonneg (W i)
  let hMass (i : ℕ) := actualPhysicalStaticMass_total (W i)
  let b := t4FreeB
  let n (i : ℕ) : ℝ := Fintype.card (W i)
  let N (i : ℕ) := n i^2*Real.sqrt (n i)
  let σ := min (1/64:ℝ) (ρ/8)
  have hσ : 0<σ := lt_min (by norm_num) (by positivity)
  let δ := tol*σ*b^5/8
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
  have hWin := staticCommon_color_radius_bad_by_markov (P i) (hP i) (kept i) (N i) b ρ σ hi hb hσ
    (by exact (min_le_left _ _).trans (by norm_num)) (by exact (min_le_right _ _).trans (by linarith)) F S
    (fun _=>rfl) (fun _=>rfl)
  have hAdd : staticCommonGatedMoment (P i) (kept i) F+staticCommonGatedMoment (P i) (kept i) S≤δ/2+δ := by
    dsimp [S]
    linarith only [hF,hs]
  have ht := mul_le_mul_of_nonneg_left hAdd (by positivity : 0≤1/(σ*b^5))
  have hNorm : (1/(σ*b^5))*(δ/2+δ)=3*tol/16 := by
    unfold δ
    field_simp [(pow_pos hb 5).ne',hσ.ne']
    ring
  rw [hNorm] at ht
  linarith only [hWin,hl,ht,hTol]

theorem actual_static_arbitrary_radius_color_limit
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>Fintype.card (W i)) atTop atTop)
    (hMain : Tendsto (fun i=>weightedTest (actualPhysicalStaticMass (W i))
      (fun G=> !staticGlobalMainGateB G)) atTop (𝓝 0))
    (ρ : ℝ) (hρ : 0<ρ) :
    Tendsto (fun i=>weightedTest (staticCommonMass (actualPhysicalStaticMass (W i)))
      (fun G=>c4ColorAtBad ρ G.1)) atTop (𝓝 0) := by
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
    filter_upwards [actual_static_arbitrary_radius_color_budget hInf hMain ρ (a/2) hρ (by positivity)] with i hi
    exact hi.trans_lt (by linarith)


#print axioms actual_static_arbitrary_radius_color_limit
end
end JSP960.BookPrivateCavity.SameM
