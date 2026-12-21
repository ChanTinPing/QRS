module


public import BookPrivateCavitySameMStaticObservedCrossNearLimits
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir JSP960.CriticalQuery.FixedSample
open scoped BigOperators Topology

set_option maxHeartbeats 1400000 in
theorem actualStatic_color_window_from_true_moments
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i,∑ G,P i G=1)
    (kept : ∀ i,ℕ→StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→Bool)
    (hKeep : ∀ i L G,kept i L G=true → actualStaticFullKeep L G=true)
    (hLoss : ∀ L≥3,Tendsto (fun i=>weightedTest (staticCommonMass (P i)) (fun G=> !kept i L G)) atTop (𝓝 0))
    (Bsq : ℕ→ℝ) (γ : ℝ) (hγ : 0≤γ) (hB : ∀ i,0≤Bsq i)
    (hOp : ∀ i L G,kept i L G=true→
      forestSpectralOpOK Finset.univ (staticBoolSimpleGraph G.1 G.2.1 G.2.2.1) (Bsq i))
    (hRate : ∀ᶠ i in atTop,Real.sqrt (Bsq i)/(staticGlobalDegreeCap (Fintype.card (W i)):ℝ)≤
      (Fintype.card (W i⊕Bool):ℝ)^(-γ))
    (L₀ : ℕ) (hL₀ : 1≤γ*(L₀:ℝ))
    (b : ℝ) (hb : 0<b) (hb₁ : b≤1)
    (hDensity : Tendsto (fun i=>finiteWeightedMean (P i) (fun G=>(scaledObservedDensity G-b)^2)) atTop (𝓝 0))
    (hPath : ∀ j,0<j→Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>((Fintype.card (staticLabelledAlternatingPath G.1 j):ℝ)/
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))-b^(2*j+1))^2)) atTop (𝓝 0))
    (hFresh : ∀ j,2≤j→Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>((Fintype.card (staticLabelledAlternatingFreshChord G.1 j):ℝ)/
        ((Fintype.card (W i):ℝ)^2*Real.sqrt (Fintype.card (W i)))-b^(2*j+3))^2)) atTop (𝓝 0)) :
    Tendsto (fun i=>weightedTest (staticCommonMass (P i)) (fun G=>c4StaticWindowBad G.1)) atTop (𝓝 0) := by
  classical
  let n (i : ℕ) : ℝ := Fintype.card (W i)
  let N (i : ℕ) := n i^2*Real.sqrt (n i)
  have hN : ∀ᶠ i in atTop,0<N i := by
    filter_upwards [hInf.eventually_gt_atTop (0:ℝ)] with i hi
    exact mul_pos (pow_pos hi _) (Real.sqrt_pos.mpr hi)
  have hNcard := hInf.eventually_ge_atTop (4:ℝ)
  have hMass' i : ∑ G,P i G≤1 := (hMass i).le
  have hKeepM i L G (hG : kept i L G=true) : StaticGlobalMainGate G :=
    (actualStaticFullKeep_spec L G (hKeep i L G hG)).2.1
  have hCrossNear (L : ℕ) (hL : 3≤L) :=
    actualStatic_cross_near_limits hInf P hP hMass' (fun i=>kept i L) L hL (fun i=>hKeep i L)
  have hFin (L : ℕ) (hL : 3≤L) := staticFinite_centered_interval_limits _ P hP hMass (fun i=>kept i L)
    (fun i=>hKeepM i L) hInf N hN b hb.le L hDensity hPath hFresh (hCrossNear L hL).2.2
  refine staticCommon_color_window_limit_from_family _ P hP kept N hN b hb hLoss ?_ ?_ ?_
  · refine staticCommon_normalizedColor_family_gap _ P hP kept N hN
      (fun L hL=>(hCrossNear L hL).1) (fun L hL=>(hFin L hL).1)
      (fun L hL=>(hFin L hL).2) (fun L hL=>(hCrossNear L hL).2.1) ?_
    intro ε hε
    let T : ℝ := 16*(200*Real.exp 4)*(13/10)*3
    have hTail := (switch_path_tail_scale_vanish T).eventually_lt_const hε
    obtain ⟨L,hL,hSmall⟩ := ((eventually_ge_atTop (max (max 3 L₀) 1)).and hTail).exists
    have hL3 : 3≤L := by omega
    have hL0 : L₀≤L := by omega

    have hFar := actualStatic_far_geometry_eventually hInf P hP hMass' (fun i=>kept i L)
      (fun i G hG=>(actualStaticFullKeep_spec L G (hKeep i L G hG)).1)
      Bsq γ hγ hB (fun i=>hOp i L) hRate L₀ hL₀
    refine ⟨L,hL3,?_⟩
    filter_upwards [hFar,hN] with i hFi hNi
    apply (div_le_iff₀ hNi).mpr
    refine (hFi L hL0).trans ?_
    change T*N i*((117/125:ℝ)^(L+1)/(1-117/125))≤ε*N i
    have hh : (117/125:ℝ)^(L+1)≤(117/125:ℝ)^L :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have hp := (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hh (by norm_num : 0≤1-(117/125:ℝ)))
      (by unfold T; positivity)).trans hSmall.le
    calc
      _ = (T*((117/125:ℝ)^(L+1)/(1-117/125)))*N i := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hp hNi.le
  · intro L _
    have hForced (j : ℕ) (hj : 0<j) : Tendsto (fun i=>finiteWeightedMean (P i)
        (fun G=>(forcedPathCount G.1 j/N i-2*b^(2*j+1))^2)) atTop (𝓝 0) := by
      have h := (hPath j hj).const_mul (4:ℝ)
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
    have h := (((hForced 1 (by decide)).sqrt).add ((((hDensity.sqrt).const_mul (2+b)).add (hInf.const_div_atTop 8)).const_mul
      (|2*b^3|))).add ((hForced 2 (by decide)).sqrt)
    simp only [Real.sqrt_zero,mul_zero,add_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    · filter_upwards with i
      exact normalized_gatedMoment_nonneg (P i) (hP i) (kept i L) _ (fun _=>abs_nonneg _)
    · filter_upwards [hNcard] with i hi
      exact staticCommon_color_leading_with_density_L2 (P i) (hP i) (hMass i) (kept i L) (hKeepM i L) hi (N i) b hb.le
  · intro L _
    have hh := (hDensity.sqrt.const_mul (31:ℝ)).add (hInf.const_div_atTop 224)
    simp only [Real.sqrt_zero,mul_zero,add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards with i
      exact normalized_gatedMoment_nonneg (P i) (hP i) (kept i L) _ (fun _=>abs_nonneg _)
    · filter_upwards [hNcard] with i hi
      exact staticCommon_bridgeScale_true_density_L2 (P i) (hP i) (hMass i) (kept i L) (hKeepM i L) hi b hb.le hb₁

end JSP960.BookPrivateCavity.SameM

