module


public import BookPrivateCavitySameMStaticObservedColorLimit
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter
open scoped BigOperators Topology

theorem normalized_gatedMoment_nonneg {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (P : StaticParityGraphType V k→ℝ) (hP : ∀ G,0≤P G)
    (kept : StaticParityGraphType V k→Bool) (f : StaticParityGraphType V k→ℝ) (hf : ∀ G,0≤f G) :
    0≤staticCommonGatedMoment P kept f := by
  unfold staticCommonGatedMoment
  apply Finset.sum_nonneg
  intro G _
  have hh : 0≤staticCommonMass P G := le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  split
  · exact mul_nonneg hh (hf G)
  · exact le_rfl

set_option maxHeartbeats 800000 in
theorem staticFinite_centered_interval_limits
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (k : ℕ→ℕ) (P : ∀ i,StaticParityGraphType (W i) (k i)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i, ∑ G,P i G=1)
    (kept : ∀ i,StaticParityGraphType (W i) (k i)→Bool)
    (hKeep : ∀ i G,kept i G=true→StaticGlobalMainGate G)
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (N : ℕ→ℝ) (hN : ∀ᶠ i in atTop,0<N i)
    (b : ℝ) (hb : 0≤b) (L : ℕ)
    (hDensity : Tendsto (fun i=>finiteWeightedMean (P i) (fun G=>(scaledObservedDensity G-b)^2)) atTop (𝓝 0))
    (hPath : ∀ j,0<j→Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>((Fintype.card (staticLabelledAlternatingPath G.1 j):ℝ)/N i-b^(2*j+1))^2)) atTop (𝓝 0))
    (hFresh : ∀ j,2≤j→Tendsto (fun i=>finiteWeightedMean (P i)
      (fun G=>((Fintype.card (staticLabelledAlternatingFreshChord G.1 j):ℝ)/N i-b^(2*j+3))^2)) atTop (𝓝 0))
    (hStale : ∀ j∈Finset.Icc 3 L,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>physicalStaleChordCount G.1 j)/N i) atTop (𝓝 0)) :
    Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|lengthTwoFreshCentered G.1 (physicalColorCenter G.1)|)/(N i)) atTop (𝓝 0) ∧
    Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|longFinitePathCentered G.1 (physicalColorCenter G.1) L|)/(N i)) atTop (𝓝 0) := by
  classical
  have hNcard := hInf.eventually_ge_atTop (4:ℝ)
  have hCenter : Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|physicalColorCenter G.1-b^2|)) atTop (𝓝 0) := by
    have hh := ((hDensity.sqrt).const_mul (2+b)).add (hInf.const_div_atTop 8)
    simp only [Real.sqrt_zero,mul_zero,add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards with i
      exact normalized_gatedMoment_nonneg (P i) (hP i) (kept i) _ (fun _=>abs_nonneg _)
    · filter_upwards [hNcard] with i hi
      exact staticCommon_center_true_density_L2 (P i) (hP i) (hMass i) (kept i) (hKeep i) hi b hb
  have hB (j : ℕ) (hj : 2≤j) :
      Tendsto (fun i=>finitePositiveCancellationBound (P i) (kept i) j (N i) b) atTop (𝓝 0) := by
    have hh := (((hFresh j hj).sqrt.const_mul (2:ℝ)).add ((hPath j (by omega)).sqrt.const_mul (2:ℝ))).add
      (hCenter.const_mul (|2*b^(2*j+1)|))
    simpa only [finitePositiveCancellationBound,Real.sqrt_zero,mul_zero,add_zero] using hh
  have hBool : ∀ i, 4≤(Fintype.card (W i):ℝ)→∀ G,kept i G=true→|physicalColorCenter G.1|≤1 := by
    intro i hi G hG
    exact physicalColorCenter_le_one_of_global G (hKeep i G hG)
      (by exact_mod_cast (show (2:ℝ)≤Fintype.card (W i) by linarith))
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hB 2 (by decide))
    · filter_upwards [hN] with i hi
      exact div_nonneg (normalized_gatedMoment_nonneg (P i) (hP i) (kept i) _ (fun _=>abs_nonneg _)) hi.le
    · filter_upwards [hN,hNcard] with i hi hj
      have h := staticCommon_positiveCentered_budget (P i) (hP i) (hMass i) (kept i) 2
        (by decide) (N i) b (hBool i hj)
      simp only [←lengthTwoFreshCentered_exact,abs_div,abs_of_pos hi] at h
      simpa only [finitePositiveCancellationBound,div_eq_inv_mul,staticCommonGatedMoment_mul] using h
  · let R := Finset.Icc 3 L
    have h₁ : Tendsto (fun i=>∑ j∈R,finitePositiveCancellationBound (P i) (kept i) j (N i) b) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum R (fun j hj=>hB j (by
        have := (Finset.mem_Icc.mp hj).1
        omega))
    have h₂ : Tendsto (fun i=>∑ j∈R,staticCommonGatedMoment (P i) (kept i)
        (fun G=>physicalStaleChordCount G.1 j)/N i) atTop (𝓝 0) := by
      simpa only [Finset.sum_const_zero] using tendsto_finset_sum R hStale
    have hh := h₁.add h₂
    rw [add_zero] at hh
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    · filter_upwards [hN] with i hi
      exact div_nonneg (normalized_gatedMoment_nonneg (P i) (hP i) (kept i) _ (fun _=>abs_nonneg _)) hi.le
    · filter_upwards [hN,hNcard] with i hi hj
      have h := staticCommon_longFiniteCentered_budget (P i) (hP i) (hMass i) (kept i) L (N i) b hi (hBool i hj)
      simp only [abs_div,abs_of_pos hi] at h
      simpa only [R,div_eq_inv_mul,staticCommonGatedMoment_mul] using h

end JSP960.BookPrivateCavity.SameM

