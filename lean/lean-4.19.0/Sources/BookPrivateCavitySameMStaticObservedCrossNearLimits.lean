module


public import BookPrivateCavitySameMStaticObservedFiniteLimits
@[expose] public section
namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir
open scoped BigOperators Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem staticCommonGatedMoment_gate_mono {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept good : StaticParityGraphType V k→Bool)
    (hKeep : ∀ G,kept G=true → good G=true)
    (F : StaticParityGraphType V k→ℝ) (hF : ∀ G,0≤F G) :
    staticCommonGatedMoment P kept F≤staticCommonGatedMoment P good F := by
  unfold staticCommonGatedMoment
  apply Finset.sum_le_sum
  intro G _
  have hm : 0≤staticCommonMass P G := le_min (hP G) (uniformMatchingSection_nonneg staticGraphEdgeCount P hP _)
  by_cases hG : kept G=true
  · simp only [hG,hKeep _ hG,ite_true]
    exact le_rfl
  · rw [ite_eq_right hG]
    split; exact mul_nonneg hm (hF G); exact le_rfl

theorem atTop_power_envelope {f n : ℕ→ℝ} (hn : Tendsto n atTop atTop)
    (a C : ℝ) (ha : 0<a) (h₀ : ∀ᶠ i in atTop,0≤f i)
    (h₁ : ∀ᶠ i in atTop,f i≤C*(n i)^(-a)) : Tendsto f atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop ha).comp hn).const_mul C
  simp only [mul_zero] at h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h h₀ h₁

set_option maxHeartbeats 650000 in
theorem actualStatic_cross_near_limits
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (hInf : Tendsto (fun i=>(Fintype.card (W i):ℝ)) atTop atTop)
    (P : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ)
    (hP : ∀ i G,0≤P i G) (hMass : ∀ i,∑ G,P i G≤1)
    (kept : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→Bool)
    (L : ℕ) (hL : 3≤L)
    (hKeep : ∀ i G,kept i G=true→actualStaticFullKeep L G=true) :
    let n (i : ℕ) : ℝ := Fintype.card (W i)
    let N (i : ℕ) := n i^2*Real.sqrt (n i)
    Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)|)/(N i)) atTop (𝓝 0) ∧
    Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>physicalNearDuplicates G.1 (physicalColorCenter G.1) L)/(N i)) atTop (𝓝 0) ∧
    ∀ j∈Finset.Icc 3 L,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>physicalStaleChordCount G.1 j)/N i) atTop (𝓝 0) := by
  classical
  let n (i : ℕ) : ℝ := Fintype.card (W i)
  let N (i : ℕ) := n i^2*Real.sqrt (n i)
  have hN : ∀ᶠ i in atTop,0<N i := by
    filter_upwards [hInf.eventually_gt_atTop (0:ℝ)] with i hi
    exact mul_pos (pow_pos hi _) (Real.sqrt_pos.mpr hi)
  have hBig : ∀ᶠ i in atTop,2≤n i ∧ 2≤n i^(1/16:ℝ) := by
    have h := ((tendsto_rpow_atTop (by norm_num : (1/16:ℝ)>0)).comp hInf).eventually_ge_atTop 2
    filter_upwards [hInf.eventually_ge_atTop (2:ℝ),h] with i hi hh
    exact ⟨hi,hh⟩
  have hD (F : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ) (hF : ∀ i G,0≤F i G) :
      ∀ᶠ i in atTop,0≤staticCommonGatedMoment (P i) (kept i) (F i)/N i := by
    filter_upwards [hN] with i hi
    exact div_nonneg (normalized_gatedMoment_nonneg (P i) (hP i) (kept i) (F i) (hF i)) hi.le
  have hMono (F : ∀ i,StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)→ℝ) (hF : ∀ i G,0≤F i G)
      (i : ℕ) (hi : 0≤N i) :
      staticCommonGatedMoment (P i) (kept i) (F i)/N i≤
        staticCommonGatedMoment (P i) (actualStaticFullKeep L) (F i)/N i :=
    div_le_div_of_nonneg_right
      (staticCommonGatedMoment_gate_mono (P i) (hP i) (kept i) (actualStaticFullKeep L) (hKeep i) (F i) (hF i)) hi
  constructor
  · let F (i) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) :=
      |physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)|
    have hF : ∀ i G,0≤F i G := fun _ _=>abs_nonneg _
    apply atTop_power_envelope hInf (1/64:ℝ) 116 (by norm_num) (hD F hF)
    filter_upwards [hBig,hN] with i hi hNi
    refine (hMono F hF i hNi.le).trans ?_
    simpa only [F,N,n,neg_div] using actualStaticFullKeep_cross (Nat.mod_lt _ (by decide)) L hL (P i) (hP i)
      (hMass i) hi.1 hi.2
  constructor
  · let F (i) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) :=
      physicalNearDuplicates G.1 (physicalColorCenter G.1) L
    have hF : ∀ i G,0≤F i G := by
      intro i G
      unfold F physicalNearDuplicates
      exact Finset.sum_nonneg (fun u _=>Finset.sum_nonneg (fun v _=>(abs_nonneg _).trans
        (physical_near_pair_replacement G.1 u v (physicalColorCenter G.1) L)))
    obtain ⟨C,_,hC⟩ := actualStaticFullKeep_near_family hInf P hP hMass L L hL le_rfl
    apply atTop_power_envelope hInf (3/8:ℝ) C (by norm_num) (hD F hF)
    filter_upwards [hC,hN] with i hi hNi
    refine (hMono F hF i hNi.le).trans ?_
    simpa only [F,N,n,neg_div] using hi.1
  · intro j hj
    let F (i) (G : StaticParityGraphType (W i) ((Fintype.card (W i)+1)%2)) := physicalStaleChordCount G.1 j
    have hF : ∀ i G,0≤F i G := by
      intro i G
      unfold F physicalStaleChordCount
      exact Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>Finset.sum_nonneg (fun _ _=>Nat.cast_nonneg _)))
    obtain ⟨C,_,hC⟩ := actualStaticFullKeep_near_family hInf P hP hMass L j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
    apply atTop_power_envelope hInf (3/8:ℝ) C (by norm_num) (hD F hF)
    filter_upwards [hC,hN] with i hi hNi
    refine (hMono F hF i hNi.le).trans ?_
    simpa only [F,N,n,neg_div] using hi.2

end JSP960.BookPrivateCavity.SameM

