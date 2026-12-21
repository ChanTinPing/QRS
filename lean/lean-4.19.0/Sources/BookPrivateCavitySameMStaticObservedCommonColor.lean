module

public import BookPrivateCavitySameMStaticObservedFarEndpoint
public import BookPrivateCavitySameMStaticFiniteMoments
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM
open Filter Reservoir
open scoped BigOperators Topology
variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def staticActualComp {k : ℕ} (G : StaticParityGraphType V k) : (V⊕Bool)→(V⊕Bool)→(V⊕Bool)→(V⊕Bool) :=
  fun u v=>physicalXorComp G.1 u v G.2.1 G.2.2.1

theorem staticActualComp_edge {k : ℕ} (G : StaticParityGraphType V k) (u v x y : V⊕Bool)
    (h : y∈xorNeighborhood G.1 u v x) :
    staticActualComp G u v x=staticActualComp G u v y :=
  (physicalXorComp_iff G.1 u v G.2.1 G.2.2.1 x y).mpr
    (SimpleGraph.Adj.reachable (show (physicalXorGraph G.1 u v G.2.1 G.2.2.1).Adj x y from h))

theorem staticCommonGatedMoment_add {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (kept : StaticParityGraphType V k→Bool) (f g : StaticParityGraphType V k→ℝ) :
    staticCommonGatedMoment P kept (fun G=>f G+g G)=
      staticCommonGatedMoment P kept f+staticCommonGatedMoment P kept g := by
  unfold staticCommonGatedMoment
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro G _
  cases h : kept G <;> simp [h,mul_add]

theorem staticCommon_abs_le_true_L2 {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (hTot : ∑ G,P G=1)
    (kept : StaticParityGraphType V k→Bool) (f : StaticParityGraphType V k→ℝ) :
    staticCommonGatedMoment P kept (fun G=>|f G|)≤
      Real.sqrt (finiteWeightedMean P (fun G=>(f G)^2)) := by
  refine le_trans ?_ (finiteWeightedMean_abs_bound P hP hTot f)
  unfold staticCommonGatedMoment finiteWeightedMean
  apply Finset.sum_le_sum
  intro G _
  cases h : kept G
  · simpa only [h,if_false,Bool.false_eq_true] using (mul_nonneg (hP G) (abs_nonneg (f G)))
  · simp only [h,if_true]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    exact min_le_left _ _

noncomputable def staticCommonColorLead {k : ℕ} (G : StaticParityGraphType V k) : ℝ :=
  physicalColorCenter G.1*forcedPathCount G.1 1+forcedPathCount G.1 2

theorem static_common_color_gap_budget {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (kept : StaticParityGraphType V k→Bool)
    (N : ℝ) (hN : 0<N) (L : ℕ) (hL : 2≤L) :
    staticCommonGatedMoment P kept (fun G=>|4*physicalFullColor G.1-staticCommonColorLead G| /N) ≤
      (staticCommonGatedMoment P kept (fun G=>physicalNearDuplicates G.1 (physicalColorCenter G.1) L) +
      staticCommonGatedMoment P kept (fun G=>physicalFarWeights G.1 (physicalColorCenter G.1) L (staticActualComp G)) +
      staticCommonGatedMoment P kept (fun G=>|physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)|) +
      staticCommonGatedMoment P kept (fun G=>|lengthTwoFreshCentered G.1 (physicalColorCenter G.1)|) +
      staticCommonGatedMoment P kept (fun G=>|longFinitePathCentered G.1 (physicalColorCenter G.1) L|))/N := by
  have hCore (G : StaticParityGraphType V k) := physical_Ball_four_error G.1 (physicalColorCenter G.1)
    L hL (staticActualComp G) (staticActualComp_edge G) G.2.2.2.1 G.2.1 G.2.2.1
  refine (staticCommonGatedMoment_mono P hP kept _ (fun G=>
      (physicalNearDuplicates G.1 (physicalColorCenter G.1) L +
      physicalFarWeights G.1 (physicalColorCenter G.1) L (staticActualComp G) +
      |physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)| +
      |lengthTwoFreshCentered G.1 (physicalColorCenter G.1)| +
      |longFinitePathCentered G.1 (physicalColorCenter G.1) L|)/N) ?_).trans_eq ?_
  · intro G _
    apply div_le_div_of_nonneg_right _ hN.le
    unfold physicalFullColor staticCommonColorLead
    rw [mul_comm (4:ℝ),div_mul_cancel₀ _ (by norm_num : (4:ℝ)≠0)]
    exact hCore G
  · simp only [div_eq_inv_mul,staticCommonGatedMoment_mul,staticCommonGatedMoment_add]

theorem static_common_lead_true_L2_budget {k : ℕ} (P : StaticParityGraphType V k→ℝ)
    (hP : ∀ G,0≤P G) (hTot : ∑ G,P G=1) (kept : StaticParityGraphType V k→Bool)
    (hKeep : ∀ G,kept G=true→|physicalColorCenter G.1|≤1) (N b : ℝ) :
    staticCommonGatedMoment P kept (fun G=>|staticCommonColorLead G/N-4*b^5|)≤
      Real.sqrt (finiteWeightedMean P (fun G=>(forcedPathCount G.1 1/N-2*b^3)^2)) +
      |2*b^3| * Real.sqrt (finiteWeightedMean P (fun G=>(physicalColorCenter G.1-b^2)^2)) +
      Real.sqrt (finiteWeightedMean P (fun G=>(forcedPathCount G.1 2/N-2*b^5)^2)) := by
  let f₁ (G : StaticParityGraphType V k) := forcedPathCount G.1 1/N-2*b^3
  let fm (G : StaticParityGraphType V k) := physicalColorCenter G.1-b^2
  let f₂ (G : StaticParityGraphType V k) := forcedPathCount G.1 2/N-2*b^5
  refine (staticCommonGatedMoment_mono P hP kept _ (fun G=>|f₁ G|+|2*b^3| * |fm G|+|f₂ G|) ?_).trans ?_
  · intro G hG
    have he : staticCommonColorLead G/N-4*b^5 =
        (physicalColorCenter G.1 *f₁ G+(2*b^3)*fm G)+f₂ G := by
      unfold f₁ fm f₂ staticCommonColorLead
      ring
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add_right ((abs_add_le _ _).trans ?_) _)
    simp only [abs_mul]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) (hKeep G hG)) _
  simp only [staticCommonGatedMoment_add,staticCommonGatedMoment_mul]
  exact add_le_add (add_le_add (staticCommon_abs_le_true_L2 P hP hTot kept f₁)
    (mul_le_mul_of_nonneg_left (staticCommon_abs_le_true_L2 P hP hTot kept fm) (abs_nonneg _)))
    (staticCommon_abs_le_true_L2 P hP hTot kept f₂)

theorem staticCommon_normalizedColor_gap_vanish
    {W : ℕ→Type*} [∀ i,Fintype (W i)] [∀ i,DecidableEq (W i)]
    (k : ℕ→ℕ) (P : ∀ i,StaticParityGraphType (W i) (k i)→ℝ)
    (hP : ∀ i G,0≤P i G) (kept : ∀ i,StaticParityGraphType (W i) (k i)→Bool)
    (N : ℕ→ℝ) (hN : ∀ᶠ i in atTop,0<N i)
    (hCross : Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|physicalCrossTotal G.1 (physicalColorCenter G.1) (staticActualComp G)|)/(N i)) atTop (𝓝 0))
    (hFresh : Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|lengthTwoFreshCentered G.1 (physicalColorCenter G.1)|)/(N i)) atTop (𝓝 0))
    (hLong : ∀ L≥2,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|longFinitePathCentered G.1 (physicalColorCenter G.1) L|)/(N i)) atTop (𝓝 0))
    (hDup : ∀ L≥2,Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>physicalNearDuplicates G.1 (physicalColorCenter G.1) L)/(N i)) atTop (𝓝 0))
    (hFar : ∀ ε>0,∃ L≥2,∀ᶠ i in atTop,staticCommonGatedMoment (P i) (kept i)
      (fun G=>physicalFarWeights G.1 (physicalColorCenter G.1) L (staticActualComp G))/(N i)≤ε) :
    Tendsto (fun i=>staticCommonGatedMoment (P i) (kept i)
      (fun G=>|4*physicalFullColor G.1-staticCommonColorLead G| / N i)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hε' : (0:ℝ)<ε/6 := by positivity
  obtain ⟨L,hL,hFar⟩ := hFar (ε/6) hε'
  filter_upwards [hN,hFar,hCross.eventually_lt_const hε',hFresh.eventually_lt_const hε',
    (hLong L hL).eventually_lt_const hε',(hDup L hL).eventually_lt_const hε'] with i hNi hA hB hC hD hE
  have h0 : 0≤staticCommonGatedMoment (P i) (kept i)
      (fun G=>|4*physicalFullColor G.1-staticCommonColorLead G| / N i) := by
    refine (staticCommonGatedMoment_mono (P i) (hP i) (kept i) (fun _=>0) _
      (fun G _=>div_nonneg (abs_nonneg _) hNi.le)).trans_eq' ?_
    simp [staticCommonGatedMoment]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg h0]
  have h := static_common_color_gap_budget (P i) (hP i) (kept i) (N i) hNi L hL
  simp only [add_div] at h
  linarith

end JSP960.BookPrivateCavity.SameM
