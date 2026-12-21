module

public import TrueFourCycleIndependentOffFreshFiniteRegularAtDepth
public import TrueFourCycleIndependentOffFreshJointUniformPhysicalCalibration
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Filter Finset Set MeasureTheory NormedSpace
open JSP960.BookPrivateCavity JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical Topology BigOperators ENNReal
noncomputable section

/-- Uniform over the whole dial and over EVERY physical marked type.
A single depth works for all signed cells at a fixed host; this is
essential before integrating the dial or summing the physical types. -/
theorem off_fresh_joint_uniform_all_dials
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q)
    {h r δ B P ε : ℝ} (hh : 0<h) (hr0 : 0<r) (hr : r≤1/4)
    (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P) (hε : 0<ε)
    (hSmall : degreeGateCavityError h (degreeGateNormHorizon h) r δ B P<r)
    (hSmallρ : 3*(8*degreeGateNormHorizon h/h)≤1/2) :
    let C := physicalCatalog g T hT
    let H := degree_gate_physical_catalog_incident g T hT
    let K := degreeGateEdgeCatalog T
    let S := degreeGateNormHorizon h
    let η := degreeGateCavityError h S r δ B P
    let ρ := 8*S/h
    (∀ w∈Icc 0 S,‖exp ℝ ((-w) • (C.degreeGateIncidence H).transition h)‖≤P) →
    (∀ e,((C.offers e).card:ℝ)/h≤B) →
    (∀ e,|1-((C.offers e).card:ℝ)/h|≤δ) →
    ∃ N,∀ j≥N,∀ (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)],
      (∀ (e : CutEdge g) (Z : Finset Offer), Z.card≤3→∀ t∈Icc (0:ℝ) 1,
        |(∏ q∈(K.offers e.1)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q t).toReal))-
            degreeGateModelQ h t|≤((1+6*ρ)*Real.exp η-1+ε)*degreeGateModelQ h t) ∧
      (∀ (e : CutEdge g) (q : CutFace T), q∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q.1 t).toReal≤ρ+ε) := by
  intro C H K S η ρ hOp hCount hForce
  let B₀ := (Fintype.card (CutFace T):ℝ)
  have hB₀ : 0≤B₀ := by positivity
  have hCard (e : CutEdge g) : ((C.offers e).card:ℝ)≤B₀ := by
    dsimp [B₀]
    exact_mod_cast Finset.card_le_univ (C.offers e)
  let I := CutFace T × {a : ℝ≥0∞ // a≤1}
  let F (i : I) (j : ℕ) : C(ClockWindow,(CutEdge g×CutFace T)→ℝ) := by
    letI : Fact (i.2.1≤1) := ⟨i.2.2⟩
    exact C.degreeGateDepthMap i.1 i.2.1 j
  have hL (i : I) : ∃ M,Tendsto (F i) atTop (𝓝 M) := by
    letI : Fact (i.2.1≤1) := ⟨i.2.2⟩
    exact degree_gate_depth_map_limit C i.1 i.2.1 hB₀ hCard
  choose M hM using hL
  let b (j : ℕ) := (2*B₀)^j/(Nat.factorial (j+1):ℝ)
  have hStep (i : I) (j : ℕ) : dist (F i j) (F i (j+1))≤b j := by
    letI : Fact (i.2.1≤1) := ⟨i.2.2⟩
    exact degree_gate_depth_map_dist C i.1 i.2.1 hB₀ hCard j
  let θ := ε*Real.exp (-S)/(B₀+1)
  have hθ : 0<θ := div_pos (mul_pos hε (Real.exp_pos _)) (by positivity)
  have hθ' : θ≤ε := by
    have hS := (degree_gate_normal_horizon_pos h hh).le
    apply (div_le_iff₀ (show 0<B₀+1 by positivity)).mpr
    have hE := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hS)
    exact (mul_le_mul_of_nonneg_left hE hε.le).trans
      (mul_le_mul_of_nonneg_left (by linarith) hε.le)
  obtain ⟨N,hN⟩ := off_fresh_uniform_depth_from_summable F M b
    (fun j=>by dsimp [b]; positivity) (summable_depthBound hB₀) hStep hM θ hθ
  refine ⟨N,?_⟩
  intro j hj τ a ha
  letI : Fact (a≤1) := ha
  let i : I := ⟨τ,⟨a,ha.out⟩⟩
  have hConv : Tendsto (C.degreeGateDepthMap τ a) atTop (𝓝 (M i)) := hM i
  have hNear : dist (C.degreeGateDepthMap τ a j) (M i)≤θ := hN j hj i
  have hWin := degree_gate_true_closed_window C H τ a hB₀ hCard (M i) hConv hh hr0 hr
    hδ hB hP (degree_gate_physical_incidence_sparse g T hT τ a) hOp hCount hForce hSmall
  have hHit := degree_gate_true_closed_sharp_hits C H τ a hB₀ hCard (M i) hConv hh hr0 hr
    hδ hB hP (degree_gate_physical_incidence_sparse g T hT τ a) hOp hCount hForce hSmall
  have hρ₀ : 0≤ρ := by
    dsimp [ρ]
    exact div_nonneg (mul_nonneg (by norm_num) (degree_gate_normal_horizon_pos h hh).le) hh.le
  constructor
  · intro e Z hZ t ht
    let D := (C.offers e).filter (fun q=>q.1∈Z)
    have hD : D.card≤3 := by
      have he : (D.image Subtype.val).card=D.card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      have hsub : D.image Subtype.val⊆Z := by
        intro q hq
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hq
        exact (mem_filter.mp hw).2
      rw [←he]
      exact (Finset.card_le_card hsub).trans hZ
    rw [off_fresh_native_finite_regular_row_eq g T hT τ a j e Z t]
    exact off_fresh_finite_regular_offpath_at_depth C τ a (M i) hh hρ₀ hSmallρ hε hWin.2
      (fun s hs e q hq=>by
        obtain ⟨hl,hu⟩ := hHit s hs ⟨(e,q),hq⟩
        exact ⟨hl,hu.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hs.2 (by norm_num)) hh.le)⟩)
      j hNear e D (filter_subset _ _) hD t ht
  · intro e q hq t ht
    let s := Real.log (1+2*h*t)/2
    obtain ⟨hs,hst⟩ := degree_gate_normal_log_clock h t hh ht
    have hSim : |C.degGateDepth τ a j e q t-degreeGateNormalHit (M i) h e q s|≤θ := by
      unfold degreeGateNormalHit
      rw [hst,extendMap,clipTime_of_mem ht]
      change |(C.degreeGateDepthMap τ a j ⟨t,ht⟩) (e,q)-M i ⟨t,ht⟩ (e,q)|≤θ
      rw [←Real.dist_eq]
      exact (pointwise_dist_le (C.degreeGateDepthMap τ a j) (M i) ⟨t,ht⟩ e q).trans hNear
    rw [←degree_gate_native_branch_hit_transport g T hT τ a j e q t hq]
    change C.degGateDepth τ a j e q t ≤ _
    have hUp := (hHit s hs ⟨(e,q),hq⟩).2.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hs.2 (by norm_num)) hh.le)
    linarith only [(abs_le.mp hSim).2,hUp,hθ']

#print axioms off_fresh_joint_uniform_all_dials
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
