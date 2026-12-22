module

public import BookPrivateCavitySameMStaticTrueDegreeGateNativeFiniteRow
public import TrueFourCycleIndependentOffFreshFiniteRegularTwoSided
@[expose] public section

namespace JSP960.BookPrivateCavity
open MeasureTheory Set Finset Filter intervalIntegral NormedSpace
open JSP960.BookPrivateCavity.SameM.DegreeEnergy JSP960.BookJointSurvival
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped ENNReal BigOperators Topology Classical
noncomputable section

theorem off_fresh_native_finite_regular_row_eq (g : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible g q) (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)]
    (n : ℕ) (e : CutEdge g) (Z : Finset Offer) (s : ℝ) :
    let C := physicalCatalog g T hT
    let K := degreeGateEdgeCatalog T
    let D := (C.offers e).filter (fun q=>q.1∈Z)
    (∏ q∈(K.offers e.1)\Z,
      (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) n e.1 q s).toReal)) =
      ∏ q∈(C.offers e)\D,(1-C.degGateDepth τ a n e q s) := by
  intro C K D
  have hOff : ((C.offers e)\D).image Subtype.val=(K.offers e.1)\Z := by
    ext q
    rw [←degree_gate_native_offers_image g T hT e, Finset.mem_sdiff]
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      obtain ⟨hJ,hOut⟩ := Finset.mem_sdiff.mp hj
      exact ⟨mem_image.mpr ⟨j,hJ,rfl⟩,fun h=>hOut (mem_filter.mpr ⟨hJ,h⟩)⟩
    · rintro ⟨h,hNot⟩
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨j,Finset.mem_sdiff.mpr ⟨hj,fun H=>hNot (mem_filter.mp H).2⟩,rfl⟩
  rw [←hOff,Finset.prod_image (fun _ _ _ _ h=>Subtype.ext h)]
  apply Finset.prod_congr rfl
  intro q hq
  rw [←degree_gate_native_branch_hit_transport g T hT τ a n e q s (mem_sdiff.mp hq).1]
  rfl

theorem off_fresh_native_finite_regular_row_calibration (g : Graph) (T : Finset Offer)
    (hT : ∀ q∈T,Eligible g q) (τ : CutFace T) (a : ℝ≥0∞) [Fact (a≤1)]
    {h r δ B P ε : ℝ} (hh : 0<h) (hr0 : 0<r) (hr : r≤1/4)
    (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P) (hε : 0<ε)
    (hSmall : degreeGateCavityError h (degreeGateNormHorizon h) r δ B P<r)
    (hSmallρ : 3*(8*degreeGateNormHorizon h/h)≤1/2) :
    let C := physicalCatalog g T hT
    let H := degree_gate_physical_catalog_incident g T hT
    let K := degreeGateEdgeCatalog T
    let η := degreeGateCavityError h (degreeGateNormHorizon h) r δ B P
    let ρ := 8*degreeGateNormHorizon h/h
    (∀ w∈Set.Icc 0 (degreeGateNormHorizon h), ‖exp ((-w) • (C.degreeGateIncidence H).transition h)‖≤P) →
    (∀ e,((C.offers e).card:ℝ)/h≤B) →
    (∀ e,|1-((C.offers e).card:ℝ)/h|≤δ) →
    ∃ N,∀ n≥N,∀ (e : CutEdge g) (Z : Finset Offer), Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      |(∏ q∈(K.offers e.1)\Z,(1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) n e.1 q t).toReal)) -
        Real.exp (-(Real.log (1+2*h*t)/2))| ≤
        ((1+6*ρ)*Real.exp η-1+ε)*Real.exp (-(Real.log (1+2*h*t)/2)) := by
  intro C H K η ρ hOp hCount hRow
  have hCard (e : CutEdge g) : ((C.offers e).card:ℝ)≤Fintype.card (CutFace T) := by
    exact_mod_cast Finset.card_le_univ (C.offers e)
  obtain ⟨M,hM⟩ := degree_gate_depth_map_limit C τ a (by positivity) hCard
  have hC := degree_gate_true_closed_window C H τ a (by positivity) hCard M hM
    hh hr0 hr hδ hB hP (degree_gate_physical_incidence_sparse g T hT τ a) hOp hCount hRow hSmall
  have hH := degree_gate_true_closed_sharp_hits C H τ a (by positivity) hCard M hM
    hh hr0 hr hδ hB hP (degree_gate_physical_incidence_sparse g T hT τ a) hOp hCount hRow hSmall
  have hρ : 0≤ρ := by dsimp [ρ]; exact div_nonneg (mul_nonneg (by norm_num)
    (degree_gate_normal_horizon_pos h hh).le) hh.le
  obtain ⟨N,hN⟩ := off_fresh_finite_regular_offpath_two_sided C τ a M hM hh hρ hSmallρ hε hC.2
    (fun s hs e q hq=>by
      obtain ⟨hl,hu⟩ := hH s hs ⟨(e,q),hq⟩
      exact ⟨hl,hu.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hs.2 (by norm_num)) hh.le)⟩)
  refine ⟨N,?_⟩
  intro n hn e Z hZ t ht
  let D := (C.offers e).filter (fun q=>q.1∈Z)
  have hD : D.card≤3 := by
    have he : (D.image Subtype.val).card=D.card :=
      Finset.card_image_of_injective _ Subtype.val_injective
    have hsub : D.image Subtype.val⊆Z := by
      intro q hq
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hq
      exact (mem_filter.mp hj).2
    rw [←he]
    exact (Finset.card_le_card hsub).trans hZ
  rw [off_fresh_native_finite_regular_row_eq g T hT τ a n e Z t]
  exact hN n hn e D (filter_subset _ _) hD t ht

#print axioms off_fresh_native_finite_regular_row_calibration
end
end JSP960.BookPrivateCavity
