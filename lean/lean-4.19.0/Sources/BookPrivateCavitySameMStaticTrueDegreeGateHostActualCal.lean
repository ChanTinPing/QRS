module

public import BookPrivateCavitySameMStaticTrueDegreeGateNativeFiniteRow
public import BookPrivateCavitySameMStaticTrueDegreeGateHostNativeCoefficient
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Filter Set NormedSpace JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival
open scoped Classical BigOperators ENNReal Topology
noncomputable section

theorem degree_gate_transition_eq_private {E T : Type} [DecidableEq T] [Fintype E] [Fintype T]
    (C : Catalog (E:=E) (T:=T))
    (h₁ h₂ : ∀ e q,q∈C.offers e→q∈C.offers (C.left e q) ∧ q∈C.offers (C.right e q))
    (h : ℝ) :
    (C.degreeGateIncidence h₁).transition h = (C.toPrivateIncidence h₂).transition h := by
  ext z e
  rw [PrivateIncidence.transition_apply,PrivateIncidence.transition_apply]
  simp [Catalog.degreeGateIncidence,Catalog.toPrivateIncidence,Catalog.attachAt,Finset.map_eq_image]
  rfl

theorem degree_gate_physical_gate_transition (G : Graph) (T : Finset Offer)
    (hT : ∀ t∈T, Eligible G t) (h : ℝ) :
    ((physicalCatalog G T hT).degreeGateIncidence (degree_gate_physical_catalog_incident G T hT)).transition h =
      physicalTransition G T hT h := by
  unfold physicalTransition
  exact degree_gate_transition_eq_private _ _ _ _

theorem degree_gate_physical_offers_card_exact (G : Graph) (T : Finset Offer)
    (hT : ∀ t∈T, Eligible G t) (e : CutEdge G) :
    ((physicalCatalog G T hT).offers e).card = (edgeHitChoices T e.val).card := by
  rw [←Finset.card_image_of_injective _ (Subtype.val_injective : Function.Injective (Subtype.val : CutFace T→Offer)),
    degree_gate_native_offers_image G T hT e]
  congr 1
  ext t
  simp [edgeHitChoices,degreeGateEdgeCatalog,cutCatalog]

theorem degree_gate_physical_finite_cal (N : ℕ) (G : Graph) (a : ℝ≥0∞) [Fact (a≤1)]
    {h r δ B P ε : ℝ} (hh : 0<h) (hr0 : 0<r) (hr : r≤1/4)
    (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P) (hε : 0<ε)
    (hSmall : degreeGateCavityError h (degreeGateNormHorizon h) r δ B P<r)
    (hSmallρ : 3*(8*degreeGateNormHorizon h/h)≤1/2) :
    let T := liveProposals (physicalCompleteOffers N) G
    let hT : ∀ t∈T, Eligible G t := fun _ ht=>(mem_filter.mp ht).2
    let η := degreeGateCavityError h (degreeGateNormHorizon h) r δ B P
    let ρ := 8*degreeGateNormHorizon h/h
    (∀ w∈Set.Icc 0 (degreeGateNormHorizon h), ‖exp ((-w) • physicalTransition G T hT h)‖≤P) →
    (∀ e : CutEdge G,((edgeHitChoices T e.val).card:ℝ)/h≤B) →
    (∀ e : CutEdge G,|1-((edgeHitChoices T e.val).card:ℝ)/h|≤δ) →
    ∃ q : ℕ, DegreeGatePhysicalRowCal N q G a h ((1+6*ρ)*Real.exp η+ε) := by
  intro T hT η ρ hOp hCount hRow
  have hEach (τ : CutFace T) : ∃ q : ℕ,
      ∀ j≥q,∀ (e : CutEdge G) (Z : Finset Offer), Z.card≤3→∀ t∈Set.Icc (0:ℝ) 1,
      (∏ x∈((degreeGateEdgeCatalog T).offers e.1)\Z,(1-(degreeGateEdgeCatalog T).gatedBranchLaw
        (degreeGateFixedTypeClock τ.1 a) j e.1 x ((degreeGateEdgeCatalog T).gatedHit j e.1 x t)).toReal)
      ≤ ((1+6*ρ)*Real.exp η+ε)*degreeGateModelQ h t := by
    have H := degree_gate_actual_finite_row_calibration G T hT τ a hh hr0 hr hδ hB hP hε
      hSmall hSmallρ
    change (∀ w∈Set.Icc 0 (degreeGateNormHorizon h), ‖exp ((-w) •
      ((physicalCatalog G T hT).degreeGateIncidence (degree_gate_physical_catalog_incident G T hT)).transition h)‖≤P) →
      _ at H
    rw [degree_gate_physical_gate_transition G T hT h] at H
    obtain ⟨q,hQ⟩ := H hOp
      (fun e=>by rw [degree_gate_physical_offers_card_exact]; exact hCount e)
      (fun e=>by rw [degree_gate_physical_offers_card_exact]; exact hRow e)
    exact ⟨q,fun j hj e Z hZ t ht=>hQ j hj e Z hZ t ht⟩
  refine ⟨(univ : Finset (CutFace T)).sup (fun τ=>(hEach τ).choose),?_⟩
  intro τ ht j hj e Z hZ t ht'
  let τ' : CutFace T := ⟨τ,ht⟩
  have hLe : (hEach τ').choose ≤ j := (Finset.le_sup (f:=fun τ=>(hEach τ).choose) (mem_univ τ')).trans hj
  exact (hEach τ').choose_spec j hLe e Z hZ t ht'

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
