module

public import TrueFourCycleIndependentOffFreshNativeAtomCount
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset MeasureTheory Set Filter JSP960.BookPrivateCavity
open JSP960.TerminalInvariants JSP960.RemovalProcess
open scoped Classical ENNReal BigOperators
noncomputable section

/-- One depth cutoff serves all visited regular rows and both named
terminal hits for a fixed physical catalogue and dial. This is not
two independently sampled favourable phases. -/
theorem off_fresh_joint_uniform_physical_calibration
    (g : Graph) (T : Finset Offer) (hT : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (a : ℝ≥0∞) [Fact (a≤1)] {h r δ B P ε : ℝ}
    (hh : 0<h) (hr0 : 0<r) (hr : r≤1/4)
    (hδ : 0≤δ) (hB : 0≤B) (hP : 0≤P) (hε : 0<ε)
    (hSmall : degreeGateCavityError h (degreeGateNormHorizon h) r δ B P<r)
    (hSmallρ : 3*(8*degreeGateNormHorizon h/h)≤1/2) :
    let C := physicalCatalog g T hT
    let H := degree_gate_physical_catalog_incident g T hT
    let K := degreeGateEdgeCatalog T
    let η := degreeGateCavityError h (degreeGateNormHorizon h) r δ B P
    let ρ := 8*degreeGateNormHorizon h/h
    (∀ w∈Icc 0 (degreeGateNormHorizon h),
      ‖NormedSpace.exp ℝ ((-w) • (C.degreeGateIncidence H).transition h)‖≤P) →
    (∀ e,((C.offers e).card:ℝ)/h≤B) →
    (∀ e,|1-((C.offers e).card:ℝ)/h|≤δ) →
    ∃ N,∀ j≥N,
      (∀ (e : CutEdge g) (Z : Finset Offer), Z.card≤3→∀ t∈Icc (0:ℝ) 1,
        |(∏ q∈(K.offers e.1)\Z,
          (1-(K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q t).toReal))-
            degreeGateModelQ h t| ≤ ((1+6*ρ)*Real.exp η-1+ε)*degreeGateModelQ h t) ∧
      (∀ (e : CutEdge g) (q : CutFace T), q∈C.offers e→∀ t∈Icc (0:ℝ) 1,
        (K.gatedRegularHit (degreeGateFixedTypeClock τ.1 a) j e.1 q.1 t).toReal≤ρ+ε) := by
  intro C H K η ρ hOp hCount hForce
  obtain ⟨N₁,h₁⟩ := off_fresh_native_finite_regular_row_calibration g T hT τ a hh hr0 hr
    hδ hB hP hε hSmall hSmallρ hOp hCount hForce
  obtain ⟨N₂,h₂⟩ := off_fresh_native_finite_named_hit_calibration g T hT τ a hh hr0 hr
    hδ hB hP hε hSmall hOp hCount hForce
  refine ⟨max N₁ N₂,fun j hj=>⟨?_,?_⟩⟩
  · exact h₁ j ((le_max_left _ _).trans hj)
  · exact h₂ j ((le_max_right _ _).trans hj)

#print axioms off_fresh_joint_uniform_physical_calibration
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
