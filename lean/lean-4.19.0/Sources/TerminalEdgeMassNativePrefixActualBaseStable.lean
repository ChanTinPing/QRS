module

public import TerminalEdgeMassNativePrefixBaseMeanQuant
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set MeasureTheory intervalIntegral
open JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Topology BigOperators Classical
noncomputable section

set_option maxHeartbeats 850000 in
theorem degree_gate_actual_signed_base_log_mean (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S δ Z₀ ε : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (hδ : 0≤δ) (hZ : 0≤Z₀) (hε : 0≤ε) (hε' : ε≤1/2) (hL : 2*Z₀+6*ε≤1)
    (hRow : ∀ e∈g.toFinset,|degreeGateIncDegree T e/h-1|≤δ) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let z := fun t=>degreeGateLiftCutEdge g (fun i=>(Z t i).v 0)
    let y := fun t=>degreeGateLiftCutFace g T (fun i q=>(Y t i q).v 0)
    (∀ t∈Set.Ioo 0 S,∀ e∈g.toFinset,|z t e|≤Z₀) →
    (∀ t∈Set.Ioo 0 S,∀ q∈T,∀ e∈q.edges.toFinset,|y t e q|≤ε) →
    ∀ t∈Set.Icc 0 S,|∑ e∈g.toFinset,z t e|≤
      (|(g.toFinset.card:ℝ)-3*(T.card:ℝ)/h|+
        (3*(T.card:ℝ)/h)*((2*Z₀+6*ε)^2+6*ε)+2*(g.toFinset.card:ℝ)*δ*Z₀)/2 := by
  intro C Z Y z y hBoundz hBoundy
  let P (t : ℝ) (q : Offer) (e : Edge) :=
    Real.exp (degreeGateAmbientFaceLog (z t) q-z t e)/degreeGateFaceDenom (y t) q
  let Zsum (t : ℝ) := ∑ e∈g.toFinset,z t e
  let F (t : ℝ) := (g.toFinset.card:ℝ)-(∑ q∈T,∑ e∈q.edges.toFinset,P t q e)/h+2*Zsum t
  have hCont : Continuous Zsum := by
    apply continuous_finsetSum
    intro e he
    let e₀ : CutEdge g := ⟨e,he⟩
    have hJ := degree_gate_parameter_clamped_log_joint C τ M hM h S hh hS hCut e₀
    have hV : Continuous (fun p : ℝ×ℝ=>(Z p.2 e₀).v p.1) := hJ.1
    have hPair : Continuous (fun u : ℝ=>((0:ℝ),u)) := continuous_const.prodMk continuous_id
    have H : Continuous ((fun p : ℝ×ℝ=>(Z p.2 e₀).v p.1) ∘ (fun u : ℝ=>((0:ℝ),u))) := hV.comp hPair
    simpa only [z,degreeGateLiftCutEdge,dite_eq_left he] using! H
  have hInit : Zsum 0=0 := by
    have H := degree_gate_parameter_actual_flow C τ M hM h S hh hS hCut
      (fun i q hq=>degree_gate_physical_catalog_incident g T hw i q hq) 0 (show (0:ℝ)∈Set.Icc 0 S from ⟨le_rfl,hS⟩)
    apply sum_eq_zero
    intro e he
    have H₀ := (H.1 ⟨e,he⟩).1 (show (0:ℝ)∈Set.Icc 0 1 by simp)
    change (Z 0 ⟨e,he⟩).v 0=∫ _ in (0:ℝ)..0, _ at H₀
    simpa only [z,degreeGateLiftCutEdge,dite_eq_left he,intervalIntegral.integral_same] using H₀
  have hODE (t : ℝ) (ht : t∈Set.Ioo 0 S) : HasDerivAt Zsum (-2*Zsum t+F t) t := by
    have H := degree_gate_physical_base_mean_deriv g T hw τ M hM h S hh hS hCut t ht
    have hEq : -2*Zsum t+F t=(g.toFinset.card:ℝ)-(∑ q∈T,∑ e∈q.edges.toFinset,P t q e)/h := by
      dsimp only [F]
      ring
    rw [hEq]
    exact H
  have hE (t : ℝ) (ht : t∈Set.Ioo 0 S) :
      |F t|≤|(g.toFinset.card:ℝ)-3*(T.card:ℝ)/h|+
        (3*(T.card:ℝ)/h)*((2*Z₀+6*ε)^2+6*ε)+2*(g.toFinset.card:ℝ)*δ*Z₀ :=
    degree_gate_actual_base_force_log_envelope g T hw h δ Z₀ ε hh hδ hZ hε hε' hL (z t) (y t)
      (hBoundz t ht) (hBoundy t ht) hRow
  exact degree_gate_scalar_damped_symmetric Zsum F S _ hS (by positivity) hCont.continuousOn hInit hODE hE

#print axioms degree_gate_actual_signed_base_log_mean
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
