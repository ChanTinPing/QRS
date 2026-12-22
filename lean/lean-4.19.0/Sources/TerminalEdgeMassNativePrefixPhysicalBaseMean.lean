module

public import TerminalEdgeMassNativePrefixBaseMeanForce
public import TerminalEdgeMassNativePrefixWeightedPhysicalODE
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Topology BigOperators Classical
noncomputable section

theorem degree_gate_physical_base_mean_deriv (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (s : ℝ) (hs : s∈Set.Ioo 0 S) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let z := fun t=>degreeGateLiftCutEdge g (fun i=>(Z t i).v 0)
    let y := degreeGateLiftCutFace g T (fun i q=>(Y s i q).v 0)
    let P (q : Offer) (e : Edge) := Real.exp (degreeGateAmbientFaceLog (z s) q-z s e)/degreeGateFaceDenom y q
    HasDerivAt (fun t=>∑ e∈g.toFinset,z t e)
      ((g.toFinset.card:ℝ)-(∑ q∈T,∑ e∈q.edges.toFinset,P q e)/h) s := by
  intro C Z Y z y P
  have hF := (degree_gate_parameter_clamped_value_flow C τ M hM 0 (by simp) h S hh hS hCut
    (fun i q hq=>degree_gate_physical_catalog_incident g T hw i q hq) s hs).1
  let F (e : Edge) := if he : e∈g.toFinset then (C.degreeGateParameterLogForce τ (Z s) (Y s) h ⟨e,he⟩).v 0 else 0
  have hE (e : Edge) (he : e∈g.toFinset) : HasDerivAt (fun t=>z t e) (F e) s := by
    simpa only [z,F,degreeGateLiftCutEdge,dite_eq_left he] using hF ⟨e,he⟩
  have hSum : HasDerivAt (fun t=>∑ e∈g.toFinset,z t e) (∑ e∈g.toFinset,F e) s :=
    HasDerivAt.fun_sum (fun e he=>hE e he)
  have hEforce (e : Edge) (he : e∈g.toFinset) :
      F e=1-(∑ q∈T.filter (fun q=>e∈q.edges),P q e)/h := by
    let e₀ : CutEdge g := ⟨e,he⟩
    have hY (i : CutEdge g) (q : CutFace T) : (Y s i q).v 0<1 :=
      degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut s i q 0
    have H := degree_gate_lifted_physical_force_eq g T hw τ (Z s) (Y s) 0 h (by simp) e₀ hY
    simp only [F,dite_eq_left he,P]
    simpa only [degreeGateAttenuation,mul_zero,sub_zero,ite_self,one_mul] using H
  have hQsum :
      (∑ e∈g.toFinset,∑ q∈T.filter (fun q=>e∈q.edges),P q e) =
        ∑ q∈T,∑ e∈q.edges.toFinset,P q e := by
    simp only [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    rw [←sum_filter]
    apply sum_congr _ (fun _ _=>rfl)
    ext e
    simp only [mem_filter,List.mem_toFinset]
    exact ⟨And.right,fun he=>⟨eligible_iff_edges.mp (hw q hq) e he,he⟩⟩
  have hAll : (∑ e∈g.toFinset,F e) =
      (g.toFinset.card:ℝ)-(∑ q∈T,∑ e∈q.edges.toFinset,P q e)/h := by
    rw [sum_congr rfl hEforce,sum_sub_distrib,←sum_div,hQsum,Finset.sum_const,nsmul_eq_mul,mul_one]
  rwa [hAll] at hSum

#print axioms degree_gate_physical_base_mean_deriv
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
