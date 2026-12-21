module

public import TerminalEdgeMassNativePrefixGatedODE
public import BookPrivateCavitySameMStaticTrueDegreeGateParameterClampedFlow
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedTypedIncidence
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedPhysicalWeight
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset Filter Set JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.BookPrivateCavity
open JSP960.BookJointSurvival
open scoped Classical BigOperators Topology ENNReal
noncomputable section

def degreeGateLiftCutEdge (g : Graph) (Z : CutEdge g→ℝ) (e : Edge) : ℝ :=
  if h : e∈g.toFinset then Z ⟨e,h⟩ else 0

def degreeGateLiftCutFace (g : Graph) (T : Finset Offer)
    (Y : CutEdge g→CutFace T→ℝ) (e : Edge) (q : Offer) : ℝ :=
  degreeGateLiftCutEdge g (fun i=>if h : q∈T then Y i ⟨q,h⟩ else 0) e

set_option maxHeartbeats 950000 in
theorem degree_gate_lifted_physical_force_eq (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (a h : ℝ) (ha : a∈Icc (0:ℝ) 1) (e : CutEdge g) (hY : ∀ i q,(Y i q).v a<1) :
    let C := physicalCatalog g T hw
    let W := degreeGateLiftCutEdge g (fun i=>(Z i).v a)
    let U := degreeGateLiftCutFace g T (fun i q=>(Y i q).v a)
    (C.degreeGateParameterLogForce τ Z Y h e).v a =
      1-(∑ q∈T.filter (fun q=>e.val∈q.edges),degreeGateAttenuation a e.val q τ.val*
        Real.exp (degreeGateAmbientFaceLog W q-W e.val)/degreeGateFaceDenom U q)/h := by
  intro C W U
  rw [degree_gate_parameter_logForce_value C τ Z Y a h ha e hY,
    ←degree_gate_physical_offer_support_sum g T hw e
      (fun q=>degreeGateAttenuation a e.val q τ.val*
        Real.exp (degreeGateAmbientFaceLog W q-W e.val)/degreeGateFaceDenom U q)]
  congr 2
  apply sum_congr rfl
  intro q hq
  let l := C.left e q
  let r := C.right e q
  have H := degree_gate_physical_triangle_labelled g T hw e q hq
  change q.val.edges.toFinset={e.val,l.val,r.val} ∧ e≠l ∧ e≠r ∧ l≠r at H
  have heL : e.val≠l.val := fun hh=>H.2.1 (Subtype.ext hh)
  have heR : e.val≠r.val := fun hh=>H.2.2.1 (Subtype.ext hh)
  have hLR : l.val≠r.val := fun hh=>H.2.2.2 (Subtype.ext hh)
  have hW (i : CutEdge g) : W i.val=(Z i).v a := dif_pos i.property
  have hU (i : CutEdge g) : U i.val q.val=(Y i q).v a := by
    dsimp [U,degreeGateLiftCutFace,degreeGateLiftCutEdge]
    rw [dif_pos i.property,dif_pos q.property]
  have hK : C.degreeGateChildWeight τ (.ofReal a) e q=degreeGateAttenuation a e.val q.val τ.val := by
    rw [←degree_gate_parameter_weight_value C τ a ha e q,
      degree_gate_physical_weight_is_affine g T hw τ e q hq]
    unfold DegreeGateParameterJet.affine degreeGateAttenuation
    split_ifs <;> ring
  change C.degreeGateChildWeight τ (.ofReal a) e q *
    cavityFaceWeight ((Z l).v a) ((Z r).v a) ((Y e q).v a) ((Y l q).v a) ((Y r q).v a) = _
  have hLog : degreeGateAmbientFaceLog W q.val-W e.val=(Z l).v a+(Z r).v a := by
    unfold degreeGateAmbientFaceLog
    rw [H.1,sum_insert (by simp [heL,heR]),sum_insert (by simp [hLR]),sum_singleton,hW,hW,hW]
    ring
  have hDen : degreeGateFaceDenom U q.val=(1-(Y e q).v a)*(1-(Y l q).v a)*(1-(Y r q).v a) := by
    unfold degreeGateFaceDenom
    rw [H.1,prod_insert (by simp [heL,heR]),prod_insert (by simp [hLR]),Finset.prod_singleton,hU,hU,hU]
    ring
  rw [hK,hLog,hDen]
  unfold cavityFaceWeight
  ring

set_option maxHeartbeats 1000000 in
theorem degree_gate_physical_gated_survival_value_flow (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (M : C(ClockWindow×ClockWindow,DegreeGateJetState (CutEdge g) (CutFace T)))
    (hM : Tendsto ((physicalCatalog g T hw).degreeGateParameterContinuousDepth τ) atTop (𝓝 M))
    (a : ℝ) (ha : a∈Icc (0:ℝ) 1)
    (h S : ℝ) (hh : 0<h) (hS : 0≤S) (hCut : S<degreeGateNormHorizon h)
    (s : ℝ) (hs : s∈Ioo 0 S) :
    let C := physicalCatalog g T hw
    let Z := C.degreeGateParameterClampedLog M h S
    let Y := degreeGateParameterClampedHit M h S
    let W (x : ℝ) := degreeGateLiftCutEdge g (fun i=>(Z x i).v a)
    let U := degreeGateLiftCutFace g T (fun i q=>(Y s i q).v a)
    HasDerivAt (fun x=>∑ e∈g.toFinset,degreeGateRootAttenuation a τ.val e*Real.exp (-x+W x e))
      (-(Real.exp (-s)/h)*
        (3*(∑ q∈T,degreeGateFaceAttenuation a q τ.val*
          (Real.exp (degreeGateAmbientFaceLog (W s) q)/degreeGateFaceDenom U q)))) s := by
  intro C Z Y W U
  have hF := (degree_gate_parameter_clamped_value_flow C τ M hM a ha h S hh hS hCut
    (fun i q hq=>degree_gate_physical_catalog_incident g T hw i q hq) s hs).1
  apply degree_gate_gated_aggregate_survival_derivative _ T
    (fun q hq e he=>List.mem_toFinset.mpr (eligible_iff_edges.mp (hw q hq) e (List.mem_toFinset.mp he)))
  intro e he
  let i : CutEdge g := ⟨e,he⟩
  have H := hF i
  have hEq := degree_gate_lifted_physical_force_eq g T hw τ (Z s) (Y s) a h ha i
    (fun i q=>degree_gate_parameter_clamped_hit_lt_one C τ M hM h S hh hS hCut s i q a)
  exact (H.congr_deriv hEq).congr_of_eventuallyEq (Filter.Eventually.of_forall (fun x=>by
    change W x e=(Z x i).v a
    exact dif_pos he))

#print axioms degree_gate_physical_gated_survival_value_flow

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
