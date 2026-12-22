module

public import TerminalEdgeMassNativePrefixWeightedForce
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedFirstExact
public import BookPrivateCavitySameMStaticTrueDegreeGateSignedExponent
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 1400000 in
theorem degree_gate_physical_weighted_first_force (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (h : ℝ) (e : CutEdge g) :
    let C := physicalCatalog g T hw
    let z := degreeGateLiftCutEdge g (fun i=>(Z i).v 0)
    let y := degreeGateLiftCutFace g T (fun i q=>(Y i q).v 0)
    let J := degreeGateLiftCutEdge g (fun i=>(Z i).d 0)
    let D := degreeGateLiftCutFace g T (fun i q=>degreeGateLogDenomD (Y i q).v (Y i q).d 0)
    let W := fun q=>Real.exp (∑ f∈q.edges.toFinset,(z f-Real.log (1-y f q)))
    let b := fun f=>Real.exp (-z f)
    let A := degreeGateWeightedAdj T h W b
    (C.degreeGateParameterLogForce τ Z Y h e).d 0=
      (∑ f∈g.toFinset,A e.val f*(degreeGateIncWeight τ.val f-J f))-
        (2*(b e.val/h)*W τ.val)*degreeGateIncWeight τ.val e.val-
        (b e.val/h)*(∑ q∈T.filter (fun q=>e.val∈q.edges),W q*∑ f∈q.edges.toFinset,D f q) := by
  intro C z y J D W b A
  let k (q : CutFace T) := if degreeGateAttenuated e.val q.val τ.val then (1:ℝ) else 0
  have hWt (q : CutFace T) (hq : q∈C.offers e) :
      C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k q) :=
    degree_gate_physical_weight_is_affine g T hw τ e q hq
  rw [degree_gate_signed_face_first_exact C τ Z Y k h 0 e hWt]
  simp only [zero_mul,sub_zero,one_mul]
  have hS := degree_gate_physical_offer_support_sum g T hw e
    (fun q=>b e.val*W q*((∑ f∈q.edges.toFinset.erase e.val,J f)+
      (∑ f∈q.edges.toFinset,D f q)-(if degreeGateAttenuated e.val q τ.val then (1:ℝ) else 0)))
  have hF (q : CutFace T) (hq : q∈C.offers e) :
      Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v 0)*
        ((C.degreeGateParameterFaceExponent Z Y e q).d 0-k q)=
      b e.val*W q.val*((∑ f∈q.val.edges.toFinset.erase e.val,J f)+
        (∑ f∈q.val.edges.toFinset,D f q)-k q) := by
    let l := C.left e q
    let r := C.right e q
    have H := degree_gate_physical_triangle_labelled g T hw e q hq
    change q.val.edges.toFinset={e.val,l.val,r.val} ∧ e≠l ∧ e≠r ∧ l≠r at H
    have heL : e.val≠l.val := fun hh=>H.2.1 (Subtype.ext hh)
    have heR : e.val≠r.val := fun hh=>H.2.2.1 (Subtype.ext hh)
    have hLR : l.val≠r.val := fun hh=>H.2.2.2 (Subtype.ext hh)
    have hZe (i : CutEdge g) : z i.val=(Z i).v 0 := dite_eq_left i.property
    have hJe (i : CutEdge g) : J i.val=(Z i).d 0 := dite_eq_left i.property
    have hYe (i : CutEdge g) : y i.val q.val=(Y i q).v 0 := by
      dsimp [y,degreeGateLiftCutFace,degreeGateLiftCutEdge]
      rw [ite_eq_left i.property,ite_eq_left q.property]
    have hDe (i : CutEdge g) : D i.val q.val=degreeGateLogDenomD (Y i q).v (Y i q).d 0 := by
      dsimp [D,degreeGateLiftCutFace,degreeGateLiftCutEdge]
      rw [ite_eq_left i.property,ite_eq_left q.property]
    have hV : Real.exp ((C.degreeGateParameterFaceExponent Z Y e q).v 0)=b e.val*W q.val := by
      dsimp only [W,b]
      rw [←Real.exp_add,H.1,sum_insert (by simp [heL,heR]),sum_insert (by simp [hLR]),sum_singleton,
        hZe,hZe,hZe,hYe,hYe,hYe]
      congr 1
      simp only [Catalog.degreeGateParameterFaceExponent,Catalog.degreeGateParameterBranchExponent,
        DegreeGateParameterJet.add,DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub]
      ring
    have hh : q.val.edges.toFinset.erase e.val={l.val,r.val} := by
      rw [H.1,erase_insert (by simp [heL,heR])]
    have heLR : e.val∉({l.val,r.val}:Finset Edge) := by
      simp only [mem_insert,mem_singleton,heL,heR,or_self,not_false_eq_true]
    have hlR : l.val∉({r.val}:Finset Edge) := by simpa only [mem_singleton] using hLR
    rw [hV,degree_gate_signed_face_first_profile,hh,H.1]
    simp only [sum_insert heLR,sum_insert hlR,sum_singleton,hJe,hDe]
    change b e.val*W q.val*((Z l).d 0+(Z r).d 0+_+_+_-k q)=_
    ring
  rw [sum_congr rfl hF]
  change -(∑ q∈C.offers e,b e.val*W q.val*((∑ f∈q.val.edges.toFinset.erase e.val,J f)+
    (∑ f∈q.val.edges.toFinset,D f q)-k q))/h=_
  rw [hS]
  simp only [mul_assoc,←mul_sum]
  have H := degree_gate_native_weighted_first_force_algebra g T hw τ.val τ.property h W b J D e.val
  convert H using 1
  all_goals try dsimp only [A]
  all_goals ring

#print axioms degree_gate_physical_weighted_first_force
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
