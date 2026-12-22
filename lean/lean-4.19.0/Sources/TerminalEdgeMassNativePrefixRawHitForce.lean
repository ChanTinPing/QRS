module

public import TerminalEdgeMassNativePrefixWeightedPhysicalFirst
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open JSP960.BookJointSurvival JSP960.BookPrivateCavity
open scoped Classical BigOperators
noncomputable section

theorem degree_gate_physical_first_hit_force (g : Graph) (T : Finset Offer)
    (hw : ∀ q∈T,Eligible g q) (τ : CutFace T)
    (Z : CutEdge g→DegreeGateParameterJet) (Y : CutEdge g→CutFace T→DegreeGateParameterJet)
    (h : ℝ) (e : CutEdge g) (q : CutFace T) (hq : q∈(physicalCatalog g T hw).offers e) :
    let C := physicalCatalog g T hw
    let z := degreeGateLiftCutEdge g (fun i=>(Z i).v 0)
    let y := degreeGateLiftCutFace g T (fun i q=>(Y i q).v 0)
    let J := degreeGateLiftCutEdge g (fun i=>(Z i).d 0)
    let D := degreeGateLiftCutFace g T (fun i q=>degreeGateLogDenomD (Y i q).v (Y i q).d 0)
    let W := fun q=>Real.exp (∑ f∈q.edges.toFinset,(z f-Real.log (1-y f q)))
    let b := fun f=>Real.exp (-z f)
    let k := if degreeGateAttenuated e.val q.val τ.val then (1:ℝ) else 0
    (Y e q).v 0<1→
    (C.degreeGateParameterBody τ Z Y h e q).d 0=
      b e.val*W q.val*(1-y e.val q.val)/h*
      ((∑ f∈q.val.edges.toFinset.erase e.val,(J f+D f q.val))-k) := by
  intro C z y J D W b k hY
  have hWt : C.degreeGateParameterWeight τ e q=DegreeGateParameterJet.affine 1 (-k) :=
    degree_gate_physical_weight_is_affine g T hw τ e q hq
  rw [degree_gate_signed_child_first_exact C τ Z Y (fun _=>k) h 0 e q hWt]
  simp only [zero_mul,sub_zero,one_mul]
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
    simp only [i.property, q.property, ite_true]
  have hDe (i : CutEdge g) : D i.val q.val=degreeGateLogDenomD (Y i q).v (Y i q).d 0 := by
    dsimp [D,degreeGateLiftCutFace,degreeGateLiftCutEdge]
    simp only [i.property, q.property, ite_true]
  have hV : Real.exp ((C.degreeGateParameterBranchExponent Z Y e q).v 0)=
      b e.val*W q.val*(1-y e.val q.val) := by
    dsimp only [W,b]
    rw [hYe,←Real.exp_log (sub_pos.mpr hY),←Real.exp_add,←Real.exp_add,
      H.1,sum_insert (by simp [heL,heR]),sum_insert (by simp [hLR]),sum_singleton,
      hZe,hZe,hZe,hYe,hYe,hYe]
    congr 1
    simp only [Catalog.degreeGateParameterBranchExponent,
      DegreeGateParameterJet.add,DegreeGateParameterJet.neg,DegreeGateParameterJet.logOneSub]
    ring
  have hh : q.val.edges.toFinset.erase e.val={l.val,r.val} := by
    rw [H.1,erase_insert (by simp [heL,heR])]
  rw [hV,degree_gate_signed_branch_first_profile,hh,sum_insert (by simpa only [mem_singleton] using hLR),
    sum_singleton,hJe,hJe,hDe,hDe]
  change (b e.val*W q.val*(1-y e.val q.val))*((Z l).d 0+(Z r).d 0+_+_-k)/h=_
  ring

#print axioms degree_gate_physical_first_hit_force
end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
