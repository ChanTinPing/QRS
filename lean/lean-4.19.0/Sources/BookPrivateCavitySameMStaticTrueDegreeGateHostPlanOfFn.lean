module

public import BookPrivateCavitySameMStaticTrueDegreeGateHostActualInventory
@[expose] public section

namespace JSP960.BookPrivateCavity.SameM.DegreeEnergy
open Finset JSP960.TerminalInvariants JSP960.RemovalProcess JSP960.RemovalTerminalLaw
open scoped Classical
noncomputable section

theorem degree_gate_plan_label_range {N s : ℕ} (f : DegreeGatePlanLabels N s) :
    (List.range' 0 (s+2)).map (degreeAuxFill f) = List.ofFn (fun j=>(f j).val) := by
  apply List.ext_getElem
  · simp
  · intro i h h'
    have hi : i<s+2 := by simpa only [List.length_ofFn] using h'
    rw [List.getElem_map,List.getElem_range',List.getElem_ofFn]
    simp [degreeAuxFill,hi]

theorem degree_gate_plan_label_snoc_tail {N s : ℕ} (f : DegreeGatePlanLabels N s)
    (u v : ℕ) (L : List ℕ)
    (h : List.ofFn (fun j=>(f j).val)=u::v::L) :
    degreeAuxFill f 0=u ∧ degreeAuxFill f 1=v ∧
      (List.range' 2 s).map (degreeAuxFill f)=L := by
  have H := degree_gate_plan_label_range f
  rw [h,←show List.range' 0 2 ++ List.range' 2 s=List.range' 0 (s+2) by
    rw [show s+2=2+s by omega]
    exact List.range'_append_1,List.map_append] at H
  change degreeAuxFill f 0::degreeAuxFill f 1::(List.range' 2 s).map (degreeAuxFill f)=u::v::L at H
  obtain ⟨h0,hTail⟩ := List.cons.inj H
  exact ⟨h0,List.cons.inj hTail⟩

end
end JSP960.BookPrivateCavity.SameM.DegreeEnergy
